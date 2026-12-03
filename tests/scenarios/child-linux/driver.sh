#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child scenarios' driver (tests/scenarios/child-linux.toml, child-linux-smp.toml, and
# child-azurelinux.toml; docs/PLAN.md section 9.4, `linux-child`). The root's command line starts it
# from hv's ESP, which it mounts at /run/hv-esp, as a unit of its own. Once the root has booted, the
# driver checks that the root has hvctl and OpenVMM and that hvdrv found hv (/dev/hv), then creates
# and starts the scenario's child through hvctl, whose service runs OpenVMM with hv's backend. It
# relays the child's console, as `hvctl console` follows it, to the root's console through the
# kernel log, a line at a time, after the partition's name, as "<name>: <line>". It ends the run
# through isa-debug-exit: "r" (0x72) once the child is up and, if it powers off, OpenVMM has
# exited, or else `hvctl stop` has stopped it; "f" (0x66) after a line that says what failed.
#
# Usage: driver.sh child-linux|child-linux-smp|child-azurelinux
set -uo pipefail

scenario=${1-}
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test

say() {
    echo "hv-test: $scenario: $*" >/dev/kmsg
}

# finish <r|f>: ends the run through isa-debug-exit at I/O port 0xf4.
finish() {
    # QEMU exits as soon as it gets the value: let the console catch up first.
    sleep 2
    printf %s "$1" | dd of=/dev/port bs=1 seek=$((0xf4)) count=1 status=none
    sleep 60
    exit 1
}

fail() {
    say "FAIL: $*"
    finish f
}

# The scenario's partition, from its manifest on hv's ESP; the line that its child prints once it's
# up, and the start of the line that it prints instead when something failed; whether the child
# then powers off, which ends OpenVMM, or runs until `hvctl stop`; and how long it may take to be
# up, in seconds. The Azure Linux child reports its boot as "HV_CHILD_READY: <state>"
# (images/azurelinux/child.yaml), after a "failed unit" line for each unit that failed.
case $scenario in
child-linux)
    name=minimal up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    ;;
child-linux-smp)
    name=minimal-smp up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    ;;
child-azurelinux)
    name=azurelinux up="HV_CHILD_READY: running" failed="HV_CHILD_READY: " powers_off= timeout=600
    ;;
*) fail "usage: driver.sh child-linux|child-linux-smp|child-azurelinux" ;;
esac

state=$(systemctl is-system-running --wait)
say "the root booted ($state)"

# What the root image must hold, before what hv and hvdrv must do.
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
[[ -x /usr/bin/openvmm ]] || fail "no /usr/bin/openvmm: the root image has no openvmm-hv"
say "OpenVMM is $(rpm -q openvmm-hv 2>/dev/null || echo 'not from openvmm-hv')"

# hvdrv creates /dev/hv once it has found hv, whose calls it needs.
for _ in {1..60}; do
    [[ -c /dev/hv ]] && break
    sleep 1
done
if [[ ! -c /dev/hv ]]; then
    hvdrv=$(dmesg | grep -i hvdrv | tail -n 2 | tr '\n' ' ')
    if grep -q '^hvdrv ' /proc/modules; then
        fail "no /dev/hv after 60 s, though hvdrv is loaded: ${hvdrv:-it logged nothing}"
    fi
    fail "no /dev/hv after 60 s: hvdrv isn't loaded (${hvdrv:-it logged nothing})"
fi
say "/dev/hv is there"

hvctl create "$esp/$name.toml" || fail "hvctl create $name.toml failed"
hvctl start "$name" || fail "hvctl start $name failed"
say "started $name"
# The relay drops the carriage returns that end the child's serial lines.
hvctl console "$name" | while IFS= read -r line; do
    printf '%s: %s\n' "$name" "${line%$'\r'}" >/dev/kmsg
done &

# output: what the partition's service logged in its latest run, the VMM's output and so the
# child's console among it, without carriage returns. The journal keeps it once systemd has
# unloaded the stopped service, as for `hvctl console`.
output() {
    journalctl --no-pager --quiet --output cat --unit "hv-partition@$name.service" --invocation=0 |
        tr -d '\r'
}

# status: the partition's state as `hvctl list` shows it, such as "running (pid 42)" or "failed
# (status 3)". The root image has no awk.
status() {
    local partition vmm state
    hvctl list | while read -r partition vmm state; do
        if [[ $partition == "$name" ]]; then
            echo "$state"
        fi
    done
}

# last: the VMM's last three lines, without systemd's about the service, on one line.
last() {
    grep -v -F "hv-partition@$name.service" <<<"$out" | tail -n 3 | paste -s -d '|'
}

# relayed: whether the child's line has reached the root's console after the partition's name,
# which the relay writes independently of this loop, within 10 s.
relayed() {
    for _ in {1..10}; do
        # Without -q, each grep reads all of its input, which pipefail needs.
        dmesg | grep -F "] $name: " | grep -F "$up" >/dev/null && return 0
        sleep 1
    done
    return 1
}

deadline=$((SECONDS + timeout))
while :; do
    # The state first: the output read after it holds whatever the VMM wrote before it ended.
    now=$(status)
    out=$(output)
    case $now in
    failed* | stopped)
        # journald can take the VMM's last lines after systemd has seen it end.
        for _ in {1..5}; do
            [[ $out == *"$up"* || $out == *"$failed"* ]] && break
            sleep 1
            out=$(output)
        done
        ;;
    esac
    if [[ $out == *"$up"* ]]; then
        if [[ -n $powers_off ]]; then
            [[ $now == stopped ]] && break
            [[ $now == failed* ]] && fail "OpenVMM failed after the child was up ($now): $(last)"
        else
            # A child that runs until `hvctl stop` must still run, so that the stop ends it.
            [[ $now == running* ]] && break
            fail "the child ended by itself after it was up ($now): $(last)"
        fi
    elif [[ $out == *"$failed"* ]]; then
        fail "the child failed: $(grep -o -e "$failed.*" -e 'failed unit: .*' <<<"$out" | paste -s -d '|')"
    else
        case $now in
        failed* | stopped) fail "OpenVMM ended before the child was up ($now): $(last)" ;;
        esac
    fi
    ((SECONDS < deadline)) || fail "the child wasn't up after $timeout s ($now)"
    sleep 1
done
relayed || fail "the child's line didn't reach the root's console"
say "the child is up${powers_off:+, and powered off}"

if [[ -z $powers_off ]]; then
    now=$(status)
    [[ $now == running* ]] || fail "the child ended by itself after it was up ($now)"
    hvctl stop "$name" || fail "hvctl stop $name failed"
    now=$(status)
    [[ $now == stopped ]] || fail "hvctl stop left $name $now"
    say "stopped $name"
fi
hvctl destroy "$name" || fail "hvctl destroy $name failed"
say passed
finish r
