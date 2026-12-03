#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child scenarios' driver (tests/scenarios/child-linux.toml, child-linux-smp.toml,
# child-linux-concurrent.toml, and child-azurelinux.toml; docs/PLAN.md section 9.4, `linux-child`).
# The root's command line starts it from hv's ESP, which it mounts at /run/hv-esp, as a unit of its
# own. Once the root has booted, the driver checks that the root has hvctl and OpenVMM and that
# hvdrv found hv (/dev/hv), then creates and starts the scenario's children through hvctl, whose
# services run OpenVMM with hv's backend. It relays each child's console, as `hvctl console`
# follows it, to the root's console through the kernel log, a line at a time, after the
# partition's name, as "<name>: <line>". It ends the run through isa-debug-exit: "r" (0x72) once
# every child is up and, if it powers off, OpenVMM has exited, or else `hvctl stop` has stopped
# it; "f" (0x66) after a line that says what failed.
#
# Usage: driver.sh child-linux|child-linux-smp|child-linux-concurrent|child-azurelinux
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

# The scenario's partitions, which run at once, each from its manifest on hv's ESP, which names it;
# the line that each child prints once it's up, and the start of the line that it prints instead
# when something failed; whether the children then power off, which ends OpenVMM, or run until
# `hvctl stop`; and how long they may take to be up, in seconds. The Azure Linux child reports its
# boot as "HV_CHILD_READY: <state>" (images/azurelinux/child.yaml), after a "failed unit" line for
# each unit that failed.
case $scenario in
child-linux)
    children=(minimal) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    ;;
child-linux-smp)
    children=(minimal-smp) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    ;;
child-linux-concurrent)
    children=(minimal-1 minimal-2 minimal-3)
    up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    ;;
child-azurelinux)
    children=(azurelinux) up="HV_CHILD_READY: running" failed="HV_CHILD_READY: " powers_off=
    timeout=600
    ;;
*) fail "usage: driver.sh child-linux|child-linux-smp|child-linux-concurrent|child-azurelinux" ;;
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

# Each partition's run, by name, whose journal holds what its VMM wrote.
declare -A run
for name in "${children[@]}"; do
    hvctl create "$esp/$name.toml" || fail "hvctl create $name.toml failed"
done
for name in "${children[@]}"; do
    hvctl start "$name" || fail "hvctl start $name failed"
    run[$name]=$(systemctl show --property InvocationID --value "hv-partition@$name.service")
    say "started $name"
done

# relay <name>: relays the partition's console, as `hvctl console` follows it, to the root's
# console, a line at a time, after the partition's name.
relay() {
    hvctl console "$1" | while IFS= read -r line; do
        printf '%s: %s\n' "$1" "$line" >/dev/kmsg
    done
}
for name in "${children[@]}"; do
    relay "$name" &
done

# output <name>: what the partition's VMM wrote, its child's console among it, without carriage
# returns.
output() {
    journalctl --no-pager --quiet --output cat "_SYSTEMD_INVOCATION_ID=${run[$1]}" | tr -d '\r'
}

# status <name>: the partition's state as `hvctl list` shows it, such as "running (pid 42)" or
# "failed (status 3)".
status() {
    hvctl list | awk -v name="$1" '$1 == name { $1 = $2 = ""; sub(/^ +/, ""); print }'
}

# last <name>: the last three lines of the partition's output, on one line, once the journal has
# caught up with what its VMM wrote before it ended.
last() {
    sleep 2
    output "$1" | tail -n 3 | paste -s -d '|'
}

# Waits for every child to be up, and, if it powers off, for its VMM to exit.
deadline=$((SECONDS + timeout))
pending=("${children[@]}")
while :; do
    left=()
    for name in "${pending[@]}"; do
        # The state first: the output read after it holds whatever the VMM wrote before it ended.
        now=$(status "$name")
        out=$(output "$name")
        if [[ $out == *"$up"* ]]; then
            [[ -z $powers_off || $now == stopped ]] && continue
            [[ $now == failed* ]] &&
                fail "$name: OpenVMM failed after the child was up ($now): $(last "$name")"
        elif [[ $out == *"$failed"* ]]; then
            fail "$name failed: $(grep -o -e "$failed.*" -e 'failed unit: .*' <<<"$out" | paste -s -d '|')"
        else
            case $now in
            failed* | stopped)
                fail "$name: OpenVMM ended before the child was up ($now): $(last "$name")"
                ;;
            esac
        fi
        left+=("$name")
    done
    ((${#left[@]})) || break
    pending=("${left[@]}")
    ((SECONDS < deadline)) || fail "not up after $timeout s: ${pending[*]}"
    sleep 1
done

# Each child's line must have reached the root's console after its own partition's name, which
# tells the children's consoles apart.
for name in "${children[@]}"; do
    for _ in {1..10}; do
        dmesg | grep -F "$name: " | grep -qF "$up" && break
        sleep 1
    done
    dmesg | grep -F "$name: " | grep -qF "$up" || fail "$name's console didn't reach the root's"
    say "$name is up${powers_off:+, and powered off}"
done

for name in "${children[@]}"; do
    if [[ -z $powers_off ]]; then
        hvctl stop "$name" || fail "hvctl stop $name failed"
        now=$(status "$name")
        [[ $now == stopped ]] || fail "hvctl stop left $name $now"
        say "stopped $name"
    fi
    hvctl destroy "$name" || fail "hvctl destroy $name failed"
done
say passed
finish r
