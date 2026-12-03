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

# kmsg <line>: writes the line to the kernel log, cut to what one /dev/kmsg record takes (1024 bytes
# with its newline): the kernel refuses a longer write whole, which would lose the line.
kmsg() {
    local line=$1
    printf '%s\n' "${line:0:1000}" >/dev/kmsg
}

say() {
    kmsg "hv-test: $scenario: $*"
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

# The scenario's partitions, which run at once; the manifest that they share on hv's ESP, if any,
# in which each one's name replaces @NAME@, or else each one's own, <name>.toml; the line that each
# child prints once it's up, and the start of the line that it prints instead when something
# failed; whether the children then power off, which ends OpenVMM, or run until `hvctl stop`; and
# how long they may take to be up, in seconds. The Azure Linux child reports its boot as
# "HV_CHILD_READY: <state>" (images/azurelinux/child.yaml), after a "failed unit" line for each
# unit that failed.
shared=
case $scenario in
child-linux)
    children=(minimal) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    ;;
child-linux-smp)
    children=(minimal-smp) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    ;;
child-linux-concurrent)
    children=(minimal-1 minimal-2 minimal-3) shared=concurrent
    up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off= timeout=300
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

for name in "${children[@]}"; do
    manifest=$esp/$name.toml
    if [[ -n $shared ]]; then
        manifest=/run/hv-test/$name.toml
        mkdir -p /run/hv-test
        sed "s/@NAME@/$name/g" "$esp/$shared.toml" >"$manifest" || fail "can't write $manifest"
    fi
    hvctl create "$manifest" || fail "hvctl create $name failed"
done
for name in "${children[@]}"; do
    hvctl start "$name" || fail "hvctl start $name failed"
    say "started $name"
done

# relay <name>: relays the partition's console, as `hvctl console` follows it, to the root's
# console, a line at a time, after the partition's name, without the carriage returns that end the
# child's serial lines.
relay() {
    hvctl console "$1" | while IFS= read -r line; do
        kmsg "$1: ${line%$'\r'}"
    done
}
for name in "${children[@]}"; do
    relay "$name" &
done

# output <name>: what the partition's service logged in its latest run, the VMM's output and so
# the child's console among it, without carriage returns. The journal keeps it once systemd has
# unloaded the stopped service, as for `hvctl console`.
output() {
    journalctl --no-pager --quiet --output cat --unit "hv-partition@$1.service" --invocation=0 |
        tr -d '\r'
}

# status <name>: the partition's state as `hvctl list` shows it, such as "running (pid 42)" or
# "failed (status 3)". The root image has no awk.
status() {
    local partition vmm state
    hvctl list | while read -r partition vmm state; do
        if [[ $partition == "$1" ]]; then
            echo "$state"
        fi
    done
}

# last <name>: the VMM's last three lines in `out`, without systemd's about the service, on one
# line.
last() {
    grep -v -F "hv-partition@$1.service" <<<"$out" | tail -n 3 | paste -s -d '|'
}

# relayed <name>: what the relay wrote to the root's kernel log after the partition's name.
relayed() {
    dmesg | grep -F "] $1: "
}

# oops: the root's first kernel oops, if any, and where it happened, on one line. A child's oops
# doesn't count: the relay writes the child's lines after the partition's name.
oops() {
    dmesg | sed -n -E '/^\[[ 0-9.]+\] Oops: /,/^\[[ 0-9.]+\] RIP: /p' |
        grep -E '^\[[ 0-9.]+\] (Oops|RIP): ' | head -n 2 | paste -s -d '|'
}

# halted <name>: OpenVMM's lines that say that it stopped the partition's child, if any, on one
# line. OpenVMM halts the VM on its own fatal errors, and keeps a VM that halted for any reason but
# power-off, reset, triple fault, or its watchdog, up in its REPL: only its log says so.
halted() {
    output "$1" | grep -E 'fatal error err=|guest halted reason=' | grep -v -F 'reason=PowerOff' |
        head -n 2 | paste -s -d '|'
}

# Waits for every child to be up, and, if it powers off, for its VMM to exit. Each pass checks every
# child, also one that's up already, so that one that fails while the others come up shows at once.
deadline=$((SECONDS + timeout))
while :; do
    # The children not up yet.
    left=()
    for name in "${children[@]}"; do
        # The state first: the output read after it holds whatever the VMM wrote before it ended.
        now=$(status "$name")
        out=$(output "$name")
        case $now in
        failed* | stopped)
            # journald can take the VMM's last lines after systemd has seen it end.
            for _ in {1..5}; do
                [[ $out == *"$up"* || $out == *"$failed"* ]] && break
                sleep 1
                out=$(output "$name")
            done
            ;;
        esac
        why=$(halted "$name")
        [[ -z $why ]] || fail "$name: OpenVMM stopped the child ($now): $why"
        if [[ $out == *"$up"* ]]; then
            if [[ -n $powers_off ]]; then
                [[ $now == stopped ]] && continue
                [[ $now == failed* ]] &&
                    fail "$name: OpenVMM failed after the child was up ($now): $(last "$name")"
            else
                # A child that runs until `hvctl stop` must still run, so that the stop ends it.
                [[ $now == running* ]] && continue
                fail "$name ended by itself after it was up ($now): $(last "$name")"
            fi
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
    # A VMM that the root's kernel oopsed under never ends by itself.
    oops=$(oops)
    [[ -z $oops ]] || fail "the root's kernel oopsed while ${left[*]} wasn't up: $oops"
    if ((SECONDS >= deadline)); then
        # Each child's state and its VMM's last lines.
        why=
        for name in "${left[@]}"; do
            out=$(output "$name")
            why+="${why:+; }$name ($(status "$name")): $(last "$name")"
        done
        fail "not up after $timeout s: $why"
    fi
    sleep 1
done

for name in "${children[@]}"; do
    # The relay writes independently of this loop: its copy of the child's line must be on the
    # root's console before the driver goes on. Without -q, grep reads all of its input, which
    # pipefail needs.
    for _ in {1..10}; do
        relayed "$name" | grep -F "$up" >/dev/null && break
        sleep 1
    done
    relayed "$name" | grep -F "$up" >/dev/null || fail "$name's line didn't reach the root's console"
    # The kernel prints its command line, in which a shared manifest names the child: each child's
    # console must name that child, and no other.
    if [[ -n $shared ]]; then
        names=$(relayed "$name" | grep -o 'hv_test\.child=[^ ]*' | sort -u | paste -s -d ' ')
        [[ $names == "hv_test.child=$name" ]] ||
            fail "$name's console names ${names:-no child} (hv_test.child=)"
    fi
    say "$name is up${powers_off:+, and powered off}"
done

# Children that run until `hvctl stop` must all run now, at once, right before it stops them, and
# OpenVMM mustn't have stopped any of them.
if [[ -z $powers_off ]]; then
    for name in "${children[@]}"; do
        now=$(status "$name")
        [[ $now == running* ]] || fail "$name ended by itself after it was up ($now)"
        why=$(halted "$name")
        [[ -z $why ]] || fail "$name: OpenVMM stopped the child ($now): $why"
    done
    ((${#children[@]} == 1)) || say "${#children[@]} children run at once"
    for name in "${children[@]}"; do
        # Each one must still run right before its own stop, which is otherwise a no-op that
        # leaves it stopped too. OpenVMM mustn't have stopped it while the ones before it stopped,
        # which leaves its VMM, and so its service, running.
        now=$(status "$name")
        [[ $now == running* ]] || fail "$name ended by itself before hvctl stop ($now)"
        why=$(halted "$name")
        [[ -z $why ]] || fail "$name: OpenVMM stopped the child before hvctl stop ($now): $why"
        hvctl stop "$name" || fail "hvctl stop $name failed"
        now=$(status "$name")
        [[ $now == stopped ]] || fail "hvctl stop left $name $now"
        say "stopped $name"
    done
fi
for name in "${children[@]}"; do
    hvctl destroy "$name" || fail "hvctl destroy $name failed"
done
say passed
finish r
