#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child-payload scenario's driver, which hv-test-child-payload.service runs in the root
# (tests/scenarios/child-payload.toml): hvctl takes a partition through its whole lifecycle, with
# hv-testvmm running the flat test payload (tests/child-payload). The driver ends the QEMU run
# through isa-debug-exit: with 0x30 when every step passes, and with 0x31 when one fails.
set -euo pipefail

name=child-payload
unit=hv-partition@$name.service
# The service invocation whose console output `output` reads.
run=

say() {
    echo "hv-test: $name: $*"
}

# finish <value>: writes <value>, in hex, to isa-debug-exit at I/O port 0xf4.
finish() {
    # QEMU exits as soon as it gets the value, so let the console catch up first.
    sleep 2
    printf "\\x$1" | dd of=/dev/port bs=1 seek=$((0xf4)) count=1 status=none
}

trap 'say "line $LINENO failed: $BASH_COMMAND"' ERR
trap 'if (($? != 0)); then say failed; finish 31; fi' EXIT

fail() {
    say "$*"
    exit 1
}

# retry <what> <command>...: runs <command> until it succeeds, for up to a minute.
retry() {
    local what=$1
    shift
    for _ in {1..600}; do
        if "$@"; then
            return 0
        fi
        sleep 0.1
    done
    fail "timed out waiting for $what"
}

# state: the partition's state, as hvctl list shows it; nothing once it's gone.
state() {
    local partition vmm state rest
    while read -r partition vmm state rest; do
        if [[ $partition == "$name" ]]; then
            echo "$state"
        fi
    done < <(hvctl list)
}

is() {
    [[ $(state) == "$1" ]]
}

ended() {
    local state
    state=$(state)
    [[ $state == stopped || $state == failed ]]
}

# start: starts the partition, and points `output` at its new run.
start() {
    hvctl start "$name"
    run=$(systemctl show --property InvocationID --value "$unit")
}

# output: the run's console output so far.
output() {
    journalctl --no-pager --quiet --output cat "_SYSTEMD_INVOCATION_ID=$run"
}

printed() {
    [[ $(output) == *"$1"* ]]
}

retry /dev/hv test -c /dev/hv
hvctl create "/usr/lib/hv/tests/$name.toml"
is stopped || fail "the new partition isn't stopped"
say created

start
retry "the payload's first tick" printed "child-payload: tick 1 of"
is running || fail "the partition isn't running"
say started

hvctl pause "$name"
is paused || fail "hvctl pause didn't pause the partition"
# The journal may still be taking in what the payload printed before the pause.
sleep 1
before=$(output)
sleep 2
[[ $(output) == "$before" ]] || fail "the payload ran while paused"
say paused
hvctl resume "$name"
say resumed
retry "the payload's exit" ended
is stopped || fail "the VMM failed"
# The journal may take in the VMM's last line after the unit has stopped.
retry "the payload's last line" printed "child-payload: done"
say exited

# hvctl console follows the latest run until timeout stops it.
status=0
console=$(timeout 5 hvctl console "$name") || status=$?
((status == 124)) || fail "hvctl console exited with status $status"
[[ $console == *"child-payload: hello from a child partition"*"child-payload: done"* ]] ||
    fail "hvctl console didn't show the run"
printf '%s\n' "$console"

start
retry "the second run's first tick" printed "child-payload: tick 1 of"
hvctl stop "$name"
is stopped || fail "hvctl stop didn't stop the partition"
if printed "child-payload: done"; then
    fail "the payload finished despite hvctl stop"
fi
say stopped

hvctl destroy "$name"
[[ ! -e /etc/hv/partitions/$name.toml ]] || fail "hvctl destroy left the manifest"
[[ -z $(state) ]] || fail "hvctl list still shows the partition"
say destroyed

say passed
finish 30
