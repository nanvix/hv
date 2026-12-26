#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child-triple-fault scenario's driver (tests/scenarios/child-triple-fault.toml; docs/PLAN.md
# section 9.4, `child-tests`). The root's command line starts it from hv's ESP, which it mounts at
# /run/hv-esp, as a unit of its own. Once the root has booted and hvdrv has found hv, it starts a
# steady child, hv-testvmm running child-payload, and once that ticks, a faulty one, hv-testvmm
# running fault-payload, which triple-faults on purpose. hv must stop only the faulty child's VP:
# its VMM reports the triple fault and ends, while the steady child ticks on to its exit, and the
# root runs on. Once both are gone, hv must hold as many children as before. It ends the run
# through isa-debug-exit: 0x30 once all of that holds, and 0x31 after a line that says what failed.
# The bare-metal stick runs it too, as its test child-triple-fault (lib/hv-test.sh).
#
# Usage: driver.sh child-triple-fault
set -uo pipefail

scenario=child-triple-fault
# `fail` ends the run with 0x31.
fail_code=1
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# shellcheck source=../lib/hv-test.sh
source "$esp/lib/hv-test.sh" || exit 1

# retry <what> <command>...: runs <command> until it succeeds, for up to a minute.
retry() {
    local what=$1
    shift
    for _ in {1..600}; do
        "$@" && return 0
        sleep 0.1
    done
    fail "timed out waiting for $what"
}

# children: how many children hv holds, from `hvctl stats`. The root image has no awk.
children() {
    local key value
    hvctl stats | while read -r key value; do
        if [[ $key == partitions ]]; then
            echo "$value"
        fi
    done
}

# printed <name> <text>: whether the partition's output so far holds the text.
printed() {
    [[ $(output "$1") == *"$2"* ]]
}

# is <name> <state>: whether `hvctl list` shows the partition in the state, such as "running".
is() {
    [[ $(status "$1") == "$2"* ]]
}

ended() {
    is "$1" stopped || is "$1" failed
}

# back: whether hv holds as many children as before the run's.
back() {
    [[ $(children) == "$before" ]]
}

root_booted
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
for payload in child-payload fault-payload; do
    [[ -r $esp/$payload.bin ]] || fail "no $payload.bin on hv's ESP"
done
need_hv

before=$(children)
[[ $before =~ ^[0-9]+$ ]] || fail "hvctl stats doesn't show partitions as a number"

hvctl create "$esp/steady.toml" >/dev/null || fail "hvctl create steady failed"
hvctl start steady || fail "hvctl start steady failed"
retry "the steady child's first tick" printed steady "child-payload: tick 1 of"
say "the steady child ticks"

hvctl create "$esp/faulty.toml" >/dev/null || fail "hvctl create faulty failed"
hvctl start faulty || fail "hvctl start faulty failed"
retry "the faulty child's end" ended faulty
# The fault must come while the steady child runs, which ticks for about 5 s. systemd's states
# come first: the journal may take in the children's last lines after systemd sees the faulty
# child's VMM end.
is steady running ||
    fail "the steady child is $(status steady) after the fault, not running" \
        "(if it's done, start the fault sooner): $(last steady)"
is faulty failed || fail "the faulty child's VMM ended $(status faulty), not failed: $(last faulty)"
retry "the faulty child's greeting" printed faulty "fault-payload: triple-faulting on purpose"
retry "its VMM's report of the triple fault" printed faulty "the payload's VP triple-faulted"
say "the faulty child triple-faulted, and its VMM ended: $(last faulty)"

retry "the steady child's exit" ended steady
is steady stopped || fail "the steady child's VMM ended $(status steady), not stopped: $(last steady)"
# The journal may take in the VMM's last line after the unit has stopped.
retry "the steady child's last line" printed steady "child-payload: done"
say "the steady child ran on to its exit"

for name in faulty steady; do
    hvctl destroy "$name" || fail "hvctl destroy $name failed"
done
# hvdrv tears a partition down when its VMM's /dev/hv file closes, which may come just after
# systemd sees the VMM end.
retry "hv to let both children go" back
[[ -z $(oops) ]] || fail "the root oopsed: $(oops)"
say "passed: hv holds $before children again"
finish 0
