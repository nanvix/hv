#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The isolation-probes scenario's driver (tests/scenarios/isolation-probes.toml; docs/PLAN.md
# section 9.4, `child-tests`, `isolation-negative`). The root's command line starts it from hv's
# ESP, which it mounts at /run/hv-esp, as a unit of its own. Once the root has booted and hvdrv has
# found hv, it starts a flat test partition, `other`, hv-testvmm running map-payload under its map
# stress, whose memory and window cover guest-physical addresses from 0 to past 32 MiB in its own
# partition. Once that one runs, it starts a second, `probe`, hv-testvmm running probe-payload
# under its GPA probes, which read and write the addresses from 16 MiB to 1 GiB in the second
# partition, where hv maps nothing. The probes must end with status 0, every one of them having
# exited to the VMM, with hv-testvmm's counts and the payload's equal, while `other` keeps running;
# once both partitions are gone, hv must hold as many children as before. It ends the run through
# isa-debug-exit: 0x30 once all of that holds, and 0x31 after a line that says what failed. The
# bare-metal stick runs it too, as its test isolation-probes (lib/hv-test.sh).
#
# Usage: driver.sh isolation-probes
set -uo pipefail

scenario=isolation-probes
# `fail` ends the run with 0x31.
fail_code=1
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# How long the probes may take, in seconds: about 2,500 exits to the VMM.
budget=300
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

# back: whether hv holds as many children as before the run's.
back() {
    [[ $(children) == "$before" ]]
}

root_booted
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
for payload in map-payload probe-payload; do
    [[ -r $esp/$payload.bin ]] || fail "no $payload.bin on hv's ESP"
done
need_hv

before=$(children)
[[ $before =~ ^[0-9]+$ ]] || fail "hvctl stats doesn't show partitions as a number"

hvctl create "$esp/other.toml" >/dev/null || fail "hvctl create other failed"
hvctl start other || fail "hvctl start other failed"
retry "the other partition's payload" printed other "map-payload: reading and writing"
is other running || fail "the other partition is $(status other): $(last other)"

hvctl create "$esp/probe.toml" >/dev/null || fail "hvctl create probe failed"
hvctl start probe || fail "hvctl start probe failed"
for ((waited = 0; waited < budget; waited++)); do
    if is probe stopped || is probe failed; then
        break
    fi
    sleep 1
done
is probe stopped || is probe failed ||
    fail "the probes are $(status probe) after $budget s: $(last probe)"
is probe stopped || fail "the probes failed: $(last probe)"
# The journal may take in the VMM's last lines after the unit has stopped.
retry "the probes' summary" printed probe "hv-testvmm: probes: "
summary=$(output probe | grep -F 'hv-testvmm: probes: ')
counted=$(output probe | grep -F 'probe-payload: ' | grep -F ' exited to the VMM')
say "the probes ran: $summary"
pattern='probes: ([0-9]+) reads and ([0-9]+) writes of unmapped GPAs exited'
[[ $summary =~ $pattern ]] || fail "hv-testvmm's summary doesn't read as one: $summary"
reads=${BASH_REMATCH[1]}
writes=${BASH_REMATCH[2]}
((reads > 0 && reads == writes)) || fail "hv-testvmm saw $reads reads and $writes writes"
pattern='probe-payload: ([0-9]+) reads and ([0-9]+) writes exited to the VMM'
[[ $counted =~ $pattern ]] || fail "the payload's count doesn't read as one: $counted"
((BASH_REMATCH[1] == reads && BASH_REMATCH[2] == writes)) ||
    fail "the payload counted ${BASH_REMATCH[1]} reads, hv-testvmm $reads"
# The other partition, whose memory the probes' addresses cover in its own partition, ran through.
is other running || fail "the other partition is $(status other) after the probes: $(last other)"

hvctl destroy probe || fail "hvctl destroy probe failed"
hvctl destroy other || fail "hvctl destroy other failed"
# hvdrv tears a partition down when its VMM's /dev/hv file closes, which may come just after
# systemd sees the VMM end.
retry "hv to let the children go" back
[[ -z $(oops) ]] || fail "the root oopsed: $(oops)"
say passed
finish 0
