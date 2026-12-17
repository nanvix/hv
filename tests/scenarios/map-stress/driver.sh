#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The map-stress scenario's driver (tests/scenarios/map-stress.toml; docs/PLAN.md section 9.4,
# `child-tests`). The root's command line starts it from hv's ESP, which it mounts at /run/hv-esp,
# as a unit of its own. Once the root has booted and hvdrv has found hv, it runs a flat test
# partition, hv-testvmm running map-payload under its map stress, to its end: hv-testvmm exits with
# status 0, after a summary line, only if no write reached a page while it was unmapped, and the
# payload exits with 0 only if no read did. The summary must show all the rounds, exits for an
# unmapped page, and more than one CPU for the VP's thread. Once the partition is gone, hv must hold
# as many children as before. It ends the run through isa-debug-exit: 0x30 once all of that holds,
# and 0x31 after a line that says what failed: for a read of an unmapped page, after the payload's
# probe, whether the stale translation outlived hv's flush on the VP's CPU or was gone after it,
# and for a write to one, that it's a stale write (docs/testing.md, "Stale translations in
# map-stress"). The bare-metal stick runs it too, as its test map-stress (lib/hv-test.sh).
#
# Usage: driver.sh map-stress
set -uo pipefail

scenario=map-stress
# `fail` ends the run with 0x31.
fail_code=1
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# How long the stress may take, in seconds: each of its 256 rounds maps a page back, which takes up
# to about 0.1 s under nested virtualization.
budget=600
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

# printed <text>: whether the partition's output so far holds the text.
printed() {
    [[ $(output stress) == *"$1"* ]]
}

# is <state>: whether `hvctl list` shows the partition in the state, such as "running".
is() {
    [[ $(status stress) == "$1"* ]]
}

# back: whether hv holds as many children as before the run's.
back() {
    [[ $(children) == "$before" ]]
}

# stale: for a stress that failed on a read of an unmapped page, logs the payload's probe, and
# fails with its verdict; for one that failed on a write to an unmapped page, fails with what that
# write shows.
stale() {
    local out line verdict
    # The journal may take in the stress's last lines, the payload's probe and the VMM's summary,
    # or the VMM's error, after the unit has stopped.
    for _ in {1..50}; do
        out=$(output stress)
        [[ $out == *"hv-testvmm: map stress: "* || $out == *"changed after its unmap returned"* ]] &&
            break
        sleep 0.1
    done
    if [[ $out != *"map-payload: read sentinel"* ]]; then
        [[ $out == *"changed after its unmap returned"* ]] || return 0
        line=$(grep -F -m1 'changed after its unmap returned' <<<"$out")
        fail "${line#*hv-testvmm: }: a stale write, through a translation that outlived the page's" \
            "unmap, which doesn't show whether hv's flush missed it or the processor or the" \
            "hypervisor below kept it (docs/testing.md, \"Stale translations in map-stress\")"
    fi
    while IFS= read -r line; do
        say "$line"
    done < <(grep -F 'map-payload: ' <<<"$out")
    line=$(grep -F -m1 'map-payload: read sentinel' <<<"$out")
    verdict=$(grep -F 'map-payload: stale: ' <<<"$out" | tail -n 1)
    verdict=${verdict#*map-payload: stale: }
    case $verdict in
    "it outlived hv's flush on the VP's CPU")
        fail "${line#*map-payload: }, through a translation that outlived hv's flush on the VP's" \
            "CPU: that flush didn't take, or the processor or the hypervisor below kept the" \
            "translation (docs/testing.md, \"Stale translations in map-stress\")"
        ;;
    "it was gone after hv's flush on the VP's CPU")
        fail "${line#*map-payload: }, through a translation that was gone after hv's flush on the" \
            "VP's CPU: it outlived the page's unmap there, which points to hv's shootdown having" \
            "missed that CPU (T4) but doesn't show it (docs/testing.md, \"Stale translations in" \
            "map-stress\")"
        ;;
    *) fail "${line#*map-payload: } ($verdict)" ;;
    esac
}

root_booted
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
[[ -r $esp/map-payload.bin ]] || fail "no map-payload.bin on hv's ESP"
need_hv

before=$(children)
[[ $before =~ ^[0-9]+$ ]] || fail "hvctl stats doesn't show partitions as a number"

hvctl create "$esp/stress.toml" >/dev/null || fail "hvctl create stress failed"
hvctl start stress || fail "hvctl start stress failed"
for ((waited = 0; waited < budget; waited++)); do
    if is stopped || is failed; then
        break
    fi
    sleep 1
done
is stopped || is failed || fail "the stress is $(status stress) after $budget s: $(last stress)"
is stopped || stale
is stopped || fail "the stress failed: $(last stress)"
# The journal may take in the VMM's last lines after the unit has stopped.
retry "the stress's summary" printed "hv-testvmm: map stress: "
printed "map-payload: stopped after" || fail "the payload didn't stop as told: $(last stress)"
summary=$(output stress | grep -F 'hv-testvmm: map stress: ')
say "the stress ran: $summary"
# A pass needs all the rounds, exits for an unmapped page, which show that the payload reached the
# pages while they were unmapped, and more than one CPU for the VP's thread, which moves at each of
# those exits.
pattern='map stress: ([0-9]+) rounds; exits for an unmapped page: ([0-9]+); CPUs: ([0-9]+)'
[[ $summary =~ $pattern ]] || fail "the stress's summary doesn't read as one: $summary"
((BASH_REMATCH[1] == 256)) || fail "the stress did ${BASH_REMATCH[1]} of its 256 rounds"
((BASH_REMATCH[2] > 0)) || fail "the payload never reached a page while it was unmapped"
((BASH_REMATCH[3] > 1)) || fail "the VP's thread ran on ${BASH_REMATCH[3]} CPU only"

hvctl destroy stress || fail "hvctl destroy stress failed"
# hvdrv tears a partition down when its VMM's /dev/hv file closes, which may come just after
# systemd sees the VMM end.
retry "hv to let the child go" back
[[ -z $(oops) ]] || fail "the root oopsed: $(oops)"
say passed
finish 0
