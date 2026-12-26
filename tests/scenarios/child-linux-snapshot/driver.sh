#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child-linux-snapshot and svm-child-linux-snapshot scenarios' driver
# (tests/scenarios/child-linux-snapshot.toml; #2980). The root's command line starts it from hv's
# ESP, which it mounts at /run/hv-esp, as a unit of its own. It runs two Linux children at once
# through hvctl, `stage-b` and `stage-a`, each in the stage that its manifest names. A child counts
# its seconds on its console, in lines `hv-snapshot: beat <n> at <uptime>`. Once both count, the
# driver has each child's OpenVMM save it, stops that OpenVMM, and has a new one restore the snapshot,
# in the partition `<name>-restored`. There, the child must soon count on from where it was, a second
# at a time, and its clock must have stood still while it was saved.
# The driver ends the run through isa-debug-exit: "r" (0x72) once both children did, and "f" (0x66)
# after a line that says what failed.
#
# Usage: driver.sh child-linux-snapshot
set -uo pipefail

scenario=child-linux-snapshot
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
children=(stage-b stage-a)
# How many beats a child prints before its save, and how many after its restore.
before=3 after=10
# In seconds, which a run under KVM multiplies by `timeout_scale`, 4 for VT-x and 2 for SVM
# (child-linux/timeouts-kvm.sh and timeouts-kvm-short.sh): how long the children may take for their
# beats before the save, how long they stay saved, how long a restored child may take for its first
# beat, and how long for each one after it. The scenarios' own time limits leave room for all of that.
boot=60 stopped=5 first_beat=5 slowest=2
# How far a restored child's clock and the root's may drift apart over its beats, in percent, times
# `timeout_scale` too: on a slow host, a line can take a second longer than the next to reach the
# root's journal.
drift=5
# The children's memory and their snapshots, on one file system: a snapshot's memory.bin is a hard
# link to its child's memory file.
dir=/dev/shm/hv-test
# shellcheck source=../lib/hv-test.sh
source "$esp/lib/hv-test.sh" || exit 1
# shellcheck source=../lib/snapshot.sh
source "$esp/lib/snapshot.sh" || fail "hv's ESP has no hv-test/lib/snapshot.sh"
timeout_scale=1
# shellcheck source=../child-linux/timeouts.sh
source "$esp/timeouts.sh" || fail "hv's ESP's hv-test/timeouts.sh doesn't run"

# run <child> <partition> <option> <path>: runs the child, with hv's TSC rate in kHz in its manifest,
# and relays its console.
run() {
    run_child "$@" -e "s/@TSC_KHZ@/$tsc_khz/"
    relay "$2" &
    say "started $2"
}

# beats <partition>: a line for each beat that the partition's child has printed: when its line
# began to reach the root's journal, in milliseconds of the root's clock, the beat's number, and the
# child's uptime then, in hundredths of a second. A line that a save cut in two isn't one.
beats() {
    journal --unit "hv-partition@$1.service" --invocation=0 | rejoin stamped |
        sed -n 's/^\([0-9][0-9]*\)[0-9]\{3\} hv-snapshot: beat \([0-9][0-9]*\) at \([0-9][0-9]*\)\.\([0-9][0-9]\)$/\1 \2 \3\4/p'
}

# counted <partition> <beats> <deadline>: waits until the partition's child has printed that many
# beats, until $SECONDS has reached the deadline.
counted() {
    local now count
    while :; do
        # The state first: the beats read after it hold all that the child printed until then.
        now=$(status "$1")
        count=$(beats "$1" | wc -l)
        ((count < $2)) || return 0
        [[ $now != stopped && $now != failed* ]] ||
            fail "$1 ended after $count beats ($now): $(last "$1")"
        ((SECONDS < $3)) ||
            fail "$1 printed only $count of $2 beats in time: $(halted "$1") $(oops) $(last "$1")"
        sleep 1
    done
}

root_booted
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
[[ -x /usr/bin/openvmm ]] || fail "no /usr/bin/openvmm: the root image has no openvmm-hv"
say "OpenVMM is $(rpm -q openvmm-hv 2>/dev/null || echo 'not from openvmm-hv')"
need_hv
# hv's TSC rate, as in child-linux/driver.sh.
hz=$(dmesg | sed -n 's/.*hvdrv: found hv: .*, TSC at \([0-9][0-9]*\) Hz$/\1/p' | tail -n 1)
tsc_khz=$((${hz:-0} / 1000))
((tsc_khz > 0)) || fail "can't find hv's TSC rate in hvdrv's log"

mkdir -p /run/hv-test "$dir" || fail "can't create /run/hv-test and $dir"
for name in "${children[@]}"; do
    run "$name" "$name" --memory-backing-file "$dir/$name.mem"
done
deadline=$((SECONDS + boot * timeout_scale))
for name in "${children[@]}"; do
    counted "$name" "$before" "$deadline"
done
declare -A saved up
for name in "${children[@]}"; do
    save "$name" "$dir/$name.snapshot"
    hvctl stop "$name" || fail "hvctl stop $name failed"
    read -r _ "saved[$name]" "up[$name]" < <(beats "$name" | tail -n 1)
    say "$name is saved, after beat ${saved[$name]}"
done
# A child whose clock ran on while it was saved would show at least this much.
sleep $((stopped * timeout_scale))
deadline=$((SECONDS + first_beat * timeout_scale))
for name in "${children[@]}"; do
    run "$name" "$name-restored" --restore-snapshot "$dir/$name.snapshot"
done
for name in "${children[@]}"; do
    counted "$name-restored" 1 "$deadline"
done
# The children go on printing, so a last line may be a piece of one: the driver waits for one line more
# than it checks.
deadline=$((SECONDS + (after + 1) * slowest * timeout_scale))
for name in "${children[@]}"; do
    counted "$name-restored" $((after + 1)) "$deadline"
    mapfile -t -n "$after" lines < <(beats "$name-restored")
    read -r from first since <<<"${lines[0]}"
    read -r to _ until <<<"${lines[after - 1]}"
    # A line that the save cut in two counts on neither side.
    ((first == saved[$name] + 1 || first == saved[$name] + 2)) ||
        fail "$name went on at beat $first, after beat ${saved[$name]}"
    for i in "${!lines[@]}"; do
        read -r _ beat _ <<<"${lines[i]}"
        ((beat == first + i)) ||
            fail "$name printed beat $beat after its restore where $((first + i)) was due"
    done
    # The child sleeps for a second on its own clock before each beat. A clock that went back while the
    # child slept only makes the first beat late.
    over=$(((since - up[$name]) * 10)) beats=$((first - saved[$name]))
    ((over >= beats * 1000 && over <= beats * slowest * timeout_scale * 1000)) ||
        fail "$name's clock went on by $over ms from beat ${saved[$name]} to beat $first, over its save"
    # The nine seconds or so between the lines, on both clocks.
    took=$((to - from)) ran=$(((until - since) * 10)) apart=$((took - ran))
    ((${apart#-} * 100 <= took * drift * timeout_scale)) ||
        fail "$name's beats after its restore took $took ms, but $ran ms on its own clock"
    ((took <= (after - 1) * slowest * timeout_scale * 1000)) ||
        fail "$name's $((after - 1)) seconds after its restore took $took ms"
    stage=${name#stage-}
    for partition in "$name" "$name-restored"; do
        [[ $(joined "$partition") == *"the partition runs in stage ${stage^},"* ]] ||
            fail "$partition doesn't run in stage ${stage^}"
    done
    say "$name went on at beat $first after its restore, $over ms after beat ${saved[$name]} on its" \
        "clock, and its next $((after - 1)) seconds took $took ms, $ran ms on its clock"
done
for name in "${children[@]}"; do
    hvctl stop "$name-restored" || fail "hvctl stop $name-restored failed"
    hvctl destroy "$name-restored" || fail "hvctl destroy $name-restored failed"
    hvctl destroy "$name" || fail "hvctl destroy $name failed"
done
rm -rf "$dir"
[[ -z $(oops) ]] || fail "the root oopsed: $(oops)"
say passed
finish r
