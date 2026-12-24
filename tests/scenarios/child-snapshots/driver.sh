#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child-snapshots and svm-child-snapshots scenarios' driver (tests/scenarios/child-snapshots.toml;
# #2980). The root's command line starts it from hv's ESP, which it mounts at /run/hv-esp, as a unit
# of its own. Its children run the root test payloads' image (tests/payloads) through hvctl, in stage
# B and then in stage A.
# 1. One child in each stage checks that an INIT drops the interrupts that wait for a CPU, and powers
#    off (`child=resets`).
# 2. The others go through rounds in which something waits for a CPU a good part of the time
#    (`child=rounds`). The driver has OpenVMM save each one at a random moment, and a new OpenVMM
#    restore it, where it must go on with its rounds. The payload checks each round, and ends if one
#    goes wrong. By OpenVMM's log, something must have waited for a CPU in at least one of the saves,
#    or they would show nothing.
# It ends the run through isa-debug-exit: "r" (0x72) once all children passed, and "f" (0x66) after a
# line that says what failed.
#
# Usage: driver.sh child-snapshots
set -uo pipefail

scenario=child-snapshots
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
stages=(b a)
# How many children the driver saves in each stage. If nothing waited for a CPU in any of the saves,
# it goes on until something does, up to six times as many: on the KVM lane's Intel jobs, something
# waits in only about one save of six in stage B. And how many of its rounds a child prints before its
# save, and after its restore, at most one in about 100 ms.
saves=10 before=1 after=2
# How long a child may take for its lines, or to power off, in seconds. A run under KVM multiplies it
# by `timeout_scale` (child-linux/timeouts-kvm-short.sh).
timeout=60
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
timeout=$((timeout * timeout_scale))

# run <cases> <stage> <partition> <option> <path>: a child in the stage, with the payload's cases.
run() {
    run_child child "$3" "$4" "$5" -e "s/@CASES@/child=$1/" -e "s/@STAGE@/$2/"
}

# in_stage <partition> <output>: checks that the partition runs in the loop's stage.
in_stage() {
    [[ $2 == *"the partition runs in stage ${stage^},"* ]] || fail "$1 doesn't run in stage ${stage^}"
}

# numbers: the rounds that a child printed, from its output on the standard input.
numbers() {
    sed -n 's/^round \([0-9][0-9]*\)$/\1/p'
}

# printed <partition> <lines>: waits until the partition's child has printed that many of its rounds,
# and leaves their numbers in `rounds`, and the partition's output in `out`.
printed() {
    local deadline=$((SECONDS + timeout)) now
    while :; do
        # The state first: the output read after it holds all that the child printed until then.
        now=$(status "$1")
        out=$(joined "$1")
        # The rounds have no end.
        [[ $now != stopped && $now != failed* && $out != *"FAIL: "* ]] ||
            fail "$1 went wrong ($now): $(grep -e '^FAIL: ' -e '^payloads: ' <<<"$out" | tail -n 4 | paste -s -d '|')"
        mapfile -t rounds < <(numbers <<<"$out")
        ((${#rounds[@]} < $2)) || break
        ((SECONDS < deadline)) ||
            fail "$1 stopped printing its rounds ($now): $(halted "$1" "$out") $(oops) $(last "$1")"
        sleep 0.2
    done
    in_stage "$1" "$out"
}

# gone <partition>: stops and destroys the partition.
gone() {
    hvctl stop "$1" || fail "hvctl stop $1 failed"
    hvctl destroy "$1" || fail "hvctl destroy $1 failed"
}

root_booted
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
[[ -x /usr/bin/openvmm ]] || fail "no /usr/bin/openvmm: the root image has no openvmm-hv"
say "OpenVMM is $(rpm -q openvmm-hv 2>/dev/null || echo 'not from openvmm-hv')"
need_hv
mkdir -p /run/hv-test "$dir" || fail "can't create /run/hv-test and $dir"
# As it saves a VP, hv's backend in OpenVMM logs, at the debug level, what waited for the VP in hv, or
# in stage A on its way there, in the VP's run page. The partitions' services inherit the variable.
systemctl set-environment OPENVMM_LOG=info,virt_hv=debug || fail "can't set OpenVMM's log level"
waited="the VP's saved state has events that waited in hv"

for stage in "${stages[@]}"; do
    name=resets-$stage
    run resets "$stage" "$name" --memory-backing-file "$dir/$name.mem"
    deadline=$((SECONDS + timeout))
    while
        now=$(status "$name")
        [[ $now != stopped && $now != failed* ]]
    do
        ((SECONDS < deadline)) || fail "$name isn't done after $timeout s ($now): $(last "$name")"
        sleep 0.5
    done
    # journald can take the VMM's last lines after systemd has seen it end.
    for _ in {1..10}; do
        out=$(joined "$name")
        [[ $out == *"payloads: passed"* || $out == *"payloads: failed"* ]] && break
        sleep 0.5
    done
    [[ $now == stopped && $out == *"payloads: passed"* ]] ||
        fail "$name failed ($now): $(grep '^FAIL: ' <<<"$out" | paste -s -d '|') $(last "$name")"
    in_stage "$name" "$out"
    gone "$name"
    say "in stage ${stage^}, an INIT drops the interrupts that wait"
done

for stage in "${stages[@]}"; do
    count=0
    for ((n = 1; n <= saves || count == 0 && n <= 6 * saves; n++)); do
        name=$stage-$n
        run rounds "$stage" "$name" --memory-backing-file "$dir/$name.mem"
        printed "$name" "$before"
        # A moment of the 300 ms or so in which the child goes through many rounds.
        sleep "0.$((RANDOM % 3))$((RANDOM % 10))"
        save "$name" "$dir/$name.snapshot"
        out=$(joined "$name")
        # The last round before the save. The save can cut its line, and so its number.
        from=$(numbers <<<"$out" | sort -n | tail -n 1)
        # What waited at the save that went through, not at a try that OpenVMM refused. With all of the
        # child's CPUs on it, the line must fit a record of the kernel log.
        events=$(sed -n "s/.*$waited *//p" <<<"${out##*save-snapshot failed}" |
            sed 's/ nmi=false//; s/ vectors=\[\]//; s/ latched=LatchedInitSipi//' | paste -s -d '|')
        if [[ -n $events ]]; then
            count=$((count + 1))
            say "$name, saved after round $from, had something waiting: $events"
        fi
        gone "$name"
        run rounds "$stage" "$name-restored" --restore-snapshot "$dir/$name.snapshot"
        printed "$name-restored" "$after"
        # A child that booted again would say so in its first line, and count from the first round.
        if [[ $out == *"booted through "* ]] || ((rounds[0] <= from)); then
            fail "$name booted again, up to round ${rounds[0]}, instead of going on after round $from"
        fi
        gone "$name-restored"
        rm -rf "$dir/$name.mem" "$dir/$name.snapshot"
    done
    ((count > 0)) || fail "in stage ${stage^}, nothing waited for a CPU in any of $((n - 1)) saves"
    say "in stage ${stage^}, all $((n - 1)) children went on after their restore," \
        "$count of them saved while something waited for a CPU"
done
rm -rf "$dir"
[[ -z $(oops) ]] || fail "the root oopsed: $(oops)"
say passed
finish r
