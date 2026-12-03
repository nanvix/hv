#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The lifecycle-churn scenario's driver (tests/scenarios/lifecycle-churn.toml; docs/PLAN.md section
# 9.4, `child-tests`). The root's command line starts it from hv's ESP, which it mounts at
# /run/hv-esp, as a unit of its own. Once the root has booted and hvdrv has found hv, it takes a
# flat test partition, hv-testvmm running child-payload (tests/child-payload), through create,
# start, stop, and destroy, again and again: the odd cycles stop the payload with `hvctl stop` once
# it ticks, and the even ones let it run to its exit. After each cycle, hv must hold as many
# children as before the first one (`hvctl stats`), and its frame census must be back where it was
# (`hvctl stats --frames`; docs/architecture/memory.md): as many frames in each class, so that no
# frame leaked into hv's pool or stayed shared with the destroyed child. It ends the run through
# isa-debug-exit: 0x30 once every cycle passes, and 0x31 after a line that says what failed.
#
# Usage: driver.sh lifecycle-churn
set -uo pipefail

scenario=lifecycle-churn
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# The partition, from its manifest on hv's ESP.
name=churn
unit=hv-partition@$name.service
cycles=20
# The classes of hv's frame census, which add up to its frames.
classes=(hv root shared pool_free pool_used reserved)
# hv's frame census, by class (`sample`), and the census from before the first cycle.
declare -A census before
# The service invocation whose console output `output` reads.
run=

say() {
    echo "hv-test: $scenario: $*" >/dev/kmsg
}

# finish <value>: ends the run through isa-debug-exit at I/O port 0xf4, with <value> in hex.
finish() {
    # QEMU exits as soon as it gets the value: let the console catch up first.
    sleep 2
    printf '%b' "\\x$1" | dd of=/dev/port bs=1 seek=$((0xf4)) count=1 status=none
    sleep 60
    exit 1
}

fail() {
    say "FAIL: $*"
    finish 31
}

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

# state: the partition's state, as `hvctl list` shows it, such as "running" or "stopped"; nothing
# once it's gone. The root image has no awk.
state() {
    local partition state
    while read -r partition _ state _; do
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

# sample: reads hv's counters: the children that it holds into `partitions`, from one `hvctl
# stats`, and its frame census into `census`, from one `hvctl stats --frames`. Fails unless both
# calls succeed and show each count as a number, and the census's classes add up to its frames.
sample() {
    local stats key value sum=0
    stats=$(hvctl stats) || fail "hvctl stats failed"
    partitions=''
    while read -r key value; do
        if [[ $key == partitions ]]; then
            partitions=$value
        fi
    done <<<"$stats"
    [[ $partitions =~ ^[0-9]+$ ]] || fail "hvctl stats doesn't show partitions as a number"
    stats=$(hvctl stats --frames) || fail "hvctl stats --frames failed: hv must serve its census"
    census=()
    while read -r key value; do
        census[$key]=$value
    done <<<"$stats"
    for key in frames "${classes[@]}"; do
        [[ ${census[$key]:-} =~ ^[0-9]+$ ]] ||
            fail "hvctl stats --frames doesn't show $key as a number"
    done
    for key in "${classes[@]}"; do
        sum=$((sum + census[$key]))
    done
    ((sum == census[frames])) ||
        fail "hv's census classes add up to $sum frames, not ${census[frames]}: $(shown census)"
}

# shown <census>: the census in the associative array <census>, on one line.
shown() {
    local -n counts=$1
    local key line=''
    for key in frames "${classes[@]}"; do
        line+="${line:+, }$key ${counts[$key]}"
    done
    echo "$line"
}

# kept: whether the census matches the one from before the first cycle, class by class.
kept() {
    local key
    for key in frames "${classes[@]}"; do
        ((census[$key] == before[$key])) || return 1
    done
}

# output: the latest run's console output so far.
output() {
    journalctl --no-pager --quiet --output cat "_SYSTEMD_INVOCATION_ID=$run"
}

printed() {
    [[ $(output) == *"$1"* ]]
}

state=$(systemctl is-system-running --wait)
say "the root booted ($state)"

# What the root image must hold, before what hv and hvdrv must do.
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
[[ -r $esp/child-payload.bin ]] || fail "no child-payload.bin on hv's ESP"

# hvdrv creates /dev/hv once it has found hv, whose calls it needs.
for _ in {1..60}; do
    [[ -c /dev/hv ]] && break
    sleep 1
done
[[ -c /dev/hv ]] || fail "no /dev/hv after 60 s"
say "/dev/hv is there"

sample
children=$partitions
for key in "${!census[@]}"; do
    before[$key]=${census[$key]}
done
((children > 0 || before[shared] == 0)) ||
    fail "before: hv holds no child, yet ${before[shared]} frames are shared with one"
say "before: $children partitions; $(shown before)"

for ((cycle = 1; cycle <= cycles; cycle++)); do
    hvctl create "$esp/$name.toml" >/dev/null || fail "cycle $cycle: hvctl create failed"
    is stopped || fail "cycle $cycle: the new partition isn't stopped"
    hvctl start "$name" || fail "cycle $cycle: hvctl start failed"
    run=$(systemctl show --property InvocationID --value "$unit")
    retry "cycle $cycle's first tick" printed "child-payload: tick 1 of"
    # While the child runs, hv holds it, the child's memory is shared with it, and pool frames hold
    # its metadata: the counters see all of it.
    sample
    ((partitions == children + 1)) ||
        fail "cycle $cycle: hv holds $partitions partitions while the child runs, not $((children + 1))"
    shared=$((census[shared] - before[shared]))
    using=$((census[pool_used] - before[pool_used]))
    ((shared > 0)) || fail "cycle $cycle: no frame is shared with the running child"
    ((using > 0)) || fail "cycle $cycle: no pool frame holds the running child's metadata"
    if ((cycle % 2)); then
        # The stop must find the payload running, and end it before its exit: it ticks for about 5 s.
        is running || fail "cycle $cycle: the partition is $(state), not running, before hvctl stop"
        hvctl stop "$name" || fail "cycle $cycle: hvctl stop failed"
        is stopped || fail "cycle $cycle: hvctl stop left the partition $(state)"
        # The journal may still take in what the payload printed before the stop.
        sleep 1
        if printed "child-payload: done"; then
            fail "cycle $cycle: the payload ran to its exit, so hvctl stop didn't stop it"
        fi
        how=stopped
    else
        retry "cycle $cycle's exit" ended
        is stopped || fail "cycle $cycle: the VMM ended $(state)"
        # The journal may take in the VMM's last line after the unit has stopped.
        retry "cycle $cycle's last line" printed "child-payload: done"
        how=exited
    fi
    hvctl destroy "$name" || fail "cycle $cycle: hvctl destroy failed"
    [[ -z $(state) ]] || fail "cycle $cycle: hvctl list still shows the partition"
    # hvdrv tears the partition down when the VMM's /dev/hv file closes, which may come just after
    # systemd sees the VMM end.
    for _ in {1..50}; do
        sample
        ((partitions == children)) && kept && break
        sleep 0.1
    done
    ((partitions == children)) || fail "cycle $cycle: hv holds $partitions partitions, not $children"
    kept || fail "cycle $cycle: hv's census is $(shown census), not $(shown before)"
    say "cycle $cycle of $cycles: $how, then destroyed; $shared frames were shared with it, and" \
        "$using pool frames held its metadata; the census is back"
done

say passed
finish 30
