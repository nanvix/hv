#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child-restart scenario's driver (tests/scenarios/child-restart.toml; docs/PLAN.md section 9.4,
# `child-tests`; docs/hvctl.md, "Restarts"). The root's command line starts it from hv's ESP, which
# it mounts at /run/hv-esp, as a unit of its own. Once the root has booted and hvdrv has found hv,
# it runs flat test partitions, hv-testvmm running reset-payload, which resets its machine at once,
# so that hv-testvmm exits with status 3, as OpenVMM does on a guest's reset:
# - `looping`, whose manifest says `on_reset = "restart"` and `max_restarts = 2`, must run three
#   times, its start and two restarts, and then fail at its restart limit; `hvctl start` must clear
#   the limit, for three runs more; and a stop while it waits to restart after its second restart
#   must leave it stopped, with the limit spent, which `hvctl start` must clear too: its manifest
#   enables its service, which systemd keeps loaded, with the limit, while it's stopped;
# - `once`, whose manifest keeps the default, `on_reset = "stop"`, must fail with status 3 after
#   one run.
# hvctl must write looping's drop-in, and remove it with the partition, and hv must hold as many
# children as before once both partitions are gone. It ends the run through isa-debug-exit: 0x30
# once all of that holds, and 0x31 after a line that says what failed.
#
# Usage: driver.sh child-restart
set -uo pipefail

scenario=child-restart
# `fail` ends the run with 0x31.
fail_code=1
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# The drop-in that hvctl writes for looping's service.
drop_in=/etc/systemd/system/hv-partition@looping.service.d/hvctl.conf
# shellcheck source=../lib/hv-test.sh
source "$esp/lib/hv-test.sh" || exit 1

# retry <what> <command>...: runs <command> until it succeeds, for up to two minutes.
retry() {
    local what=$1
    shift
    for _ in {1..1200}; do
        "$@" && return 0
        sleep 0.1
    done
    die "timed out waiting for $what"
}

# dump: says what hvctl and systemd know of the partitions' services, their journals, and the state
# and kernel stack of each VMM thread, for a failure's diagnosis.
dump() {
    local name proc task
    {
        hvctl list
        hvctl stats
        for name in looping once; do
            systemctl show "hv-partition@$name.service" --property \
                ActiveState,SubState,Result,NRestarts,ExecMainCode,ExecMainStatus,MainPID
            journalctl --no-pager --quiet --output short-monotonic --boot --lines 40 \
                --unit "hv-partition@$name.service"
        done
        for proc in /proc/[0-9]*; do
            [[ $(cat "$proc/comm" 2>/dev/null) == hv-testvmm ]] || continue
            for task in "$proc"/task/*; do
                echo "${task#/proc/}: $(grep -m1 '^State' "$task/status") in $(cat "$task/wchan")"
                cat "$task/stack"
            done
        done
    } 2>&1 | while IFS= read -r line; do
        say "dump: $line"
    done
}

# die <words>: dumps the partitions' state, then fails the run with <words>.
die() {
    dump
    fail "$@"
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

# back: whether hv holds as many children as before the run's.
back() {
    [[ $(children) == "$before" ]]
}

# runs <name> <count>: whether the partition's payload greeted <count> times in this boot, once a
# run, all its service's runs included.
runs() {
    local greetings
    greetings=$(journalctl --no-pager --quiet --output cat --unit "hv-partition@$1.service" --boot |
        grep -c -F "reset-payload: resetting")
    [[ $greetings == "$2" ]]
}

# limited <name>: whether the partition's service failed at its restart limit.
limited() {
    [[ $(status "$1") == *"restart limit"* ]]
}

# shows <name> <state>: whether `hvctl list` shows the partition in exactly that state.
shows() {
    [[ $(status "$1") == "$2" ]]
}

root_booted
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
[[ -r $esp/reset-payload.bin ]] || fail "no reset-payload.bin on hv's ESP"
need_hv

before=$(children)
[[ $before =~ ^[0-9]+$ ]] || fail "hvctl stats doesn't show partitions as a number"

hvctl create "$esp/looping.toml" >/dev/null || fail "hvctl create looping failed"
[[ -r $drop_in ]] || fail "hvctl create wrote no drop-in for looping's service"
hvctl start looping || die "hvctl start looping failed"
retry "looping's restart limit" limited looping
shows looping "failed (status 3, restart limit) (restarted 2 times)" ||
    die "looping is $(status looping), not failed at its limit after 2 restarts"
# The journal may take in a run's lines after systemd sees its VMM end.
retry "looping's 3 runs" runs looping 3
say "looping reset 3 times: it was restarted twice, and then failed at its restart limit"

hvctl start looping || die "hvctl start looping failed at its limit"
retry "looping's 3 runs more" runs looping 6
retry "looping's restart limit again" limited looping
shows looping "failed (status 3, restart limit) (restarted 2 times)" ||
    die "looping is $(status looping), not failed at its limit after 2 restarts again"
say "hvctl start cleared the limit: looping ran 3 more times"

# A stop while looping waits to restart cancels the restart, and leaves looping stopped with its
# start limit spent, which systemd keeps, since looping's manifest enables its service: `hvctl
# start` must clear it. The stop must come within the second that systemd waits before the restart
# that the limit would refuse, after the second one, so this tries up to five times, and says which
# one it took, for the margin.
for attempt in 1 2 3 4 5; do
    hvctl start looping || die "hvctl start looping failed at its limit"
    for _ in {1..1200}; do
        state=$(status looping)
        [[ $state == "restarting (restarted 2 times)" || $state == *"restart limit"* ]] && break
        sleep 0.1
    done
    if [[ $state == restarting* ]]; then
        hvctl stop looping || die "hvctl stop looping failed while it waited to restart"
    fi
    shows looping "stopped (restarted 2 times)" && break
    ((attempt < 5)) || die "no stop came while looping waited to restart: it is $(status looping)"
done
hvctl start looping || die "hvctl start looping failed after a stop while it waited to restart"
retry "looping's restart limit after the stop" limited looping
shows looping "failed (status 3, restart limit) (restarted 2 times)" ||
    die "looping is $(status looping), not failed at its limit after 2 restarts, after the stop"
say "a stop while looping waited to restart left it stopped, and hvctl start cleared its limit;" \
    "the stop came on attempt $attempt of 5"

hvctl create "$esp/once.toml" >/dev/null || fail "hvctl create once failed"
hvctl start once || die "hvctl start once failed"
retry "once's end" shows once "failed (status 3)"
retry "once's run" runs once 1
sleep 2
runs once 1 || die "once ran again, though its manifest keeps on_reset = \"stop\""
say "once failed with its guest's reset, and wasn't restarted"

for name in looping once; do
    hvctl destroy "$name" || die "hvctl destroy $name failed"
done
[[ ! -e $drop_in ]] || fail "hvctl destroy left looping's drop-in"
# hvdrv tears a partition down when its VMM's /dev/hv file closes, which may come just after
# systemd sees the VMM end.
retry "hv to let the children go" back
[[ -z $(oops) ]] || fail "the root oopsed: $(oops)"
say passed
finish 0
