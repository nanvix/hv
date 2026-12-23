#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child-tests-stick scenario's driver (tests/scenarios/child-tests-stick.toml). The root's
# command line starts it from hv's ESP, which it mounts at /run/hv-esp, as a unit of its own. Once
# the root has booted and hvdrv has found hv, it runs child tests as the bare-metal stick's runner
# does (docs/bare-metal.md, "Tests"): root/hv-bm/child-test.sh under each test's name, in a process
# group of its own, with the runner's environment and `--out`, its output in a log, and the tree on
# hv's ESP, which holds what hv-tools-tests holds in /usr/lib/hv/tests/esp. It checks that:
# - a driver that fails on the stick exits with status 1 and its reason last, and never writes port
#   0xf4, which here would end the run;
# - child-test.sh refuses a native boot;
# - child-triple-fault passes, though a stale partition of its own was installed, and leaves none;
# - map-stress, stopped with SIGTERM while its child runs, and with SIGKILL 10 s later if it still
#   runs, as the runner stops a test that runs out of time, leaves no partition, but its child's
#   output; then hv holds no child;
# - root-reboot-children's first run asks to run again after a reboot: it exits with status 75, and
#   leaves its two children running, for the reset to end.
# It ends the run through isa-debug-exit: 0x30 once all of that holds, and 0x31 after a line that
# says what failed.
#
# Usage: driver.sh child-tests-stick
set -uo pipefail

scenario=child-tests-stick
# `fail` ends the run with 0x31.
fail_code=1
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# Where the tests' programs go, and where their directories and logs do, as on the stick.
bin=/run/hv-bm/bin
results=/run/hv-bm/results
# shellcheck source=../lib/hv-test.sh
source "$esp/lib/hv-test.sh" || exit 1

# installed: the partitions that `hvctl list` shows, on one line.
installed() {
    local partition
    hvctl list | tail -n +2 | while read -r partition _; do
        echo "$partition"
    done | paste -s -d ' '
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

# reason <test>: the last line of the test's output that isn't blank, which the runner takes for
# the test's reason.
reason() {
    grep -v '^[[:space:]]*$' "$results/$1.log" | tail -n 1
}

# greeted: whether map-stress's child runs, and its payload has greeted, so that a SIGTERM stops a
# running child, whose output there is to save.
greeted() {
    [[ $(status stress) == running* && $(output stress) == *"map-payload: reading and writing"* ]]
}

# start <stage> <test>: starts the test as the runner does on a boot of <stage>, in the background.
start() {
    HV_BM_RUN=check HV_BM_STEP=children HV_BM_SEQ=0000 HV_BM_STAGE=$1 HV_BM_RESULTS=$results \
        HV_TEST_TREE=/run/hv-esp setsid "$bin/$2" --out "$results/$2" >"$results/$2.log" 2>&1 &
}

root_booted
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
need_hv
mkdir -p "$bin" "$results" || fail "can't make $bin and $results"
for test in child-triple-fault map-stress root-reboot-children; do
    install -m 755 "$esp/child-test.sh" "$bin/$test" || fail "can't install $bin/$test"
done
[[ -z $(installed) && $(children) == 0 ]] || fail "partitions before the tests: $(installed)"

HV_BM_STAGE=hv bash -c "scenario=failing fail_code=1; source $esp/lib/hv-test.sh; fail on purpose" \
    >"$results/failing.log" 2>&1
code=$?
((code == 1)) || fail "a failing driver exited with status $code on the stick, not 1"
[[ $(reason failing) == "hv-test: failing: FAIL: on purpose" ]] ||
    fail "a failing driver's last line is '$(reason failing)', not its reason"
say "a failing driver exits with status 1 on the stick, with its reason last"

start native map-stress
wait $!
code=$?
((code == 1)) || fail "map-stress exited with status $code on a native boot, not 1"
[[ $(reason map-stress) == "map-stress: a child test needs hv, and this is a native boot" ]] ||
    fail "map-stress's last line on a native boot is '$(reason map-stress)'"
say "child-test.sh refuses a native boot"

# A stale partition of the test's own, as a reset during an earlier run would leave.
hvctl create "$esp/steady.toml" >/dev/null || fail "hvctl create steady failed"
start hv child-triple-fault
wait $!
code=$?
((code == 0)) || fail "child-triple-fault exited with status $code: $(reason child-triple-fault)"
[[ $(reason child-triple-fault) == "hv-test: child-triple-fault: passed"* ]] ||
    fail "child-triple-fault's last line is '$(reason child-triple-fault)'"
[[ -z $(installed) ]] || fail "child-triple-fault left $(installed)"
say "child-triple-fault passed over a stale steady, and left no partition"

start hv map-stress
test=$!
for _ in {1..600}; do
    greeted && break
    kill -0 "$test" 2>/dev/null || break
    sleep 0.1
done
greeted || fail "map-stress's child never ran: $(reason map-stress)"
kill -TERM -- "-$test"
for _ in {1..100}; do
    kill -0 "$test" 2>/dev/null || break
    sleep 0.1
done
kill -KILL -- "-$test" 2>/dev/null
wait "$test"
code=$?
((code == 143 || code == 137)) || fail "map-stress exited with status $code after SIGTERM"
[[ -z $(installed) ]] || fail "map-stress left $(installed) after SIGTERM"
grep -q -F "map-payload: reading and writing" "$results/map-stress/stress.log" ||
    fail "map-stress didn't save its child's output"
for _ in {1..600}; do
    [[ $(children) == 0 ]] && break
    sleep 0.1
done
[[ $(children) == 0 ]] || fail "hv holds $(children) children after map-stress, not 0"
say "map-stress stopped on SIGTERM with status $code, saved its child's output, and left no partition"

# root-reboot-children's first run asks the runner to run it again after a reboot: it ends with
# status 75, and leaves both of its children running, for the reset to end. Without a runner here,
# this destroys them itself.
start hv root-reboot-children
wait $!
code=$?
((code == 75)) || fail "root-reboot-children exited with status $code, not 75: $(reason root-reboot-children)"
[[ $(reason root-reboot-children) == "hv-test: root-reboot-children: asking the runner to run"* ]] ||
    fail "root-reboot-children's last line is '$(reason root-reboot-children)'"
for name in left right; do
    [[ $(status "$name") == running* ]] ||
        fail "$name is $(status "$name") after the 75, not running: $(last "$name")"
done
say "root-reboot-children asked to run again, with both children running"
for name in left right; do
    hvctl destroy "$name" >/dev/null || fail "hvctl destroy $name failed"
done
for _ in {1..600}; do
    [[ $(children) == 0 ]] && break
    sleep 0.1
done
[[ $(children) == 0 ]] || fail "hv holds $(children) children after root-reboot-children's, not 0"

say passed
finish 0
