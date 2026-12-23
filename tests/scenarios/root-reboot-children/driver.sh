#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The root-reboot-children scenario's driver (tests/scenarios/root-reboot-children.toml;
# docs/PLAN.md section 9.4, `child-tests`). The root's command line starts it from hv's ESP, which
# it mounts at /run/hv-esp, as a unit of its own, on every boot. On the first boot, once the root
# has booted and hvdrv has found hv, it marks the root disk, starts two flat test partitions,
# hv-testvmm running map-payload under its map stress, which runs until the reset, and once both
# run, reboots the root at once, without stopping a service or syncing, so that both children still
# run when Linux resets the machine. On the second boot, which its mark tells apart, hv must hold no
# child, `hvctl log` must show the first boot's last lines, which hv replays from its persistent log
# region, and a new child must run to its exit, after which hv holds no child again. It ends the run
# through isa-debug-exit: 0x30 once all of that holds, and 0x31 after a line that says what failed.
# The bare-metal stick runs it too, as its test root-reboot-children (lib/hv-test.sh): there the
# runner reboots the root, at the driver's request (`again`), and its HV_BM_AGAIN tells the second
# boot apart, since the stick's root disk keeps an earlier run's mark.
#
# Usage: driver.sh root-reboot-children
set -uo pipefail

scenario=root-reboot-children
# `fail` ends the run with 0x31.
fail_code=1
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# The file that marks the second boot. The root disk is a snapshot, which keeps its writes until
# QEMU exits, across the reset.
mark=/var/lib/hv-test-root-reboot-children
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

# none: whether hv holds no child.
none() {
    [[ $(children) == 0 ]]
}

root_booted
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
for payload in map-payload child-payload; do
    [[ -r $esp/$payload.bin ]] || fail "no $payload.bin on hv's ESP"
done
need_hv

# The first boot starts the children, and the second, after the reset, checks what's left: under
# QEMU, the mark tells them apart, and on the stick, the runner's HV_BM_AGAIN.
first=
if [[ -n $stick ]]; then
    [[ -n ${HV_BM_AGAIN:-} ]] || first=yes
else
    [[ -e $mark ]] || first=yes
fi
if [[ -n $first ]]; then
    none || fail "hv holds $(children) children before the scenario starts any"
    # The mark goes to disk first: the reboot syncs nothing, so that it comes at once.
    if [[ -z $stick ]]; then
        { touch "$mark" && sync; } || fail "can't mark the root disk"
    fi
    for name in left right; do
        hvctl create "$esp/$name.toml" >/dev/null || fail "hvctl create $name failed"
        hvctl start "$name" || fail "hvctl start $name failed"
    done
    for name in left right; do
        retry "$name's payload" printed "$name" "map-payload: reading and writing"
    done
    say "both children run"
    for name in left right; do
        is "$name" running ||
            fail "$name is $(status "$name") before the reboot, not running: $(last "$name")"
    done
    [[ $(children) == 2 ]] || fail "hv holds $(children) children, not 2, before the reboot"
    say "rebooting with 2 children running"
    # On the stick, the runner reboots as things stand, seconds after the test's exit, which the map
    # stress's rounds outlast.
    [[ -z $stick ]] || again
    # reboot(2) at once, with no service stopped and no file system unmounted, so that the
    # children's VMMs are still running their VPs when Linux resets the machine; and no sync, which
    # could outlast them. systemd's reboot command takes --no-sync, and does all that with one
    # --force; systemctl reboot has no --no-sync. If it returns, the kernel's SysRq b resets the
    # machine as abruptly, if the kernel has SysRq.
    reboot --force --no-sync
    say "reboot --force --no-sync returned $?; resetting through SysRq b"
    echo b >/proc/sysrq-trigger
    sleep 60
    fail "the root didn't reboot"
fi

say "back after the reboot"
none || fail "hv holds $(children) children after the reboot, not 0"
hvctl log | grep -F "previous boot: " >/dev/null ||
    fail "hvctl log shows none of the first boot's lines, which hv replays after a reset"
# A partition of its own: the first boot's manifests may still be installed, since the root disk
# keeps what reached it.
hvctl create "$esp/after.toml" >/dev/null || fail "hvctl create after failed"
hvctl start after || fail "hvctl start after failed"
retry "the new child's exit" ended after
is after stopped || fail "the new child's VMM ended $(status after), not stopped: $(last after)"
# The journal may take in the VMM's last line after the unit has stopped.
retry "the new child's last line" printed after "child-payload: done"
say "a new child ran to its exit"
hvctl destroy after || fail "hvctl destroy after failed"
# hvdrv tears a partition down when its VMM's /dev/hv file closes, which may come just after
# systemd sees the VMM end.
retry "hv to let the new child go" none
[[ -z $(oops) ]] || fail "the root oopsed: $(oops)"
say passed
finish 0
