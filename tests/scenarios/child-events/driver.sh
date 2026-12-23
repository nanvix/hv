#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child-events and svm-child-events scenarios' driver (tests/scenarios/child-events.toml; #2805).
# The root's command line starts it from hv's ESP, which it mounts at /run/hv-esp, as a unit of its
# own. Once the root has booted and hvdrv has found hv, it runs two children at once through hvctl,
# `stage-a` and `stage-b`, each in the stage that its manifest names. OpenVMM boots both from the
# root test payloads' image (tests/payloads, `child`), which asks for each event that it waits for by
# its command of OpenVMM's console, on a line `payloads: console: <command>`. The driver types the
# command there, once: `nmi`, or `shutdown --acpi`, which presses the power button. It also relays
# each child's console to the root's, after the partition's name. It ends the run through
# isa-debug-exit: 0x30 once both children ran in their stages, asked for every event that their
# checks need, passed those checks, took each NMI that the driver typed once, and powered off; and
# 0x31 after a line that says what failed.
#
# Usage: driver.sh child-events
set -uo pipefail

scenario=child-events
# `fail` ends the run with 0x31.
fail_code=1
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# The partitions, how many NMIs and presses of the power button each one asks for, and how long they
# may take, in seconds.
children=(stage-a stage-b) nmis=5 presses=5 timeout=120
# shellcheck source=../lib/hv-test.sh
source "$esp/lib/hv-test.sh" || exit 1

# type_at <name> <command>: types the command at the console of the partition's OpenVMM, and notes it
# in /run/hv-test/<name>.typed. OpenVMM reads its console's commands from its standard input, a pipe
# from hvctl that root can write to (docs/hvctl.md).
type_at() {
    local pid
    pid=$(systemctl show --property MainPID --value "hv-partition@$1.service")
    printf '%s\n' "$2" >"/proc/$pid/fd/0" || return
    printf '%s\n' "$2" >>"/run/hv-test/$1.typed"
}

# serve <name>: relays the partition's console as `relay` does, and types each command that its
# payload asks for. It types a second after the line came: the payload waits by then, in its loop or
# halted, as its check needs.
serve() {
    local line command
    journal --unit "hv-partition@$1.service" --boot --follow --lines all | rejoin |
        while IFS= read -r line; do
            kmsg "$1: $line"
            command=${line#payloads: console: }
            case $command in
            "$line") ;;
            nmi | "shutdown --acpi")
                sleep 1
                type_at "$1" "$command" || say "can't type $command at $1's console"
                ;;
            *) say "$1 asks for a command that the driver doesn't type: $command" ;;
            esac
        done
}

root_booted
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
[[ -x /usr/bin/openvmm ]] || fail "no /usr/bin/openvmm: the root image has no openvmm-hv"
say "OpenVMM is $(rpm -q openvmm-hv 2>/dev/null || echo 'not from openvmm-hv')"
need_hv

mkdir -p /run/hv-test || fail "can't create /run/hv-test"
for name in "${children[@]}"; do
    : >"/run/hv-test/$name.typed" || fail "can't write /run/hv-test/$name.typed"
    hvctl create "$esp/$name.toml" || fail "hvctl create $name failed"
done
for name in "${children[@]}"; do
    hvctl start "$name" || fail "hvctl start $name failed"
    say "started $name"
    serve "$name" &
done

deadline=$((SECONDS + timeout))
for name in "${children[@]}"; do
    # A child that an event doesn't reach waits for it for good.
    while
        now=$(status "$name")
        [[ $now != stopped && $now != failed* ]]
    do
        ((SECONDS < deadline)) || fail "$name isn't done after $timeout s ($now): $(last "$name")"
        sleep 2
    done
    # The relay can take the child's last lines after systemd has seen its VMM end.
    for _ in {1..10}; do
        relayed "$name" | grep -E 'payloads: (passed|failed)' >/dev/null && break
        sleep 1
    done
    out=$(joined "$name")
    [[ $now == stopped && $out == *"payloads: passed"* ]] ||
        fail "$name failed ($now): $(grep '^FAIL: ' <<<"$out" | paste -s -d '|') $(last "$name")"
    stage=${name#stage-}
    stage=${stage^^}
    [[ $out == *"the partition runs in stage $stage,"* ]] ||
        fail "$name doesn't run in stage $stage: $(grep -o 'the partition runs in .*' <<<"$out")"
    took=$(sed -n 's/^payloads: took \([0-9]*\) NMIs$/\1/p' <<<"$out")
    typed=$(grep -c -x nmi "/run/hv-test/$name.typed")
    pressed=$(grep -c -x "shutdown --acpi" "/run/hv-test/$name.typed")
    [[ $typed == "$nmis" && $took == "$typed" ]] ||
        fail "$name took ${took:-no} NMIs, and the driver typed $typed, for the $nmis that it asks for"
    [[ $pressed == "$presses" ]] ||
        fail "$name asked for $pressed presses of the power button, not $presses"
    say "$name ran in stage $stage, took each of its $took NMIs once, and passed its EOI checks"
done

for name in "${children[@]}"; do
    hvctl destroy "$name" || fail "hvctl destroy $name failed"
done
[[ -z $(oops) ]] || fail "the root oopsed: $(oops)"
say passed
finish 0
