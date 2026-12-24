#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The child scenarios' driver (tests/scenarios/child-linux.toml, child-linux-smp.toml,
# child-linux-hv1.toml, child-linux-apic-timer.toml, child-linux-concurrent.toml, children-4x.toml,
# children-smt-on.toml, child-azurelinux.toml, child-azurelinux-xapic.toml, windows-server.toml, and
# the stage A scenarios child-linux-smp-stagea.toml, child-linux-hv1-stagea.toml and
# child-azurelinux-stagea.toml;
# docs/PLAN.md section 9.4, `linux-child`, `child-tests`, `perf-hardening`, `windows-child`, and
# `vlapic-hv`).
# The root's command line starts it from hv's ESP, which it mounts at /run/hv-esp, as a unit of its
# own. Once the root has booted, the driver checks that the root has hvctl and OpenVMM and that
# hvdrv found hv (/dev/hv), then creates and starts the scenario's children through hvctl, whose
# services run OpenVMM with hv's backend. It relays each child's console, as `hvctl console`
# follows it, to the root's console through the kernel log, a line at a time, after the
# partition's name, as "<name>: <line>", each of the child's lines whole even where the journal
# split it. It ends the run through isa-debug-exit: "r" (0x72) once every child is up and, if it
# powers off, OpenVMM has exited, or else `hvctl stop` has stopped it; "f" (0x66) after a line that
# says what failed.
#
# Usage: driver.sh <scenario>, where <scenario> is child-linux, child-linux-smp, child-linux-hv1,
# child-linux-apic-timer, child-linux-concurrent, children-4x, children-smt-on, child-azurelinux,
# child-azurelinux-xapic, windows-server, child-linux-smp-stagea, child-linux-hv1-stagea, or
# child-azurelinux-stagea
set -uo pipefail

scenario=${1-}
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test

# The drivers' helpers: say, fail, finish, root_booted, need_hv, and the partitions' status,
# output, last, journal, rejoin, joined, relay, relayed, halted, and the root's oops (lib/hv-test.sh).
# shellcheck source=../lib/hv-test.sh
if ! source "$esp/lib/hv-test.sh"; then
    echo "hv-test: $scenario: FAIL: hv's ESP has no hv-test/lib/hv-test.sh" >/dev/kmsg
    printf f | dd of=/dev/port bs=1 seek=$((0xf4)) count=1 status=none
    exit 1
fi

# The scenario's partitions, which run at once; the manifest that they share on hv's ESP, if any,
# or else each one's own, <name>.toml, in which the driver puts each one's name in place of @NAME@,
# and hv's TSC rate in kHz in place of @TSC_KHZ@ (docs/linux-images.md); the line that each
# child prints once it's up, and the start of the line that it prints instead when something
# failed; whether the children then power off, which ends OpenVMM, or run until `hvctl stop`; and
# how long they may take to be up, in seconds. The Azure Linux child reports its boot as
# "HV_CHILD_READY: <state>" (images/azurelinux/child.yaml), after a "failed unit" line for each
# unit that failed. A line that fails the child even once it's up, if any, is `fatal`: the driver
# looks for it before the up line, and again right before `hvctl stop`. Children that power off
# `at_once` must also all have run at once, and leave hv holding as many children as before.
# Children whose `cookies` the driver checks run on a root with SMT siblings, and their VMMs each
# under a core-scheduling cookie of their own (docs/hvctl.md, "Core scheduling").
# `stages` gives each child's stage, in the order of `children` (docs/hvctl.md): `a`, where OpenVMM
# keeps the child's local APICs, as its manifest asks (`hv:stage=a`), or `b`, where hv does. A child
# that `stages` leaves out runs in stage B, OpenVMM's default. A shared manifest gets each child's
# stage in place of @STAGE@. With a child in stage B, the run fails at once unless hv reports stage
# B, and any run passes only once OpenVMM says that each child runs in its stage. Any run fails at
# once if a child's AP runs before its SIPI. Children that tick on their local APICs' timer also sleep
# `hold` seconds on it before their checks (their manifests' `hv_minimal.hold`), which the root's
# clock must confirm. `timers` gives the mode in which each child ticks on that timer, where that's
# not TSC-deadline mode: `oneshot` or `periodic` (their manifests' `hv_minimal.timer`). Children whose
# `tsa` the driver checks run a Linux that logs its mitigation of AMD's Transient Scheduler Attacks,
# which must agree with the root's. The kernels of `xapic` children must keep their APICs in xAPIC
# mode.
shared= fatal= at_once= cookies=
stages=() hold= timers=() tsa= xapic=
# What OpenVMM logs where it drops an access to the xAPIC page of a stage B child, which goes on with
# a wrong value then, or without its write. hv leaves OpenVMM the accesses that aren't aligned 4-byte
# MOVs, and OpenVMM answers a read within a register from hv's APIC (nanvix/openvmm#208). It's `fatal`
# for `child-azurelinux-xapic`, and for `child-linux`, `child-linux-smp` and `child-linux-apic-timer`,
# which stand for the other minimal children that use the page.
dropped="dropped an access to hv's xAPIC page"
case $scenario in
child-linux)
    children=(minimal) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    hold=5 fatal=$dropped
    ;;
child-linux-smp)
    children=(minimal-smp) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    hold=5 fatal=$dropped
    ;;
child-linux-hv1)
    children=(minimal-hv1) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    ;;
child-linux-apic-timer)
    children=(minimal-oneshot minimal-periodic) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL
    powers_off=1 timeout=300 hold=5 timers=(oneshot periodic) fatal=$dropped
    ;;
child-linux-concurrent)
    children=(minimal-1 minimal-2 minimal-3) shared=concurrent stages=(a b b)
    up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off= timeout=300
    ;;
children-4x)
    children=(child-1 child-2 child-3 child-4) shared=children-4x at_once=1
    up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1 timeout=300
    ;;
children-smt-on)
    children=(minimal-1 minimal-2) shared=concurrent cookies=1
    up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off= timeout=300
    ;;
child-azurelinux)
    children=(azurelinux) up="HV_CHILD_READY: running" failed="HV_CHILD_READY: " powers_off=
    timeout=600 tsa=1
    ;;
child-azurelinux-xapic)
    children=(azurelinux-xapic) up="HV_CHILD_READY: running" failed="HV_CHILD_READY: " powers_off=
    timeout=600 tsa=1 xapic=1 fatal=$dropped
    ;;
child-linux-smp-stagea)
    children=(minimal-smp-stagea) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1
    timeout=300 stages=(a) hold=5
    ;;
child-linux-hv1-stagea)
    children=(minimal-hv1-stagea) up=HV_MINIMAL_SHELL_READY failed=HV_MINIMAL_FAIL powers_off=1
    timeout=300 stages=(a)
    ;;
child-azurelinux-stagea)
    children=(azurelinux-stagea) up="HV_CHILD_READY: running" failed="HV_CHILD_READY: " powers_off=
    timeout=600 stages=(a) tsa=1
    ;;
windows-server)
    # Windows' Emergency Management Services start SAC on the child's COM1 once its kernel is up,
    # and write their record of a bugcheck there, <INSTANCE CLASSNAME="BLUESCREEN">, which can
    # follow SAC's banner, so it's fatal. The partition restarts on a reset (`on_reset`), as
    # Windows' reboots need, but the image boots without one: a restart fails the run.
    children=(windows) up="SAC started and initialized" failed=BLUESCREEN fatal=BLUESCREEN
    powers_off= timeout=1800 stages=(a)
    ;;
*)
    fail "usage: driver.sh child-linux|child-linux-smp|child-linux-hv1|child-linux-apic-timer|child-linux-concurrent|children-4x|children-smt-on|child-azurelinux|child-azurelinux-xapic|windows-server|child-linux-smp-stagea|child-linux-hv1-stagea|child-azurelinux-stagea"
    ;;
esac
for i in "${!children[@]}"; do
    : "${stages[i]:=b}"
done
# A run under KVM waits longer, by the factor that the ESP's hv-test/timeouts.sh sets: the scenario
# puts timeouts-kvm.sh there for KVM runs ([esp.kvm-files]), whose child exits cost milliseconds
# under the KVM lane's nesting (docs/ci.md, "The KVM lane").
timeout_scale=1
if [[ -r $esp/timeouts.sh ]]; then
    # shellcheck source=timeouts.sh
    source "$esp/timeouts.sh" || fail "hv's ESP's hv-test/timeouts.sh doesn't run"
fi
[[ $timeout_scale =~ ^[1-9][0-9]*$ ]] || fail "timeout_scale isn't a whole number: $timeout_scale"
timeout=$((timeout * timeout_scale))

root_booted

# What the root image must hold, before what hv and hvdrv must do.
command -v hvctl >/dev/null || fail "no hvctl: the root image has no hv-tools"
[[ -x /usr/bin/openvmm ]] || fail "no /usr/bin/openvmm: the root image has no openvmm-hv"
say "OpenVMM is $(rpm -q openvmm-hv 2>/dev/null || echo 'not from openvmm-hv')"
need_hv
if [[ -n $cookies ]]; then
    command -v coresched >/dev/null || fail "no coresched: the root image has no util-linux"
    control=$(</sys/devices/system/cpu/smt/control)
    [[ $(</sys/devices/system/cpu/smt/active) == 1 ]] ||
        fail "the root has no SMT siblings online (smt/control: $control)"
    say "the root runs on SMT siblings (smt/control: $control)"
    # The driver itself has none, so that the VMMs' cookies can only be hvctl's.
    line=$(coresched get -s $$ 2>&1) || fail "coresched get -s $$ (the driver) failed: $line"
    [[ $line =~ is\ 0x0$ ]] || fail "the driver has a core-scheduling cookie: $line"
    # So hvdrv must refuse a partition to a VMM that the driver starts by hand, before it asks hv
    # for one (docs/hvdrv.md, "SMT siblings").
    out=$(hv-testvmm --bench-map 2 2>&1) &&
        fail "hv-testvmm got a partition without a cookie: $(paste -s -d '|' <<<"$out")"
    [[ $out == *"CREATE_PARTITION failed: Operation not permitted"* ]] ||
        fail "hv-testvmm failed otherwise than for its cookie: $(paste -s -d '|' <<<"$out")"
    say "hvdrv creates no partition for a VMM started by hand"
    test=/usr/libexec/hvdrv/hvdrv-test
    [[ -x $test ]] || fail "no $test: the root image has no hvdrv-kmod-tests"
    "$test" cookies 2>&1 | while IFS= read -r line; do
        kmsg "$line"
    done
    ((PIPESTATUS[0] == 0)) ||
        fail "hvdrv-test cookies failed: $(dmesg | grep -F 'FAIL cookies' | paste -s -d '|')"
    say "hvdrv runs a partition's VPs only under its cookie"
fi

# hv's TSC rate, from hvdrv's line about hv ("..., TSC at <Hz> Hz"), in kHz. Linux only warns
# about a `tsc_early_khz` that isn't a number, and then calibrates the TSC, slowly.
hz=$(dmesg | sed -n 's/.*hvdrv: found hv: .*, TSC at \([0-9][0-9]*\) Hz$/\1/p' | tail -n 1)
tsc_khz=$((${hz:-0} / 1000))
((tsc_khz > 0)) ||
    fail "can't find hv's TSC rate in hvdrv's log: $(dmesg | grep -F 'hvdrv: found hv' | tail -n 1)"

# A child in stage B needs hv to report stage B: bit 0 of its features leaf, 4000_0002h, which
# hvdrv's line about hv gives ("..., features <hex>, ..."). The failure doesn't quote that line,
# which gives hv's TSC rate.
if [[ " ${stages[*]} " == *" b "* ]]; then
    features=$(dmesg | sed -n 's/.*hvdrv: found hv: .*, features \(0x[0-9a-f][0-9a-f]*\), .*/\1/p' |
        tail -n 1)
    [[ -n $features ]] || fail "can't find hv's features in hvdrv's line about hv"
    ((features & 1)) || fail "hv doesn't report stage B (features $features)"
    say "hv reports stage B (features $features)"
fi

# hv_stat <key>: the value that `hvctl stats` shows for the key: `partitions`, the children that hv
# holds, or `partitions_max`, the most that it can. The root image has no awk.
hv_stat() {
    local key value
    hvctl stats | while read -r key value; do
        if [[ $key == "$1" ]]; then
            echo "$value"
        fi
    done
}

# seen_at <name> <text> [<more>]: when the first line of the partition's output that has <text>,
# and <more> if given, began to reach the root's journal, in microseconds of the root's monotonic
# clock. It takes the lines whole (`rejoin`): the journal can split a child's line where OpenVMM's
# VM worker writes, as it split a kernel's command line before the child's name on a fast host.
seen_at() {
    local at line
    while read -r at line; do
        if [[ $at =~ ^[0-9]+$ && $line == *"$2"* && $line == *"${3-$2}"* ]]; then
            echo "$at"
            return 0
        fi
    done < <(journal --unit "hv-partition@$1.service" --invocation=0 | rejoin stamped)
    return 1
}

# secs <microseconds>: the time in seconds, to the millisecond.
secs() {
    printf '%d.%03d' $(($1 / 1000000)) $(($1 % 1000000 / 1000))
}

if [[ -n $at_once ]]; then
    # hv.toml's partition cap must admit the children and the root, and no more.
    max=$(hv_stat partitions_max)
    [[ $max == "${#children[@]}" ]] ||
        fail "hv has room for ${max:-no} children (partitions_max), not ${#children[@]}"
    say "hv has room for $max children"
    before=$(hv_stat partitions)
    [[ $before =~ ^[0-9]+$ ]] || fail "hvctl stats doesn't show partitions as a number"
fi

mkdir -p /run/hv-test || fail "can't create /run/hv-test"
for i in "${!children[@]}"; do
    name=${children[i]}
    manifest=/run/hv-test/$name.toml
    sed -e "s/@NAME@/$name/g" -e "s/@STAGE@/${stages[i]}/g" -e "s/@TSC_KHZ@/$tsc_khz/g" \
        "$esp/${shared:-$name}.toml" >"$manifest" || fail "can't write $manifest"
    hvctl create "$manifest" || fail "hvctl create $name failed"
done

# hvctl must start no VMM that it can't give a cookie (docs/hvctl.md, "Core scheduling"): run as a
# partition's service runs it, but with its prctl refused, it must fail with its own error, and
# print nothing else. In that unit, a stand-in that says that it started takes OpenVMM's place, so
# an hvctl that starts the VMM all the same ends without a failure, or with one more line.
if [[ -n $cookies ]]; then
    name=${children[0]} unit=hv-test-no-cookie.service vmm=/run/hv-test/vmm
    printf '#!/bin/sh\necho "a VMM started"\n' >"$vmm" || fail "can't write $vmm"
    chmod +x "$vmm" || fail "can't make $vmm executable"
    out=$(systemd-run --quiet --wait --pipe --unit="$unit" \
        '--property=SystemCallFilter=~prctl' --property=SystemCallErrorNumber=EPERM \
        "--property=BindReadOnlyPaths=$vmm:/usr/bin/openvmm" \
        /usr/bin/hvctl exec "$name" 2>&1)
    # systemd keeps a unit that failed, and so its result, until `reset-failed`: `exit-code` means
    # that the unit's process exited with a failure, not that systemd or a signal stopped it.
    result=$(systemctl show --property=Result --value "$unit")
    systemctl reset-failed "$unit" 2>/dev/null
    [[ $result == exit-code && $out != *$'\n'* &&
        $out == "hvctl: failed to give the VMM a core-scheduling cookie of its own"* ]] ||
        fail "hvctl exec $name didn't refuse to go on without a cookie (result: $result):" \
            "$(tail -n 3 <<<"$out" | paste -s -d '|')"
    say "hvctl starts no VMM that it can't give a cookie"
fi

# snapshot <when>: logs what preempts and slows the children's VPs: hv's VM exits by reason, the
# root's and the children's (`hvctl stats --exits`, counts since hv started), beside the root's
# process starts (/proc/stat's `processes`), each of which costs the root dozens of CPUID exits in
# the dynamic loader; the root's interrupts by CPU, each row of /proc/interrupts; and the CPU and
# CPU time (in clock ticks) of each thread of the children's VMMs, the VPs' among them. Each
# interrupt that comes while a child's VP runs on that CPU is an exit: hv switches to the root and
# back, which is slow under nested virtualization. The driver logs one before it starts the
# children and, if one isn't up in time, one at the deadline, whose differences cover the
# children's run alone.
snapshot() {
    local name cgroup tid stat threads
    hvctl stats --exits 2>&1 | while IFS= read -r line; do
        say "exits $1: $line"
    done
    say "exits $1: $(grep '^processes ' /proc/stat)"
    while IFS= read -r line; do
        say "interrupts $1: $line"
    done </proc/interrupts
    for name in "${children[@]}"; do
        # Every thread of the partition's service, in each of the VMM's processes: OpenVMM runs its
        # VM, and so its VPs' threads, in a worker process of its own.
        cgroup=$(systemctl show --property ControlGroup --value "hv-partition@$name.service")
        [[ -n $cgroup && -r /sys/fs/cgroup$cgroup/cgroup.threads ]] || continue
        threads=
        while read -r tid; do
            # The fields after the command, from the state on: utime and stime, then the CPU. The
            # thread's own, from its task directory: /proc/<tid>/stat has its whole process's times.
            read -r -a stat <<<"$(sed 's/.*) //' "/proc/$tid/task/$tid/stat" 2>/dev/null)" || continue
            ((${#stat[@]} > 36)) || continue
            threads+="${threads:+ }$(<"/proc/$tid/comm")@${stat[36]}:$((stat[11] + stat[12]))"
        done <"/sys/fs/cgroup$cgroup/cgroup.threads"
        say "threads $1: $name: $threads"
    done
}

# fail_child <words>: `fail`, for a child that OpenVMM stopped, that ended, or that says that it
# failed, after a line with hv's exits by reason, as in `snapshot`: hv keeps its counts when a
# partition goes, so they have the child's even then. It's one line because a failed run prints only
# the last 20 of the root's log, where the child's own last lines must stay. The failure's line comes
# in any case, so hvctl gets only 10 s to answer.
fail_child() {
    local exits
    exits=$(timeout 10 hvctl stats --exits 2>&1 | tr -s ' ' | paste -s -d '|')
    (($? != 124)) || exits="hvctl didn't answer in 10 s"
    say "exits at the failure: $exits"
    fail "$@"
}

# The relay, and the checks below, take each child's line whole, even one that reached the journal in
# pieces, with the VMM's own lines between them, as Azure Linux's VMBus line once did under load,
# and keep apart the child's lines that came whole (`rejoin`). The records are as `journal` writes
# them: the VM worker's lines in the middle of the child's ended its record with a PID change.
split=$(printf '%s\n' \
    '{"_PID":"1","MESSAGE":"Started hv-partition@split.service - hv child partition split."}' \
    '{"_PID":"40","MESSAGE":"[   19.401225] hv_vmbus: registering driver hid_hyperv"}' \
    '{"_PID":"40","MESSAGE":"hv-minimal: kernel 6.18.64.1, cpus 0-1"}' \
    '{"_PID":"40","MESSAGE":"[   19.487635] hv_vmbus: Vmb","_LINE_BREAK":"pid-change"}' \
    '{"_PID":"41","MESSAGE":"   18.902113456s  INFO vmbus_server::channels: sending offer to guest"}' \
    '{"_PID":"41","MESSAGE":[27,91,48,109,32,79,75,13]}' \
    '{"_PID":"40","MESSAGE":"us version:5.3"}' \
    '{"_PID":"40","MESSAGE":"a \"quoted\" \\ \/ \u0041"}' | rejoin)
whole=$(printf '%s\n' 'Started hv-partition@split.service - hv child partition split.' \
    '[   19.401225] hv_vmbus: registering driver hid_hyperv' \
    'hv-minimal: kernel 6.18.64.1, cpus 0-1' \
    '   18.902113456s  INFO vmbus_server::channels: sending offer to guest' $'\e[0m OK' \
    '[   19.487635] hv_vmbus: Vmbus version:5.3' 'a "quoted" \ / A')
[[ $split == "$whole" ]] || fail "the relay doesn't rejoin a split line: ${split//$'\n'/|}"
# `seen_at` times such a line by its first piece.
split=$(printf '%s\n' \
    '{"__MONOTONIC_TIMESTAMP":"100","_PID":"40","MESSAGE":"Kernel","_LINE_BREAK":"pid-change"}' \
    '{"__MONOTONIC_TIMESTAMP":"150","_PID":"41","MESSAGE":"   0.5s  INFO vmm"}' \
    '{"__MONOTONIC_TIMESTAMP":"200","_PID":"40","MESSAGE":" command line: child=split"}' |
    rejoin stamped)
whole=$(printf '%s\n' '150    0.5s  INFO vmm' '100 Kernel command line: child=split')
[[ $split == "$whole" ]] || fail "the relay doesn't time a split line by its start: ${split//$'\n'/|}"
say "the relay rejoins a line that the journal split, and times it by its start"

snapshot "before the children"
for name in "${children[@]}"; do
    hvctl start "$name" || fail "hvctl start $name failed"
    say "started $name"
done
for name in "${children[@]}"; do
    relay "$name" &
done

# Waits for every child to be up, and, if it powers off, for its VMM to exit. Each pass checks every
# child, also one that's up already, so that one that fails while the others come up shows at once.
# Passes come every 5 s. Each reads each child's state and output once, and every sixth checks the
# root for an oops: each program that a pass starts costs the root dozens of CPUID exits in the
# dynamic loader, which take milliseconds each under the KVM lane's nesting (docs/ci.md).
deadline=$((SECONDS + timeout))
pass=0
while :; do
    # The children not up yet.
    left=()
    for name in "${children[@]}"; do
        # The state first: the output read after it holds whatever the VMM wrote before it ended.
        now=$(status "$name")
        # A partition that restarts on a reset (`on_reset`) shows it in its state, and its output is
        # then the new run's.
        [[ $now != *restart* ]] ||
            fail "$name restarted ($now): $(relayed "$name" | tail -n 2 | paste -s -d '|')"
        out=$(joined "$name")
        case $now in
        failed* | stopped)
            # journald can take the VMM's last lines after systemd has seen it end.
            for _ in {1..5}; do
                [[ $out == *"$up"* || $out == *"$failed"* ]] && break
                sleep 1
                out=$(joined "$name")
            done
            ;;
        esac
        why=$(halted "$name" "$out")
        [[ -z $why ]] || fail_child "$name: OpenVMM stopped the child ($now): $why"
        if [[ -n $fatal && $out == *"$fatal"* ]]; then
            fail "$name failed: $(grep -o -e "$fatal.*" <<<"$out" | head -n 1)"
        fi
        # The child's APs wait for their SIPIs: OpenVMM holds them in stage A, and has hv hold them in
        # stage B, where hv creates every VP active (#2692). An AP that isn't held fetches from its
        # reset vector, where the child has no memory, not even with UEFI firmware, which OpenVMM
        # loads at 1 MiB, and OpenVMM logs the failed read. The child may hang then, but it may also
        # come up, since its INIT resets the AP.
        if [[ $out == *"failed to access 0xfffffff0"* ]]; then
            fail "an AP of $name ran before its SIPI: OpenVMM $(grep -o -e 'failed to access 0xfffffff0.*' <<<"$out" | head -n 1)"
        fi
        if [[ $out == *"$up"* ]]; then
            if [[ -n $powers_off ]]; then
                [[ $now == stopped ]] && continue
                [[ $now == failed* ]] &&
                    fail_child "$name: OpenVMM failed after the child was up ($now): $(last "$name")"
            else
                # A child that runs until `hvctl stop` must still run, so that the stop ends it.
                [[ $now == running* ]] && continue
                fail_child "$name ended by itself after it was up ($now): $(last "$name")"
            fi
        elif [[ $out == *"$failed"* ]]; then
            fail_child "$name failed: $(grep -o -e "$failed.*" -e 'failed unit: .*' <<<"$out" | paste -s -d '|')"
        else
            case $now in
            failed* | stopped)
                fail_child "$name: OpenVMM ended before the child was up ($now): $(last "$name")"
                ;;
            esac
        fi
        left+=("$name")
    done
    ((${#left[@]})) || break
    late=$((SECONDS >= deadline))
    # A VMM that the root's kernel oopsed under never ends by itself. Every sixth pass checks for an
    # oops, and so does the last, so that an oops still shows as such at the deadline.
    if ((pass++ % 6 == 0 || late)); then
        oops=$(oops)
        [[ -z $oops ]] || fail "the root's kernel oopsed while ${left[*]} wasn't up: $oops"
    fi
    if ((late)); then
        snapshot "after $timeout s"
        # Each child's state and its VMM's last lines.
        why=
        for name in "${left[@]}"; do
            out=$(output "$name")
            why+="${why:+; }$name ($(status "$name")): $(last "$name")"
        done
        fail "not up after $timeout s: $why"
    fi
    sleep 5
done
# The checks for an oops skip passes, so one runs once every child is up, too.
oops=$(oops)
[[ -z $oops ]] || fail "the root's kernel oopsed while the children came up: $oops"

for i in "${!children[@]}"; do
    name=${children[i]}
    # The relay writes independently of this loop: its copy of the child's line must be on the
    # root's console before the driver goes on. Without -q, grep reads all of its input, which
    # pipefail needs.
    for _ in {1..10}; do
        relayed "$name" | grep -F "$up" >/dev/null && break
        sleep 1
    done
    relayed "$name" | grep -F "$up" >/dev/null || fail "$name's line didn't reach the root's console"
    # The kernel prints its command line, in which a shared manifest names the child: each child's
    # console must name that child, and no other.
    if [[ -n $shared ]]; then
        names=$(relayed "$name" | grep -o 'hv_test\.child=[^ ]*' | sort -u | paste -s -d ' ')
        [[ $names == "hv_test.child=$name" ]] ||
            fail "$name's console names ${names:-no child} (hv_test.child=)"
    fi
    # OpenVMM logs the stage that it created the partition in, as virt_hv's "the partition runs in
    # <stage>", with why it's stage A where it is: a stage B child mustn't have kept stage A, and a
    # stage A child must have it because its manifest asks for it, not since stage B wasn't there.
    case ${stages[i]} in
    a) wanted="stage A, the VMM's APICs, which the backend keeps" ;;
    *) wanted="stage B" ;;
    esac
    stage=$(joined "$name" | grep -o 'the partition runs in stage .*' | head -n 1)
    [[ -n $stage ]] || stage="OpenVMM didn't log the partition's stage"
    [[ $stage == "the partition runs in $wanted"* ]] ||
        fail "$name doesn't run in stage ${stages[i]^} as it should: $stage"
    say "$name runs in stage ${stages[i]^}"
    # The child sleeps between two lines that its init prints right before and right after the sleep
    # (docs/linux-images.md, `hv_minimal.hold`), and only its clockevent wakes it. The lines' times
    # are the root's, which don't depend on the child's own clock: one that runs fast shortens the
    # sleep, and a late timer stretches it. Each line reaches the journal after a delay of its own,
    # though, so a sleep may look up to a second too short, and up to 5 s too long. That of a child in
    # `timers` has no upper limit here: on the KVM lane's slowest runners, a periodic tick can cost more
    # than its period, and leave init no time to say that it woke, and a sleep of 5 s looked up to 36.9 s
    # long in 200 boots on the two slowest models (#3013). What bounds it is the child's init, which
    # judges the sleep by the child's own clock and its ticks, and must have said so (below), and the
    # deadline above: a child that never wakes never says that it's up.
    if [[ -n $hold ]]; then
        from=$(seen_at "$name" "hv-minimal: hold: sleeping ") ||
            fail "can't tell when $name began to sleep: $(last "$name")"
        to=$(seen_at "$name" "hv-minimal: hold: slept") ||
            fail "can't tell when $name woke: $(last "$name")"
        ((to - from >= (hold - 1) * 1000000)) ||
            fail "$name slept $hold s in only $(secs $((to - from))) s of the root's time"
        [[ -n ${timers[i]-} ]] || ((to - from <= (hold + 5) * 1000000)) ||
            fail "$name slept $hold s in as long as $(secs $((to - from))) s of the root's time"
        say "$name slept $hold s in $(secs $((to - from))) s of the root's time"
    fi
    # The child's init fails if a CPU doesn't tick on its APIC's timer in the mode that the child's
    # manifest names, but only a manifest that names one has it check that (docs/linux-images.md).
    if [[ -n ${timers[i]-} ]]; then
        out=$(joined "$name" | tr -d '\r')
        ticks=$(grep -o 'timer interrupts in .*' <<<"$out" | head -n 1)
        cpus=$(grep -o "clockevent[0-9]* lapic ${timers[i]}" <<<"$out" | sort -u | wc -l)
        back=$(grep -c 'hotplug: cpu[0-9]* is back online' <<<"$out")
        ((cpus > 0)) && [[ -n $ticks ]] ||
            fail "$name's init didn't check that it ticks in ${timers[i]} mode"
        [[ -z $hold || $out == *"hv-minimal: stageb: the sleep of $hold s took "* ]] ||
            fail "$name's init didn't judge its sleep"
        say "$name ticks in ${timers[i]} mode (CPUs: $cpus, back online: $back): $ticks"
    fi
    # On AMD's processors that TSA affects, the child's Linux clears what TSA reads, on its way to a
    # program, if and only if the root's does: OpenVMM passes on what the root knows
    # (docs/architecture/svm-backend.md, "Leaf 8000_0021h in a child"). Linux logs nothing of TSA where
    # it isn't affected. There, a child may clear all the same: CPUID may not tell it that it needn't.
    if [[ -n $tsa ]]; then
        clears="Mitigation: Clear CPU buffers"
        ours=$(cat /sys/devices/system/cpu/vulnerabilities/tsa 2>/dev/null)
        its=$(joined "$name" | tr -d '\r' | sed -n 's/.*Transient Scheduler Attacks: //p' | head -n 1)
        line="on TSA, the root says '$ours', and $name logs '$its'"
        case $ours in
        "$clears"*) [[ $its == "$clears"* ]] || fail "$line" ;;
        "Not affected") ;;
        *) [[ $its != "$clears"* ]] || fail "$line" ;;
        esac
        say "$line"
    fi
    # Linux names x2APIC mode where the firmware or the kernel turns it on.
    if [[ -n $xapic ]]; then
        line=$(joined "$name" | tr -d '\r' | grep -i x2apic | head -n 1)
        [[ -z $line ]] || fail "$name's APICs aren't in xAPIC mode: $line"
        say "$name kept its APICs in xAPIC mode"
    fi
    say "$name is up${powers_off:+, and powered off}"
done

# Each VMM's threads, in all its processes, its VP threads among them, must share one
# core-scheduling cookie, which hvctl created for it: no other child's thread has it. coresched
# reads a thread's cookie as a hash, "cookie of pid <tid> is 0x<hash>", or 0x0 for none. The
# threads are those of the service's cgroup and of any cgroup below it.
if [[ -n $cookies ]]; then
    shopt -s globstar nullglob
    seen=()
    for name in "${children[@]}"; do
        cgroup=$(systemctl show --property ControlGroup --value "hv-partition@$name.service")
        [[ -n $cgroup ]] || fail "can't find $name's VMM's cgroup"
        lists=("/sys/fs/cgroup$cgroup"/**/cgroup.threads)
        ((${#lists[@]})) || fail "can't find $name's VMM's threads (cgroup: $cgroup)"
        cookie= threads=0
        while read -r tid; do
            line=$(coresched get -s "$tid" 2>&1) || {
                # A thread that ended since the list was read has no cookie to read.
                [[ -d /proc/$tid ]] || continue
                fail "coresched get -s $tid ($name) failed: $line"
            }
            [[ $line =~ is\ (0x[0-9a-f]+)$ ]] || fail "coresched's answer for $name's $tid: $line"
            [[ ${BASH_REMATCH[1]} != 0x0 ]] ||
                fail "$name's thread $tid ($(<"/proc/$tid/comm")) has no cookie"
            [[ -z $cookie || ${BASH_REMATCH[1]} == "$cookie" ]] ||
                fail "$name's threads have two cookies, $cookie and ${BASH_REMATCH[1]}"
            cookie=${BASH_REMATCH[1]} threads=$((threads + 1))
        done < <(cat "${lists[@]}")
        [[ -n $cookie ]] || fail "$name's VMM has no threads"
        for other in "${seen[@]}"; do
            [[ $other != "$cookie" ]] || fail "$name's cookie, $cookie, is another child's too"
        done
        seen+=("$cookie")
        say "$name's threads share a cookie of their own ($threads threads)"
    done
    shopt -u globstar nullglob
fi

# Children that power off `at_once` must all have run at once: every one's kernel must have started
# before any one was up, which is the last that it prints before it powers off. The times are when
# the lines reached the root's journal, on the root's monotonic clock, which all the children's
# lines share, so the check doesn't depend on catching the overlap while it lasts.
if [[ -n $at_once ]]; then
    started=0 ended=
    for name in "${children[@]}"; do
        t=$(seen_at "$name" "Kernel command line:" "hv_test.child=$name") ||
            fail "can't tell when $name's kernel started: $(last "$name")"
        if ((t > started)); then
            started=$t latest=$name
        fi
        t=$(seen_at "$name" "$up") || fail "can't tell when $name was up: $(last "$name")"
        if [[ -z $ended ]] || ((t < ended)); then
            ended=$t earliest=$name
        fi
    done
    ((started < ended)) ||
        fail "$latest's kernel started (at $(secs "$started") s) after $earliest was up and" \
            "powering off (at $(secs "$ended") s), so they didn't all run at once"
    say "${#children[@]} children run at once (from $(secs "$started") s to $(secs "$ended") s)"
fi

# Children that run until `hvctl stop` must all run now, at once, right before it stops them, and
# OpenVMM mustn't have stopped any of them.
if [[ -z $powers_off ]]; then
    for name in "${children[@]}"; do
        now=$(status "$name")
        [[ $now == running* ]] || fail_child "$name ended by itself after it was up ($now)"
        why=$(halted "$name")
        [[ -z $why ]] || fail_child "$name: OpenVMM stopped the child ($now): $why"
    done
    ((${#children[@]} == 1)) || say "${#children[@]} children run at once"
    for name in "${children[@]}"; do
        # Each one must still run right before its own stop, which is otherwise a no-op that
        # leaves it stopped too. OpenVMM mustn't have stopped it while the ones before it stopped,
        # which leaves its VMM, and so its service, running.
        now=$(status "$name")
        [[ $now == running* ]] || fail_child "$name ended by itself before hvctl stop ($now)"
        [[ $now != *restart* ]] || fail "$name restarted before hvctl stop ($now)"
        [[ -z $fatal || $(joined "$name") != *"$fatal"* ]] ||
            fail "$name failed before hvctl stop: its output has $fatal"
        why=$(halted "$name")
        [[ -z $why ]] || fail_child "$name: OpenVMM stopped the child before hvctl stop ($now): $why"
        hvctl stop "$name" || fail "hvctl stop $name failed"
        now=$(status "$name")
        [[ $now == stopped ]] || fail "hvctl stop left $name $now"
        say "stopped $name"
    done
fi
for name in "${children[@]}"; do
    hvctl destroy "$name" || fail "hvctl destroy $name failed"
done
if [[ -n $at_once ]]; then
    # hvdrv tears a partition down when its VMM's /dev/hv file closes, which may come just after
    # systemd sees the VMM end.
    for _ in {1..600}; do
        [[ $(hv_stat partitions) == "$before" ]] && break
        sleep 0.1
    done
    after=$(hv_stat partitions)
    [[ $after == "$before" ]] ||
        fail "hv holds $after children a minute after the children went, not $before as before"
    say "hv holds as many children as before ($before)"
fi
say passed
finish r
