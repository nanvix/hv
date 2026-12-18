#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Helpers for the test drivers that the root runs from hv's ESP (tests/scenarios/README.md), such
# as the child scenarios' child-linux/driver.sh. A scenario puts this file on the ESP as
# hv-test/lib/hv-test.sh, and its driver sets `scenario` and sources it from there. The helpers
# keep to what the root image has, which has no awk.
#
# `fail` ends the run with `fail_code`, "f" (0x66) unless the driver sets another.
#
# The bare-metal stick's runner also starts some drivers, as its tests (docs/bare-metal.md, "Tests";
# root/hv-bm/child-test.sh), with HV_BM_STAGE set, which no scenario sets. Then the helpers work for
# the runner: `say` also prints the line, as the test's output, `finish` ends the test with its exit
# status, and the driver neither finds a partition installed nor leaves one (`clean`). Only tests
# make partitions on the stick, whose root disk keeps their manifests, so a test that failed, ran
# out of time, or was reset would otherwise leave its partitions to the next.

fail_code=${fail_code:-f}
stick=${HV_BM_STAGE:+1}

# kmsg <line>: writes the line to the kernel log, cut to what one /dev/kmsg record takes (1024 bytes
# with its newline): the kernel refuses a longer write whole, which would lose the line.
kmsg() {
    local line=$1
    printf '%s\n' "${line:0:1000}" >/dev/kmsg
}

# say <words>: logs a line of the scenario's, which the driver names in `scenario`. On the stick, it
# also prints the line on the test's output, even from a command substitution, so that a failure's
# line is the test's last, which the runner takes for its reason.
say() {
    # shellcheck disable=SC2154 # The driver sets scenario.
    kmsg "hv-test: $scenario: $*"
    if [[ -n $stick ]]; then
        echo "hv-test: $scenario: $*" >&"$stick_out"
    fi
}

# finish <character>: ends the run through isa-debug-exit at I/O port 0xf4 with the character's
# code, such as "r" (0x72). On the stick, it ends the test instead, with status 1 for `fail_code`,
# and 0 for any other.
finish() {
    if [[ -n $stick ]]; then
        # A subshell's exit would end only the subshell: the driver's USR1 and USR2 traps end it.
        if [[ $1 == "$fail_code" ]]; then
            ((BASH_SUBSHELL == 0)) || kill -USR1 $$
            exit 1
        fi
        ((BASH_SUBSHELL == 0)) || kill -USR2 $$
        exit 0
    fi
    # QEMU exits as soon as it gets the value: let the console catch up first.
    sleep 2
    printf %s "$1" | dd of=/dev/port bs=1 seek=$((0xf4)) count=1 status=none
    sleep 60
    exit 1
}

# fail <words>: logs why the scenario failed, and ends the run with `fail_code`.
fail() {
    say "FAIL: $*"
    finish "$fail_code"
}

# root_booted: waits for the root's boot to end, and logs how it ended.
root_booted() {
    local state
    state=$(systemctl is-system-running --wait)
    say "the root booted ($state)"
}

# need_hv: waits up to 60 s for /dev/hv, which hvdrv creates once it has found hv, whose calls it
# needs, and fails without it, saying whether hvdrv is loaded and what it logged.
need_hv() {
    local hvdrv
    for _ in {1..60}; do
        [[ -c /dev/hv ]] && break
        sleep 1
    done
    if [[ ! -c /dev/hv ]]; then
        hvdrv=$(dmesg | grep -i hvdrv | tail -n 2 | tr '\n' ' ')
        if grep -q '^hvdrv ' /proc/modules; then
            fail "no /dev/hv after 60 s, though hvdrv is loaded: ${hvdrv:-it logged nothing}"
        fi
        fail "no /dev/hv after 60 s: hvdrv isn't loaded (${hvdrv:-it logged nothing})"
    fi
    say "/dev/hv is there"
}

# status <name>: the partition's state as `hvctl list` shows it, such as "running (pid 42)" or
# "failed (status 3)".
status() {
    local partition state
    hvctl list | while read -r partition _ state; do
        if [[ $partition == "$1" ]]; then
            echo "$state"
        fi
    done
}

# output <name>: what the partition's service logged in its latest run, the VMM's output and so
# its child's console among it, without carriage returns. The journal keeps it once systemd has
# unloaded the stopped service, as for `hvctl console`.
output() {
    journalctl --no-pager --quiet --output cat --unit "hv-partition@$1.service" --invocation=0 |
        tr -d '\r'
}

# last <name>: the VMM's last three lines in the partition's output, without systemd's about its
# service, on one line.
last() {
    output "$1" | grep -v -F "hv-partition@$1.service" | tail -n 3 | paste -s -d '|'
}

# rejoin <name>: the records of an OpenVMM partition's output, from the standard input, with each of
# its child's console lines whole, without the carriage return that ends each of them. OpenVMM writes
# its own lines to the same stream, and a child's line can reach the journal in pieces, with the
# VMM's lines between them. A record that ends with a carriage return ends a child's line; the VMM's
# own records, which start with OpenVMM's elapsed time and level, and systemd's about the partition's
# service, which name it, go out at once; any other record is a piece of a child's line, which waits
# for the rest of it. A piece goes out as it is once nothing comes for 2 s, as after a prompt, at the
# end of the input, or once it's as long as a kernel-log line can be (`kmsg`).
rejoin() {
    local vmm='^ *[0-9]+\.[0-9]+s +(TRACE|DEBUG|INFO|WARN|ERROR) '
    local more='' record='' piece='' status
    while :; do
        IFS= read -r -t 2 more
        status=$?
        # A read that times out keeps what it got of a record, whose rest comes next.
        record+=$more
        if ((status > 128)); then
            if [[ -z $record && -n $piece ]]; then
                printf '%s\n' "$piece"
                piece=
            fi
            continue
        fi
        if ((status == 0)) || [[ -n $record ]]; then
            if [[ $record == *$'\r' ]]; then
                printf '%s\n' "$piece${record%$'\r'}"
                piece=
            elif [[ $record =~ $vmm || $record == *"hv-partition@$1.service"* ]]; then
                printf '%s\n' "$record"
            else
                piece+=$record
                if ((${#piece} >= 1000)); then
                    printf '%s\n' "$piece"
                    piece=
                fi
            fi
            record=
        fi
        if ((status != 0)); then
            [[ -z $piece ]] || printf '%s\n' "$piece"
            return 0
        fi
    done
}

# joined <name>: an OpenVMM partition's output, as `output` has it, with its child's console lines
# whole (`rejoin`).
joined() {
    journalctl --no-pager --quiet --output cat --unit "hv-partition@$1.service" --invocation=0 |
        rejoin "$1" | tr -d '\r'
}

# relay <name>: relays an OpenVMM partition's console, as `hvctl console` follows it, to the root's
# console, a line at a time, after the partition's name, with its child's lines whole (`rejoin`). A
# driver runs it in the background.
relay() {
    hvctl console "$1" | rejoin "$1" | while IFS= read -r line; do
        kmsg "$1: $line"
    done
}

# relayed <name>: what the relay wrote to the root's kernel log after the partition's name.
relayed() {
    dmesg | grep -F "] $1: "
}

# oops: the root's first kernel oops, if any, and where it happened, on one line. A child's oops
# doesn't count: the relay writes the child's lines after the partition's name.
oops() {
    dmesg | sed -n -E '/^\[[ 0-9.]+\] Oops: /,/^\[[ 0-9.]+\] RIP: /p' |
        grep -E '^\[[ 0-9.]+\] (Oops|RIP): ' | head -n 2 | paste -s -d '|'
}

# halted <name> [<output>]: OpenVMM's lines that say that it stopped the partition's child, if any,
# on one line, from <output> if the caller has read the partition's output already. OpenVMM halts
# the VM on its own fatal errors, and keeps a VM that halted for any reason but power-off, reset,
# triple fault, or its watchdog, up in its REPL: only its log says so. Given <output>, it starts no
# program, so a driver's wait loop can call it on every pass.
halted() {
    local line lines=()
    while IFS= read -r line; do
        if [[ $line =~ fatal\ error\ err=|guest\ halted\ reason= && $line != *reason=PowerOff* ]]; then
            lines+=("$line")
            ((${#lines[@]} < 2)) || break
        fi
    done <<<"${2-$(output "$1")}"
    local IFS='|'
    echo "${lines[*]}"
}

# again: on the stick, ends the test with status 75, which asks the runner to reboot as things stand
# and run the test again, with HV_BM_AGAIN (docs/bare-metal.md, "Tests"). It skips the exit's
# `clean`, so that what the test started still runs when the machine resets, and says when it exits,
# for the time to the reset. Only the driver's own shell may call it: a subshell's exit, and its EXIT
# trap, aren't the test's, so there it fails the test instead.
again() {
    [[ -n $stick ]] || fail "only the stick's runner runs a test again"
    ((BASH_SUBSHELL == 0)) || fail "again ran in a subshell, not in the driver's own shell"
    trap - EXIT
    say "asking the runner to run this test again after a reboot, at $(date -u +%H:%M:%S.%N)"
    exit 75
}

# clean [<dir>]: destroys every partition that `hvctl list` shows, without a word, after saving the
# latest output of each in <dir>, if given, as <name>.log. The stick's drivers clean when they start
# and when they exit, into the test's directory then (`HV_TEST_OUT`, from root/hv-bm/child-test.sh).
clean() {
    local partition
    while read -r partition _; do
        if [[ -n ${1-} ]] && mkdir -p "$1" 2>/dev/null; then
            output "$partition" >"$1/$partition.log" 2>&1
        fi
        hvctl destroy "$partition" >/dev/null 2>&1
    done < <(hvctl list 2>/dev/null | tail -n +2)
}

# childless: whether hv holds no child within a minute, since hvdrv tears each partition down when
# its VMM's /dev/hv file closes, which may come just after the VMM's service stops; true without
# /dev/hv, which `need_hv` reports.
childless() {
    [[ -c /dev/hv ]] || return 0
    for _ in {1..600}; do
        hvctl stats 2>/dev/null | grep -q -E '^partitions[[:space:]]+0$' && return 0
        sleep 0.1
    done
    return 1
}

if [[ -n $stick ]]; then
    # The test's output, for `say`.
    exec {stick_out}>&1
    trap 'clean "${HV_TEST_OUT-}"' EXIT
    # The runner stops a test that runs out of time with SIGTERM, which then exits through `clean`.
    trap 'exit 143' TERM
    trap 'exit 1' USR1
    trap 'exit 0' USR2
    clean
    # A partition that its destroy left installed would fail a later test's `hvctl create`.
    [[ -z $(hvctl list 2>/dev/null | tail -n +2) ]] ||
        fail "a stale partition stays installed after its destroy:" \
            "$(hvctl list 2>/dev/null | tail -n +2 | tr -s ' ' | paste -s -d '|')"
    # A child left once its partition went is an earlier test's leak, which would skew the counts.
    childless || fail "hv still holds a child a minute after every partition went"
fi
