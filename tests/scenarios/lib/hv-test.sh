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

# journal <journalctl options>: the journal's records that the options select, for `rejoin`: in
# JSON, one a line, with each one's text, its process, and why the journal ended it, if not at a
# newline, beside the times that journalctl's JSON always has, such as `__MONOTONIC_TIMESTAMP`.
journal() {
    journalctl --no-pager --quiet --output json --output-fields MESSAGE,_PID,_LINE_BREAK --all "$@"
}

# rejoin [stamped]: an OpenVMM partition's output, from its journal's records on the standard input
# (`journal`), a line at a time, with each of its child's console lines whole, and without carriage
# returns. OpenVMM writes its child's serial output and its own log lines to its service's output
# from more than one process. journald ends a record at each newline, and, in the middle of a line,
# only where it must: when another process writes to the output, as OpenVMM's VM worker does, or
# once the line is longer than it takes. It marks such a record with why, `_LINE_BREAK=pid-change`
# or `line-max`, so a record with either is a piece of a line, which waits for the next record of
# the same process, and any other ends a line, which goes out at once, after what its process left
# of it. A piece goes out as it is once nothing comes for 2 s, at the end of the input, or once it's
# as long as a kernel-log line can be (`kmsg`). journald keeps a record with a control character as
# its bytes, which `journal` writes as an array of numbers. With `stamped`, each line starts with
# when it began to reach the journal, its first record's monotonic time in microseconds, and a
# space.
rejoin() {
    local stamped=${1-}
    local message='[{,] *"MESSAGE" *: *("(([^"\\]|\\.)*)"|\[([0-9, ]*)\])'
    local process='[{,] *"_PID" *: *"([0-9]+)"' cut='[{,] *"_LINE_BREAK" *: *"(pid-change|line-max)"'
    local stamp='[{,] *"__MONOTONIC_TIMESTAMP" *: *"([0-9]+)"'
    local more='' record='' status text key byte bytes at
    local -A pieces=() firsts=()
    while :; do
        IFS= read -r -t 2 more
        status=$?
        # A read that times out keeps what it got of a record, whose rest comes next.
        record+=$more
        if ((status > 128)); then
            if [[ -z $record ]]; then
                for key in "${!pieces[@]}"; do
                    printf '%s\n' "${stamped:+${firsts[$key]} }${pieces[$key]}"
                done
                pieces=() firsts=()
            fi
            continue
        fi
        if [[ $record =~ $message ]]; then
            if [[ ${BASH_REMATCH[1]} == '"'* ]]; then
                # JSON's escapes, as `printf %b` takes them, but for \" and \/.
                text=${BASH_REMATCH[2]//'\"'/'\x22'}
                printf -v text %b "${text//'\/'/'/'}"
            else
                bytes=
                for byte in ${BASH_REMATCH[4]//,/ }; do
                    printf -v byte '\\%03o' "$byte"
                    bytes+=$byte
                done
                # shellcheck disable=SC2059 # The format is the bytes, as octal escapes.
                printf -v text "$bytes"
            fi
            key=pid
            [[ $record =~ $process ]] && key+=${BASH_REMATCH[1]}
            # A line's time is its first piece's.
            at=${firsts[$key]-}
            [[ -n $at || ! $record =~ $stamp ]] || at=${BASH_REMATCH[1]}
            text=${pieces[$key]-}${text//$'\r'/}
            unset "pieces[$key]" "firsts[$key]"
            if [[ $record =~ $cut ]] && ((${#text} < 1000)); then
                pieces[$key]=$text firsts[$key]=$at
            else
                printf '%s\n' "${stamped:+$at }$text"
            fi
        fi
        record=
        if ((status != 0)); then
            for key in "${!pieces[@]}"; do
                printf '%s\n' "${stamped:+${firsts[$key]} }${pieces[$key]}"
            done
            return 0
        fi
    done
}

# joined <name>: an OpenVMM partition's output in its latest run, as `output` has it, but with its
# child's console lines whole (`rejoin`).
joined() {
    journal --unit "hv-partition@$1.service" --invocation=0 | rejoin
}

# relay <name>: relays an OpenVMM partition's console, as `hvctl console` follows it, to the root's
# console, a line at a time, after the partition's name, with its child's lines whole (`rejoin`). A
# driver runs it in the background. As `hvctl console` does, it follows the partition's runs since
# hvctl last started it, from the time that hvctl notes then (`start_note` in root/hvctl/src/main.rs),
# or else since the boot.
relay() {
    local since=(--boot) note=/run/hv/partitions/$1.start
    [[ ! -s $note ]] || since=(--since "@$(<"$note")")
    journal --unit "hv-partition@$1.service" "${since[@]}" --follow --lines all | rejoin |
        while IFS= read -r line; do
            kmsg "$1: $line"
        done
}
# relayed <name>: what the relay wrote to the root's kernel log after the partition's name.
relayed() {
    dmesg | grep -F "] $1: "
}

# type_at <name> <command>: types the command at the console of the partition's OpenVMM, which reads
# its commands from its standard input, a pipe from hvctl that root can write to (docs/hvctl.md).
type_at() {
    local pid
    pid=$(systemctl show --property MainPID --value "hv-partition@$1.service")
    printf '%s\n' "$2" >"/proc/$pid/fd/0"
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
