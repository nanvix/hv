#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Helpers for the test drivers that the root runs from hv's ESP (tests/scenarios/README.md), such
# as the child scenarios' child-linux/driver.sh. A scenario puts this file on the ESP as
# hv-test/lib/hv-test.sh, and its driver sets `scenario` and sources it from there. The helpers
# keep to what the root image has, which has no awk.
#
# `fail` ends the run with `fail_code`, "f" (0x66) unless the driver sets another.

fail_code=${fail_code:-f}

# kmsg <line>: writes the line to the kernel log, cut to what one /dev/kmsg record takes (1024 bytes
# with its newline): the kernel refuses a longer write whole, which would lose the line.
kmsg() {
    local line=$1
    printf '%s\n' "${line:0:1000}" >/dev/kmsg
}

# say <words>: logs a line of the scenario's, which the driver names in `scenario`.
say() {
    # shellcheck disable=SC2154 # The driver sets scenario.
    kmsg "hv-test: $scenario: $*"
}

# finish <character>: ends the run through isa-debug-exit at I/O port 0xf4 with the character's
# code, such as "r" (0x72).
finish() {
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

# relay <name>: relays the partition's console, as `hvctl console` follows it, to the root's
# console, a line at a time, after the partition's name, without the carriage returns that end the
# child's serial lines. A driver runs it in the background.
relay() {
    hvctl console "$1" | while IFS= read -r line; do
        kmsg "$1: ${line%$'\r'}"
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
