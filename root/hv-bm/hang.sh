#!/bin/sh
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The bare-metal stick's test `hang` (docs/bare-metal.md, "Tests"), which rehearses the platform
# watchdog's evidence: it stops the OS dead, as a hang would, so that only the watchdog ends the
# boot. It crashes the kernel with panics left waiting, rather than rebooting, so systemd no longer
# feeds the watchdog, whose second timeout resets the machine; the next boot's runner then records
# the step `hung`. It never returns, so a plan names it only where a hang is the point.
set -u

fail() {
    echo "$*"
    exit 1
}

# A panic that reboots would end the boot without the watchdog.
echo 0 >/proc/sys/kernel/panic || fail "the kernel's panics can't be left waiting"
echo 1 >/proc/sys/kernel/sysrq || fail "sysrq can't be enabled"
echo "hang: crashing the kernel; only the platform's watchdog ends this boot"
sync
echo c >/proc/sysrq-trigger
fail "the kernel didn't crash"
