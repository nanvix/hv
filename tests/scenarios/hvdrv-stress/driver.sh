#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The hvdrv-stress scenario's driver (tests/scenarios/hvdrv-stress.toml; docs/hvdrv.md, "Testing").
# The root's command line starts it from hv's ESP, which it mounts at /run/hv-esp, as a unit of its
# own. Once the root has booted and hvdrv has found hv, it runs hvdrv-test's run-loop stress test
# against hv, with the installed hvdrv, for `seconds`, and relays the test's lines to the root's
# console. It ends the run through isa-debug-exit: 0x30 once the test passed and the kernel logged
# no problem while it ran, and 0x31 after a line that says what failed.
#
# Usage: driver.sh hvdrv-stress [seconds]
set -uo pipefail

# Quoted for shellcheck, which takes hvdrv-stress for a subtraction: hv-test.sh has a variable hvdrv.
scenario='hvdrv-stress'
# `fail` ends the run with 0x31.
fail_code=1
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# hvdrv-test, from the root image's hvdrv-kmod-tests.
test=/usr/libexec/hvdrv/hvdrv-test
seconds=${2:-30}
# shellcheck source=../lib/hv-test.sh
source "$esp/lib/hv-test.sh"

[[ $seconds =~ ^[0-9]+$ ]] || fail "the test's length isn't a number of seconds: $seconds"
root_booted
[[ -x $test ]] || fail "no $test: the root image has no hvdrv-kmod-tests"
need_hv
# The test runs a VP on each online CPU, and hotplug takes all but the first offline in turn:
# with fewer of the root's CPUs online, it would test fewer.
online=$(</sys/devices/system/cpu/online)
present=$(</sys/devices/system/cpu/present)
[[ $online == "$present" ]] || fail "only CPUs $online of $present are online"

# Only what the kernel logs from here on counts: the root's boot may log warnings of its own.
dmesg --clear
say "the stress test runs for $seconds s"
"$test" stress "$seconds" 2>&1 | while IFS= read -r line; do
    kmsg "$line"
done
status=${PIPESTATUS[0]}
if ((status != 0)); then
    fail "the stress test failed with status $status: $(dmesg | grep -F 'stress: FAIL' | tail -n 1)"
fi
# The kernel's own forms of a problem: a WARN, a BUG (a soft lockup's among them), an oops, or a
# stack dump, such as an RCU stall's. Its benign warnings, such as the clocksource's or the hrtimer's
# under nested virtualization, don't count.
problem=$(dmesg | grep -E -m 1 'WARNING: CPU:|BUG:|Oops:|Call Trace:')
[[ -z $problem ]] || fail "the kernel logged a problem: $problem"
error=$(dmesg --level=emerg,alert,crit,err | grep -F -m 1 'hvdrv: ')
[[ -z $error ]] || fail "hvdrv logged an error: $error"
say passed
finish 0
