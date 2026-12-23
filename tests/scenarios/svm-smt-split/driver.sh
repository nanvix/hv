#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The svm-smt-split scenario's driver (tests/scenarios/svm-smt-split.toml; docs/hvdrv.md, "SMT
# siblings"). The root's command line starts it from hv's ESP, which it mounts at /run/hv-esp, as a
# unit of its own. Once the root has booted and hvdrv has found hv, it checks that Linux pairs only
# one of the root's two cores' threads, and runs hvdrv-test's case for that against hv, with the
# installed hvdrv. It ends the run through isa-debug-exit: 0x72 ("r") once the test passed, and 0x66
# ("f") after a line that says what failed.
#
# Usage: driver.sh
set -uo pipefail

scenario='svm-smt-split'
# The scenario's files on hv's ESP.
esp=/run/hv-esp/hv-test
# hvdrv-test, from the root image's hvdrv-kmod-tests.
test=/usr/libexec/hvdrv/hvdrv-test
# shellcheck source=../lib/hv-test.sh
source "$esp/lib/hv-test.sh"

root_booted
[[ -x $test ]] || fail "no $test: the root image has no hvdrv-kmod-tests"
need_hv
# Each core's two threads, as Linux pairs them. The checks of the kernel's log don't pipe dmesg into
# grep -q, which stops at its first match: pipefail would report the write that dmesg then fails.
pairs=$(sort -u /sys/devices/system/cpu/cpu*/topology/thread_siblings_list | paste -s -d ' ')
grep -q 'smt-sibling CPU #[0-9]* is not on the same node' <(dmesg) ||
    fail "Linux keeps no core's threads apart for their NUMA nodes (sibling lists: $pairs)"
[[ $(</sys/devices/system/cpu/smt/active) == 1 ]] ||
    fail "Linux pairs no core's threads (sibling lists: $pairs)"
say "Linux pairs one core's threads, and not the other's (sibling lists: $pairs)"
grep -q 'hvdrv: CPUs [0-9]* and [0-9]* are threads of one core that the kernel' <(dmesg) ||
    fail "hvdrv didn't log the core: $(dmesg | grep -F 'hvdrv: ' | tail -n 2 | paste -s -d '|')"

"$test" unpaired 2>&1 | while IFS= read -r line; do
    kmsg "$line"
done
((PIPESTATUS[0] == 0)) ||
    fail "hvdrv-test unpaired failed: $(dmesg | grep -F 'FAIL cookies' | tail -n 1)"
say "hvdrv creates no partition, and runs no VP, while Linux doesn't pair a core's threads"
say passed
finish r
