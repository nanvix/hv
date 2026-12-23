#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Tests hvdrv on the root disk without hv (docs/hvdrv.md, "Testing"): the
# installed hvdrv finds no hv and creates no /dev/hv; then hvdrv's test build,
# with its fake hv, takes its place for the user-space test, and the installed
# one comes back. Runs as root, with tests/build.sh's outputs in the directory
# given (default: this script's).
set -euo pipefail
dir=${1:-$(dirname "$(readlink -f "$0")")}
# The 2 MiB huge pages that the large-page case maps.
huge=/sys/kernel/mm/hugepages/hugepages-2048kB/nr_hugepages
hugepages=$(cat "$huge")

# Puts the installed hvdrv and the huge pages back, keeping the test's status.
restore() {
    local status=$?
    rmmod hvdrv 2>/dev/null || true
    modprobe hvdrv || status=1
    echo "$hugepages" >"$huge" || status=1
    # The stress test takes CPUs offline and back.
    for cpu in /sys/devices/system/cpu/cpu[1-9]*/online; do
        echo 1 >"$cpu" 2>/dev/null || true
    done
    exit "$status"
}
trap restore EXIT

rmmod hvdrv 2>/dev/null || true
dmesg --clear
modprobe hvdrv
if [[ -e /dev/hv ]]; then
    echo "hvdrv test: /dev/hv exists: hv is running"
    exit 1
fi
dmesg | grep -F "hvdrv: hv isn't running, so there's no /dev/hv"
rmmod hvdrv

insmod "$dir/hvdrv.ko"
node=$(stat -c '%F, mode %a, %U:%G' /dev/hv)
echo "/dev/hv: $node"
if [[ $node != 'character special file, mode 600, root:root' ]]; then
    echo "hvdrv test: /dev/hv isn't a root-only character device"
    exit 1
fi
# The large-page case maps 8 MiB of huge pages.
echo 4 >"$huge"
if (($(cat "$huge") < 4)); then
    echo "hvdrv test: can't reserve 4 huge pages of 2 MiB"
    exit 1
fi
"$dir/hvdrv-test"
# The partitions' core-scheduling cookies, on a root with SMT siblings online.
if [[ $(</sys/devices/system/cpu/smt/active) == 1 ]]; then
    "$dir/hvdrv-test" cookies --fake
fi
# The run loop under signals, migrations, timer interrupts, and CPU hotplug.
"$dir/hvdrv-test" stress --fake "${HVDRV_STRESS_SECONDS:-10}"
# Root without CAP_SYS_ADMIN can't open it.
setpriv --inh-caps=-sys_admin --bounding-set=-sys_admin -- "$dir/hvdrv-test" no-open
# An open file keeps the module loaded.
exec 3<>/dev/hv
if rmmod hvdrv 2>/dev/null; then
    echo "hvdrv test: hvdrv unloaded while /dev/hv was open"
    exit 1
fi
exec 3>&-
rmmod hvdrv

log=$(dmesg)
echo "$log"
if grep -Eq 'BUG|Oops|WARNING|Call Trace' <<<"$log"; then
    echo "hvdrv test: the kernel logged a problem"
    exit 1
fi
if dmesg --level=emerg,alert,crit,err | grep -q 'hvdrv: '; then
    echo "hvdrv test: hvdrv logged an error"
    exit 1
fi
echo "hvdrv test: PASS"
