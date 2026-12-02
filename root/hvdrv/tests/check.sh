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
hugepages=$(cat /proc/sys/vm/nr_hugepages)

restore() {
    rmmod hvdrv 2>/dev/null || true
    modprobe hvdrv
    echo "$hugepages" >/proc/sys/vm/nr_hugepages
    # The stress test takes CPUs offline and back.
    for cpu in /sys/devices/system/cpu/cpu[1-9]*/online; do
        echo 1 >"$cpu" 2>/dev/null || true
    done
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
echo 4 >/proc/sys/vm/nr_hugepages
"$dir/hvdrv-test"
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
