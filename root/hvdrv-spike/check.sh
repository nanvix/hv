#!/usr/bin/env bash
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# Loads hv-spike on the root and runs its user-space test (docs/r4l-notes.md): once
# with shmem THP off, Azure Linux's default, and once with it on request. Runs as
# root, with build.sh's outputs in the directory given (default: this script's).
set -euo pipefail
dir=${1:-$(dirname "$(readlink -f "$0")")}

echo "kernel $(uname -r); THP $(cat /sys/kernel/mm/transparent_hugepage/enabled)"
dmesg --clear
insmod "$dir/hv_spike.ko"
stat -c '%n: %F, mode %a, %U:%G' /dev/hv-spike
# The hugetlb cases map two 2 MiB pages at a time.
echo 2 > /proc/sys/vm/nr_hugepages
shmem=/sys/kernel/mm/transparent_hugepage/shmem_enabled
saved=$(sed 's/.*\[\(.*\)\].*/\1/' "$shmem")
for mode in never advise; do
    echo "$mode" > "$shmem"
    echo "shmem THP: $(cat "$shmem")"
    "$dir/hv-spike-test"
done
echo "$saved" > "$shmem"
rmmod hv_spike
dmesg
if dmesg | grep -Eq 'BUG|Oops|WARNING|Call Trace'; then
    echo "hv-spike: the kernel logged a problem"
    exit 1
fi
echo "hv-spike: PASS"
