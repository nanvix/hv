#!/bin/sh
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The bare-metal stick's test `root-checks` (docs/bare-metal.md, "Tests"), which the runner starts
# as `/usr/libexec/hv/bm/root-checks --out <dir>`. It checks the boot that runs it on the machine,
# as the root-azurelinux scenario's hv-test.sh does under QEMU. On a boot of hv, it also checks what
# hv takes from the root: the DMAR, and the memory of hv's pool. On a native boot, the same checks
# give a baseline, so that a check that fails under hv alone points at hv. Each check prints a line,
# and the first that fails prints why last and exits with status 1: the runner takes that line for
# the test's reason.
set -u

# The root's free RAM that the memory check writes, in quarters of MemAvailable.
FILL_QUARTERS=3
# hv's boot pool, which hv.toml's reserve_mib sets: 256 MiB by default.
HV_POOL_MIB=256
# How long a wired NIC's link may take to come up, and then the NIC to get an IPv4 address.
CARRIER_SECONDS=10
DHCP_SECONDS=60

stage=${HV_BM_STAGE:-native}

fail() {
    echo "$*"
    exit 1
}

pass() { echo "ok: $*"; }

# Checks that the boot reached multi-user.target with no unit failed.
booted() {
    state=$(timeout 300 systemctl is-system-running --wait)
    failed=$(systemctl --failed --no-legend --plain | cut -d ' ' -f 1 | xargs)
    systemctl is-active -q multi-user.target || fail "multi-user.target isn't active (system $state)"
    [ "$state" = running ] || fail "the system is $state, with the failed units ${failed:-(none)}"
    pass "multi-user.target is active, and no unit failed"
}

# Checks that every CPU that the OS has is online.
cpus() {
    present=$(cat /sys/devices/system/cpu/present)
    online=$(cat /sys/devices/system/cpu/online)
    [ "$online" = "$present" ] || fail "CPUs $online are online, of $present"
    pass "CPUs $online are online"
}

# Checks the ACPI tables: none with a bad checksum, and, on a boot of hv, no DMAR, which hv keeps.
acpi() {
    ! dmesg | grep -q 'Incorrect checksum' || fail "an ACPI table has a bad checksum"
    if [ "$stage" = hv ]; then
        [ ! -e /sys/firmware/acpi/tables/DMAR ] || fail "the root sees a DMAR"
    fi
    pass "no ACPI table has a bad checksum$([ "$stage" = hv ] && echo ', and the root sees no DMAR')"
}

# Checks that the stick is the only disk that Linux brought up, since the stick's command lines
# keep the machine's own disks down (docs/bare-metal.md, safety rule 6), and that it reads.
disks() {
    for disk in /sys/block/*; do
        case ${disk##*/} in loop* | ram* | zram* | dm-*) continue ;; esac
        case $(readlink -f "$disk") in
        */usb*) ;;
        *) fail "Linux brought up the disk ${disk##*/}, which isn't on USB" ;;
        esac
    done
    root=$(findmnt -n -o SOURCE /)
    dd if="$root" of=/dev/null bs=1M count=16 iflag=direct status=none ||
        fail "the stick's root partition, $root, doesn't read"
    pass "the stick is the only disk up, and $root reads"
}

# Checks that each wired NIC whose link comes up gets an IPv4 address by DHCP, which needs its DMA
# and interrupts. A NIC without a link, such as one without a cable, is left out.
network() {
    for net in /sys/class/net/*; do
        [ -e "$net/device" ] && [ ! -e "$net/wireless" ] || continue
        name=${net##*/}
        ip link set "$name" up 2>/dev/null
        waited=0
        until [ "$(cat "$net/carrier" 2>/dev/null)" = 1 ]; do
            waited=$((waited + 1))
            [ "$waited" -le "$CARRIER_SECONDS" ] || break
            sleep 1
        done
        if [ "$waited" -gt "$CARRIER_SECONDS" ]; then
            echo "left out: $name has no link"
            continue
        fi
        waited=0
        until ip -4 -o addr show dev "$name" | grep -q ' inet '; do
            waited=$((waited + 1))
            [ "$waited" -le "$DHCP_SECONDS" ] || fail "$name has a link, but no IPv4 address after $DHCP_SECONDS s"
            sleep 1
        done
        pass "$name has $(ip -4 -o addr show dev "$name" | sed 's/.* inet \([^ ]*\).*/\1/')"
    done
}

# On a boot of hv, checks that hv's pool is reserved. On every boot, checks that Linux can write
# most of its free RAM, which a frame of hv's in it would turn into a reset.
memory() {
    if [ "$stage" = hv ]; then
        pool=
        for range in $(sed -n 's/^\([0-9a-f]*\)-\([0-9a-f]*\) : Reserved$/\1-\2/p' /proc/iomem); do
            size=$((0x${range#*-} - 0x${range%-*} + 1))
            [ "$size" -ge $((HV_POOL_MIB << 20)) ] && pool=$range
        done
        [ -n "$pool" ] || fail "no reserved range of $HV_POOL_MIB MiB or more, for hv's pool"
        pass "hv's pool is reserved: $pool"
    fi
    available=$(sed -n 's/^MemAvailable: *\([0-9]*\) kB$/\1/p' /proc/meminfo)
    mib=$((available / 1024 * FILL_QUARTERS / 4))
    fill=$(mktemp -d) || fail "no directory for the memory check"
    mount -t tmpfs -o size="${mib}m" tmpfs "$fill" || fail "no tmpfs for the memory check"
    dd if=/dev/zero of="$fill/fill" bs=1M count="$mib" status=none
    written=$?
    umount "$fill" && rmdir "$fill"
    [ "$written" -eq 0 ] || fail "writing $mib MiB of free RAM failed"
    pass "wrote $mib MiB of free RAM"
}

# Takes each CPU but the first offline, then brings each back.
hotplug() {
    for cpu in /sys/devices/system/cpu/cpu[1-9]*; do
        echo 0 >"$cpu/online" || fail "${cpu##*/} doesn't go offline"
    done
    online=$(cat /sys/devices/system/cpu/online)
    [ "$online" = 0 ] || fail "CPUs $online stay online"
    for cpu in /sys/devices/system/cpu/cpu[1-9]*; do
        echo 1 >"$cpu/online" || fail "${cpu##*/} doesn't come back online"
    done
    cpus
    pass "CPUs go offline and come back"
}

[ "${1-}" = --out ] || fail "usage: root-checks --out <dir>"
echo "root-checks on a $stage boot"
booted
cpus
acpi
disks
network
memory
hotplug
echo "passed"
