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
# and interrupts. The wired NICs are the runner's (`wired_nics`): Ethernet interfaces (type 1) of a
# device, which the root's DHCP configuration takes, without Wi-Fi's `phy80211` or `wireless`, since
# rfkill may keep Wi-Fi down. A NIC that its driver can't bring up fails; one without a link, such as
# one without a cable, is left out.
network() {
    for net in /sys/class/net/*; do
        [ "$(cat "$net/type" 2>/dev/null)" = 1 ] && [ -e "$net/device" ] || continue
        [ -e "$net/phy80211" ] || [ -e "$net/wireless" ] && continue
        name=${net##*/}
        ip link set "$name" up || fail "$name doesn't come up"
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

# On a boot of hv, checks that none of the root's RAM is in hv's pool, which hv's log locates, in
# the runner's copy or in what hv still holds: `pool: frames 0x<start>..0x<end>`, in 4 KiB frames.
# On every boot, checks that Linux can write most of its free RAM, which a frame of hv's in it
# would turn into a reset.
memory() {
    if [ "$stage" = hv ]; then
        copy=${HV_BM_RESULTS-}/boot/${HV_BM_SEQ-}/hv.log
        pool=$({ cat "$copy" 2>/dev/null; hvctl log 2>/dev/null; } |
            sed -n 's/^hv: pool: frames 0x\([0-9a-f]*\)\.\.0x\([0-9a-f]*\)$/\1 \2/p' | head -n 1)
        [ -n "$pool" ] || fail "hv's log doesn't locate hv's pool"
        start=$((0x${pool% *} << 12))
        end=$((0x${pool#* } << 12))
        for ram in $(sed -n 's/^ *\([0-9a-f]*\)-\([0-9a-f]*\) : System RAM$/\1-\2/p' /proc/iomem); do
            [ $((0x${ram#*-})) -lt "$start" ] || [ $((0x${ram%-*})) -ge "$end" ] ||
                fail "the root's RAM $ram overlaps hv's pool"
        done
        pass "none of the root's RAM is in hv's pool, $(printf '%x-%x' "$start" $((end - 1)))"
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

# Takes each CPU but the first offline, then brings each back. With no other CPU that can go
# offline, as on a machine with one, there's nothing to check.
hotplug() {
    set -- /sys/devices/system/cpu/cpu[1-9]*/online
    if [ ! -e "$1" ]; then
        echo "left out: no CPU can go offline"
        return
    fi
    for file in "$@"; do
        cpu=${file%/online}
        echo 0 >"$file" || fail "${cpu##*/} doesn't go offline"
    done
    online=$(cat /sys/devices/system/cpu/online)
    [ "$online" = 0 ] || fail "CPUs $online stay online"
    for file in "$@"; do
        cpu=${file%/online}
        echo 1 >"$file" || fail "${cpu##*/} doesn't come back online"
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
