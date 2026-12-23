#!/bin/sh
# Copyright(c) The Maintainers of Nanvix.
# Licensed under the MIT License.

# The root's side of the Azure Linux root scenarios (docs/PLAN.md section 9.4, `root-linux-boot`).
# hv's ESP carries this script, and the root's command line has systemd start it, as a unit of its
# own, once the root boots. It reports each check to the kernel log, which the root's console on
# COM2 shows, and ends a run through QEMU's isa-debug-exit: "r" (0x72) when every check passes,
# "f" (0x66) when one fails. A power-off ends the poweroff mode's run instead.
#
# Usage: hv-test.sh azurelinux|hvctl-raise|poweroff|reboot
#   azurelinux  boot to multi-user.target with no failed unit; all CPUs online; no DMAR and no bad
#               ACPI checksum; hv-ctl enumerated, with PCIe on its bridge and ASPM under Linux's
#               control, and bound to hvdrv, with a vector for each CPU, and unbound and bound again,
#               where the root's ACPI view presents it; the virtio and e1000e devices working; hv's
#               memory reserved; CPU offline and online
#   hvctl-raise boot as azurelinux does, with hv-ctl presented; then each of its entries' messages,
#               which hv's test-hvctl build raised, reached the CPU that its vector is aimed at
#   poweroff    boot, then power off (S5), which ends QEMU
#   reboot      boot, then reboot; after the reset, which boots hv again, boot again and end the run
set -u

# The root's free RAM that the memory check writes, in quarters of MemAvailable.
FILL_QUARTERS=3
# hv's boot pool, which hv.toml's reserve_mib sets: 256 MiB by default.
HV_POOL_MIB=256
# The file that marks the reboot mode's second boot. The root disk keeps its writes until QEMU exits.
REBOOTED=/var/lib/hv-test-rebooted

log() { echo "hv-test: $*" >/dev/kmsg; }

# Ends the run with isa-debug-exit's value $1 (port 0xf4).
finish() {
    # QEMU exits as soon as it gets the value: let the console catch up first.
    sleep 2
    printf %s "$1" | dd of=/dev/port bs=1 seek=244 count=1 status=none
    sleep 60
    exit 1
}

fail() {
    log "FAIL: $*"
    finish f
}

pass() { log "ok: $*"; }

# Waits for the boot to finish, and checks that it reached multi-user.target with no unit failed.
booted() {
    state=$(systemctl is-system-running --wait)
    systemctl --failed --no-legend --plain | while read -r unit _; do log "failed unit: $unit"; done
    systemctl is-active -q multi-user.target || fail "multi-user.target isn't active (system $state)"
    [ "$state" = running ] || fail "multi-user.target is active, but the system is $state"
    pass "multi-user.target is active (system $state)"
}

# Checks that every CPU that the root has is online.
cpus() {
    present=$(cat /sys/devices/system/cpu/present)
    online=$(cat /sys/devices/system/cpu/online)
    [ "$online" = "$present" ] || fail "CPUs $online are online, of $present"
    pass "CPUs $online are online"
}

# Checks the root's ACPI view: no DMAR, no table with a bad checksum, and the view reserved.
acpi() {
    [ ! -e /sys/firmware/acpi/tables/DMAR ] || fail "the root sees a DMAR"
    ! dmesg | grep -q 'Incorrect checksum' || fail "an ACPI table has a bad checksum"
    grep -q ' : ACPI Tables$' /proc/iomem || fail "/proc/iomem has no ACPI tables"
    pass "no DMAR, no bad ACPI checksum, ACPI tables reserved"
}

# Checks hv-ctl where the root's ACPI view presents it, with an SSDT whose OEM table ID is "HV-CTL":
# Linux enumerates the device, and its configuration space reads, each read through hv's emulation;
# Linux controls PCIe on its bridge; hvdrv binds it, claims its BAR0, and turns on its memory decoding
# and bus mastering.
hvctl() {
    presented=
    for table in /sys/firmware/acpi/tables/SSDT*; do
        [ "$(dd if="$table" bs=1 skip=16 count=6 status=none 2>/dev/null)" = HV-CTL ] && presented=1
    done
    if [ -z "$presented" ]; then
        pass "the root's ACPI view doesn't present hv-ctl"
        return
    fi
    device=
    for dev in /sys/bus/pci/devices/*; do
        [ "$(cat "$dev/vendor"):$(cat "$dev/device")" = 0x1414:0x6876 ] && device=$dev
    done
    [ -n "$device" ] || fail "the root's ACPI view presents hv-ctl, but Linux didn't enumerate it"
    bytes=$(dd if="$device/config" bs=256 count=1 status=none | wc -c)
    [ "$bytes" -ge 64 ] || fail "hv-ctl's configuration space reads $bytes bytes"
    pass "hv-ctl is ${device##*/}, whose configuration space reads $bytes bytes"
    osc
    driver=$(readlink "$device/driver")
    [ "${driver##*/}" = hvdrv ] || fail "hv-ctl's driver is '${driver##*/}', not hvdrv"
    # The Command register: memory space enable (bit 1) and bus master enable (bit 2).
    command=$(od -An -tu2 -j4 -N2 "$device/config")
    [ $((command & 6)) -eq 6 ] || fail "hv-ctl's Command register is $command, without MSE and BME"
    grep -q ' : hvdrv$' /proc/iomem || fail "/proc/iomem has no BAR0 that hvdrv claims"
    pass "hvdrv drives hv-ctl, with BAR0 claimed, memory decoding and bus mastering on"
    aimed
}

# Checks that Linux controls PCIe on the bridge of hv-ctl, $device, as the bridge's _OSC grants, and
# ASPM: if the _OSC of any bridge fails or is missing, Linux gives up ASPM on every device, and then
# refuses each write to its policy. Writing back the policy in force, the one in brackets, changes
# nothing.
osc() {
    bridge=$(readlink -f "$device/../firmware_node")
    bridge=${bridge##*/}
    dmesg | grep -q "acpi $bridge: _OSC: OS now controls \[" ||
        fail "Linux doesn't control PCIe on hv-ctl's bridge, $bridge"
    policy=$(sed 's/.*\[\(.*\)\].*/\1/' /sys/module/pcie_aspm/parameters/policy)
    echo "$policy" >/sys/module/pcie_aspm/parameters/policy || fail "Linux has given up ASPM"
    pass "Linux controls PCIe on hv-ctl's bridge, $bridge, and ASPM, whose policy is $policy"
}

# Checks that hv-ctl, $device, has an MSI-X vector for each entry, with entry k aimed at CPU k.
aimed() {
    # Linux numbers the vectors in the order of their entries.
    count=0
    for irq in $(vectors "$device"); do
        aim=$(cat "/proc/irq/$irq/effective_affinity_list")
        [ "$aim" = "$count" ] || fail "hv-ctl's entry $count (IRQ $irq) is aimed at CPU $aim"
        count=$((count + 1))
    done
    [ "$count" -gt 0 ] || fail "hv-ctl has no MSI-X vector"
    pass "hv-ctl has $count MSI-X vectors, entry k aimed at CPU k"
}

# Unbinds hv-ctl, $device, from hvdrv, which frees its interrupts and vectors and releases BAR0,
# and binds it again, which sets them up again, where hvctl found it.
rebind() {
    [ -n "${device-}" ] || return
    echo "${device##*/}" >/sys/bus/pci/drivers/hvdrv/unbind || fail "hvdrv doesn't unbind hv-ctl"
    [ ! -e "$device/driver" ] || fail "hv-ctl stays bound"
    [ -z "$(ls "$device/msi_irqs" 2>/dev/null)" ] || fail "hv-ctl keeps its MSI-X vectors"
    ! grep -q hvdrv /proc/interrupts || fail "/proc/interrupts keeps hvdrv's interrupts"
    ! grep -q ' : hvdrv$' /proc/iomem || fail "/proc/iomem keeps hvdrv's BAR0"
    command=$(od -An -tu2 -j4 -N2 "$device/config")
    [ $((command & 4)) -eq 0 ] || fail "hv-ctl's Command register is $command, with BME"
    echo "${device##*/}" >/sys/bus/pci/drivers/hvdrv/bind || fail "hvdrv doesn't bind hv-ctl again"
    aimed
    pass "hvdrv unbinds hv-ctl and binds it again"
}

# The IRQs of device $1's MSI-X vectors, in increasing order.
vectors() {
    ls "$1/msi_irqs" | sort -n
}

# Checks that each of hv-ctl's entries interrupted the CPU that its vector is aimed at, with the
# message that hv's test-hvctl build raised before the root booted: /proc/interrupts counts it in
# that CPU's column. hvctl, which runs first, checks the aim, and leaves $device set.
raised() {
    k=0
    for irq in $(vectors "$device"); do
        # The IRQ's line: "<irq>:", then a count for each online CPU.
        line=$(grep "^ *$irq:" /proc/interrupts) || fail "/proc/interrupts doesn't list IRQ $irq"
        # shellcheck disable=SC2086
        set -- $line
        [ $# -gt $((k + 1)) ] || fail "/proc/interrupts has no count for IRQ $irq on CPU $k"
        shift $((k + 1))
        [ "$1" -ge 1 ] || fail "hv-ctl's entry $k (IRQ $irq) didn't interrupt CPU $k"
        k=$((k + 1))
    done
    pass "each of hv-ctl's $k entries interrupted its CPU"
}

# The network interface that driver $1 drives.
interface() {
    for net in /sys/class/net/*; do
        driver=$(readlink "$net/device/driver")
        [ "${driver##*/}" = "$1" ] && echo "${net##*/}"
    done
}

# Checks that the virtio and e1000e NICs get an IPv4 address from QEMU's DHCP server, which
# needs their DMA and interrupts, and that the virtio disk and the NVMe root disk read.
devices() {
    for driver in virtio_net e1000e; do
        net=$(interface "$driver")
        [ -n "$net" ] || fail "no $driver interface"
        waited=0
        until ip -4 -o addr show dev "$net" | grep -q ' inet '; do
            waited=$((waited + 1))
            [ "$waited" -le 60 ] || fail "$net ($driver) has no IPv4 address after 60 s"
            sleep 1
        done
        pass "$net ($driver) has $(ip -4 -o addr show dev "$net" | sed 's/.* inet \([^ ]*\).*/\1/')"
    done
    dd if=/dev/vda of=/dev/null bs=1M count=16 status=none || fail "the virtio disk doesn't read"
    pass "the virtio disk reads"
    root=$(findmnt -n -o SOURCE /)
    case $root in
    /dev/nvme*) pass "the root file system is on $root" ;;
    *) fail "the root file system is on $root, not NVMe" ;;
    esac
}

# Checks that hv's memory is reserved: hv's boot pool is one reserved range, and Linux can write
# most of its free RAM, which a frame of hv's in it would turn into a reset.
memory() {
    pool=
    for range in $(sed -n 's/^\([0-9a-f]*\)-\([0-9a-f]*\) : Reserved$/\1-\2/p' /proc/iomem); do
        size=$((0x${range#*-} - 0x${range%-*} + 1))
        [ "$size" -ge $((HV_POOL_MIB << 20)) ] && pool=$range
    done
    [ -n "$pool" ] || fail "no reserved range of $HV_POOL_MIB MiB or more, for hv's pool"
    pass "hv's pool is reserved: $pool"
    available=$(sed -n 's/^MemAvailable: *\([0-9]*\) kB$/\1/p' /proc/meminfo)
    mib=$((available / 1024 * FILL_QUARTERS / 4))
    mkdir -p /run/hv-fill
    mount -t tmpfs -o size="${mib}m" tmpfs /run/hv-fill || fail "no tmpfs for the memory check"
    dd if=/dev/zero of=/run/hv-fill/fill bs=1M count="$mib" status=none || fail "writing $mib MiB failed"
    umount /run/hv-fill
    pass "wrote $mib MiB of the root's free RAM"
}

# Takes each CPU but the first offline, then brings each back.
hotplug() {
    for cpu in /sys/devices/system/cpu/cpu[1-9]*; do
        echo 0 >"$cpu/online" || fail "${cpu##*/} doesn't go offline"
    done
    [ "$(cat /sys/devices/system/cpu/online)" = 0 ] || fail "CPUs $(cat /sys/devices/system/cpu/online) stay online"
    for cpu in /sys/devices/system/cpu/cpu[1-9]*; do
        echo 1 >"$cpu/online" || fail "${cpu##*/} doesn't come back online"
    done
    cpus
    pass "CPU offline and online"
}

case ${1-} in
azurelinux)
    booted
    cpus
    acpi
    hvctl
    rebind
    devices
    memory
    hotplug
    log "passed"
    finish r
    ;;
hvctl-raise)
    booted
    cpus
    hvctl
    [ -n "${device-}" ] || fail "the root's ACPI view doesn't present hv-ctl"
    raised
    log "passed"
    finish r
    ;;
poweroff)
    booted
    log "powering off"
    systemctl poweroff
    ;;
reboot)
    if [ -e "$REBOOTED" ]; then
        booted
        log "back after the reboot"
        finish r
    fi
    booted
    touch "$REBOOTED" && sync || fail "can't mark the reboot"
    log "rebooting"
    systemctl reboot
    ;;
*)
    fail "usage: hv-test.sh azurelinux|hvctl-raise|poweroff|reboot"
    ;;
esac
