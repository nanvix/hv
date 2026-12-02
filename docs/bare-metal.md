# Bare metal

The bring-up checklist for running hv on real hardware. It follows PLAN.md §3.3, §8.4, and §10, and the
`baremetal-laptop` todo fills it in (the todo keeps its ID, but targets the bare-metal test machine).

> **Status: skeleton.** hv doesn't boot on the development machine (owner decision, 2026-12-01). Bare-metal work
> targets a dedicated Intel test machine, which hasn't been provided yet.

## Safety rules

These apply to every step on the bare-metal test machine.

1. **Ask the owner first.** Every firmware change, boot-order change, and boot of hv needs the owner's approval,
   each time.
2. **Have the disk-encryption recovery key at hand** (for example, BitLocker's) before any firmware or boot change.
   Booting anything else changes TPM measurements, which can trigger recovery.
3. **Never mount the machine's internal NVMe (or any internal disk) read-write** from the hv root. hv boots only
   from USB.
4. **Confirm that the machine's device policy allows** booting a custom hypervisor and turning Secure Boot off.
5. **Keep a way back:** write down the firmware settings before changing them, and check that the machine still
   boots its own OS without the USB stick.

## Machine record

Record what bring-up needs, at the level of detail that reproduces an issue. The repository is public: leave out
serial numbers, asset tags, and anything else that identifies the machine.

| Item | Value |
|---|---|
| CPU family; hybrid P- and E-cores? | |
| Firmware: VT-x, VT-d, Secure Boot | |
| TXT/SMX state; `IA32_FEATURE_CONTROL` (lock bit, VMX outside SMX) | |
| IOMMU: DRHD units and RMRRs | |
| Serial console or IPMI SOL | |
| Display, storage, USB, and network devices | |
| Disk encryption on internal disks | |

## Prerequisites

- [ ] The owner has approved this bring-up session.
- [ ] The recovery key is at hand, and the firmware settings are written down.
- [ ] The USB image is built with `cargo xtask image`: an ESP (hvloader, hv, the boot configuration, the
      `kernel-hv` kernel and initramfs) plus the Azure Linux root partition.
- [ ] The root image mounts nothing from internal disks.
- [ ] The machine's ACPI tables are captured for fixtures, then scrubbed of identifying strings before they're
      committed ([testing](testing.md#fixtures)).

## Firmware settings (with the owner's approval)

- [ ] VT-x and VT-d on.
- [ ] Secure Boot off; signing hv comes later.
- [ ] USB boot allowed. Prefer the one-time boot menu over changing the boot order.

## Bring-up

| Step | Expected evidence | Result |
|---|---|---|
| hvloader starts from USB | Loader output on the GOP console | |
| hv starts | hv's banner and the BootInfo summary on the GOP console | |
| VT-d | DMAR parsed, RMRRs reserved, the chipset and firmware lock bits closed, units that drain, need no write-buffer flushing (RWBF = 0), aren't in caching mode, and have queued invalidation and 4-level tables (hv refuses to start otherwise), VT-d on every DRHD, or firmware's VT-d taken over | |
| SMP and VMX | One hardware thread per core online in hv (every thread with the SMT opt-in), and every sibling started once, then parked; VMX on each online thread; the `IA32_FEATURE_CONTROL` and TXT checks pass | |
| The root boots | Azure Linux reaches `multi-user.target` with every root vCPU online | |
| Root devices | Display (or the efifb/simpledrm fallback), USB, and network (or USB Ethernet) | |
| `hvdrv` | The module loads, and `hvctl log` shows hv's log | |
| A child | A Linux child runs | |
| Shutdown paths | Reboot and poweroff work | |
| Crash diagnostics | After an induced panic and a warm reboot, the persistent log is readable | |

## Platform hazards

- **Hybrid CPUs:** P- and E-cores report different CPUID data, so child CPUID must be normalized, and the RFDS
  mitigation matters on the E-cores.
- **Firmware quirks:** RMRRs (for example for the integrated GPU), and devices that keep doing DMA after
  ExitBootServices.
- **TXT/SMX** state affects VMXON.
- **Power management:** MWAIT and HWP pass through to the root.
- **No UEFI runtime services** in the root: no efivars, and SMBIOS needs its own strategy.
- **No serial port** on many client machines: diagnostics then come from the GOP console, the log ring, and the
  persistent crash log.

## Recovery

1. Power off, and remove the USB stick: the machine boots its own OS.
2. Restore the firmware settings that were written down, including Secure Boot.
3. If disk-encryption recovery starts, enter the recovery key.

## Findings

| Date | Step | Result | Notes |
|---|---|---|---|
