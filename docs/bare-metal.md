# Bare metal

The bring-up checklist for running hv on real hardware. It follows PLAN.md §3.3, §8.4, and §10, and the
`baremetal-laptop` todo fills it in (the todo keeps its ID, but targets the bare-metal test machine).

> **Status:** the USB image and the steps below are ready; the dedicated Intel test machine hasn't been provided
> yet, and its family isn't named. hv doesn't boot on the development machine (owner decision, 2026-12-01). v0
> supports bare metal only on the IA_UNTRUSTED host bridges that the lock table lists, whose firmware sets
> MSR_BIOS_DONE's IA_UNTRUSTED: some 11th-generation Intel Core lines, and the 12th generation onward, with no 6th
> to 10th generation part (owner decision, 2026-12-04).
>
> On `main`, hv checks the platform's lock bits on the host bridges that its table knows, and refuses any other
> host bridge (#1257, #1262, #1264, #1265; [what hv refuses](#what-hv-refuses-on-bare-metal)). It brings VT-d up
> and applies its VT-d refusals, boots the root (`root-linux-boot`, #742), and has crash diagnostics' runtime
> (`crash-diagnostics`, #866): the panic screen, its delay, and the replay of the previous boot's log.

## Safety rules

These apply to every step on the bare-metal test machine.

1. **Ask the owner first.** Every firmware change and boot-order change needs the owner's approval, each time.
   Booting hv needs one standing approval per iteration, which the owner gives on that iteration's packet:
   - its plan, with its number of boots and its time budget;
   - the image's SHA-256, and, for a stick that updates itself, that of the signed manifest that it applies.

   The approval covers every boot of that plan on that image, and nothing else: a new image, a new manifest, or a
   new plan needs a new approval.
2. **Have the disk-encryption recovery key at hand** (for example, BitLocker's) before any firmware or boot change.
   Booting anything else changes TPM measurements, which can trigger recovery.
3. **Never mount the machine's internal NVMe (or any internal disk) read-write** from the hv root. hv boots only
   from USB.
4. **Confirm that the machine's device policy allows** booting a custom hypervisor and turning Secure Boot off.
5. **Keep a way back:** write down the firmware settings before changing them, and check that the machine still
   boots its own OS without the USB stick.
6. **Bring no internal disk up in an unattended run.** Run unattended only an image that:
   - keeps Linux's drivers for internal storage from loading, in its boots with hv and without (at least `nvme`,
     `ahci`, `vmd`, `mmc_block`, and `ufshcd_pci`, and any other that the machine's storage controllers need), so
     that neither the root nor a probe ever sees an internal disk;
   - mounts only partitions of the stick it booted from, found by their GUIDs.
7. **Suspend any TPM-bound disk encryption for the session.** If the machine's own OS uses BitLocker or another
   TPM-bound disk encryption, suspend it from that OS, with no automatic resume, before the session's first
   firmware change, and keep the recovery key at hand anyway (rule 2). Suspending it usually leaves the disk's key
   on the disk in the clear, so anyone who can boot the machine can read that disk: keep the machine under physical
   control until it's resumed, once the settings are restored (rule 8).
   For BitLocker on the OS volume, `manage-bde -protectors -disable C: -RebootCount 0` suspends it, and
   `manage-bde -protectors -enable C:` resumes it.
8. **Restore everything at the session's end:**
   - the boot order;
   - Secure Boot, as it was before the session;
   - every other setting written down under rule 5.

   Then check that the machine boots its own OS without the stick, and resume the disk encryption that rule 7
   suspended, if any.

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

- [ ] The owner has approved this bring-up session and, for its boots of hv, the iteration's packet (rule 1).
- [ ] The machine's device policy allows booting unsigned code and a custom hypervisor, and turning Secure Boot
      off (PLAN.md §3.3). A managed machine may forbid either, or report it.
- [ ] The disk-encryption recovery key of every internal disk is at hand, and the firmware settings are written
      down. Firmware changes and booting the USB stick change the TPM's measurements, so the machine's own OS may
      ask for the key on its next boot. Any TPM-bound disk encryption is suspended for the session (rule 7).
- [ ] A USB stick of 16 GB or more whose contents may be lost.
- [ ] The USB image is built and written to the stick ([below](#the-usb-image)).
- [ ] A way to see the consoles: the display shows hvloader, hv, and the root; a serial port or IPMI SOL, if the
      machine has one, shows hv's log on COM1 and the root's console on COM2.
- [ ] A network that the root can reach over Ethernet with DHCP, or a USB Ethernet adapter (RTL8152 or CDC
      Ethernet), to log in over SSH.
- [ ] The root image mounts nothing from internal disks: its `/etc/fstab` names only the stick's partitions, and its
      command line keeps the drivers of internal disks from loading ([the USB image](#the-usb-image)).
- [ ] The machine's ACPI tables are captured for fixtures, then scrubbed of identifying strings before they're
      committed ([testing](testing.md#fixtures)).

## The USB image

`cargo xtask image usb` builds the image, after the Linux artifacts that it's made from
([Linux images](linux-images.md)):

```powershell
cargo xtask rpms        # kernel-hv, hvdrv-kmod, hv-tools, ... in the build container
cargo xtask images      # target/images/root.raw, root-boot/, child.raw and minimal/, with the Image Customizer
cargo xtask image usb   # target/images/usb.raw; --release for the optimized hv and hvloader
```

`usb.raw` is a GPT disk of about 10 GiB, with four partitions:

| Partition | GPT type | What it holds |
|---|---|---|
| `HV-ESP` (a FAT32 volume label) | EFI system partition | hvloader, hv, the root's and the minimal child's kernels and initramfs, and `hv.toml` (below) |
| The root disk's root partition | Linux root (x86-64) | Azure Linux with `kernel-hv`, hvdrv, hvctl and OpenVMM, as `cargo xtask images` built it |
| `HVCHILD` (a GPT partition name) | Linux filesystem data | The Azure Linux child's whole disk, `child.raw` with its own GPT, which OpenVMM opens as a child partition's disk |
| `HVRESULTS` (both a GPT partition name and a FAT32 volume label) | Microsoft basic data | Empty: 4 GiB for unattended runs' plans and results (`--results-gib` picks another size). Windows reads it without tools |

The first two keep the root disk's GUIDs, since the root's command line names its root partition by its GUID and its
`/etc/fstab` names the ESP. The last two get GUIDs derived from the root disk's, so each image's are its own. The ESP
holds:

| ESP path | What it is |
|---|---|
| `\EFI\BOOT\BOOTX64.EFI` | hvloader, as the removable-media loader that firmware starts from a USB stick |
| `\EFI\hv\hvloader.efi` | hvloader again, for a firmware boot entry |
| `\EFI\hv\hv.elf` | hv |
| `\EFI\hv\vmlinuz`, `\EFI\hv\initramfs.img` | The root's `kernel-hv` and its generic initramfs, which carries the USB storage drivers |
| `\EFI\hv\minimal\vmlinuz`, `\EFI\hv\minimal\initramfs.img` | The minimal child ([Linux images](linux-images.md)), which the root's tests run as a child partition |
| `\EFI\hv\hv.toml` | hvloader's configuration: hv's defaults, and the root's command line with `root=PARTUUID=…` |

Unlike the QEMU scenarios' `hv.toml`, the image's has no development-only setting: it never sets
`unsafe_vtd_without_catch_all` or `unsafe_unlocked_platform`, so hv refuses a DMAR without a catch-all VT-d unit,
and it refuses a platform whose lock bits it can't check, as it must on real hardware ([what hv
refuses](#what-hv-refuses-on-bare-metal)).

The root never brings an internal disk up (rule 6):

- The image's root command line, in its boots with hv and without, keeps Linux's drivers for client machines'
  storage from loading: NVMe, AHCI (SATA), Intel VMD, legacy IDE, eMMC, and UFS. `module_blacklist=` makes the
  kernel refuse those that are modules, and `initcall_blacklist=` skips those built into `kernel-hv`, as NVMe and
  legacy IDE are. A machine with another storage controller needs its driver added first.
- `hv-stick.service` mounts `HVRESULTS` at `/run/hv-stick/results`, after `fsck.fat` repairs what a reset left
  behind, and links `HVCHILD` as `/run/hv-stick/child`. It takes both only from the disk that holds the root
  filesystem, the stick that the command line names by its root partition's GUID, whatever other disks hold.

The root's journal persists across boots, and the root has `curl` and the OpenSSH clients.
`cargo xtask qemu usb-boot` boots the same layout from a USB stick in QEMU, with QEMU's `hv.toml`, which is the
check to run before writing a stick.

### Test-lab options

> **Warning:** the image is for a test lab only. Never use it on a machine that holds anything of value, or that
> anyone outside the lab can reach. Root has no password and is logged in automatically on COM2. Whoever controls
> the root controls every partition that hv runs: the root creates them, maps their memory, and runs their devices.

Two build options open the image further, for a test machine that needs them:

- `--autologin-tty1` also logs root in on tty1, the display's console, for a machine without a serial port.
- `--ssh-key <file>` authorizes the OpenSSH public keys in `<file>` for root, beside the key that `cargo xtask
  images` generated. `<file>` is a `.pub` file; xtask refuses a private key. It lets other machines in the lab
  reach the root over SSH without a copy of the generated key.

```powershell
cargo xtask image usb --autologin-tty1 --ssh-key $HOME\.ssh\id_ed25519.pub
```

Both edit the image's root partition in the build container, so they need Docker
([docker](../docker/README.md#image-usbs-test-lab-options)).

## Writing the image

Writing the image replaces everything on the stick, so first make sure which disk the stick is: by its bus (USB),
size, and model, never by its number alone.

- **Windows:** list the USB disks with `Get-Disk | Where-Object BusType -eq USB`, then write `usb.raw` with a raw
  image writer, such as balenaEtcher or Rufus in DD image mode, which verify the write.
- **Linux:** find the stick with `lsblk -o NAME,TRAN,SIZE,MODEL` (`TRAN` is `usb`), then:

  ```sh
  sudo dd if=target/images/usb.raw of=/dev/sdX bs=4M conv=fsync status=progress
  ```

Afterwards, the stick has a FAT32 volume labeled `HV-ESP` with `EFI\hv\hv.toml` on it, and an empty one labeled
`HVRESULTS`. The image is smaller than the stick, so its backup GPT sits at the image's end, not the stick's: Linux
logs that the alternate GPT header isn't at the end of the disk, and firmware uses the primary table. `sudo sgdisk
-e /dev/sdX` moves the backup table to the end.

## Firmware settings (with the owner's approval)

- [ ] VT-x on (Intel Virtualization Technology). hv needs VMX outside SMX enabled in `IA32_FEATURE_CONTROL`, and
      the register locked, which the firmware does when VT-x is on. Record the TXT setting too.
- [ ] VT-d on (Intel VT for Directed I/O). Firmware lists the VT-d units in the ACPI DMAR table only when it's on,
      and hv protects its memory from device DMA with them before it builds anything that it relies on.
- [ ] Secure Boot off. hvloader, hv, `kernel-hv`, and `hvdrv` are unsigned for now; signing comes with a later
      todo, before any boot with Secure Boot (PLAN.md §7.3).
- [ ] UEFI boot from USB allowed; legacy boot (CSM) isn't needed, since the image boots only through UEFI. For one
      attended boot, prefer the one-time boot menu over changing the boot order. An unattended run reboots many
      times, so it needs the stick first in the boot order for the session, with the owner's approval; restore the
      order at the session's end (rule 8).

## Booting

1. Plug in the stick, and start the machine from it through the firmware's one-time boot menu (its UEFI entry).
2. hvloader prints what it loads on the firmware's console, then starts hv.
3. hv's log goes to the display (the GOP console) and to COM1. It brings up VT-d, starts the other CPUs, and boots
   the root.
4. The root's console is on the display (`console=tty0`) and on COM2 (`console=ttyS1,115200`), where root is
   logged in automatically (on the display too, with `--autologin-tty1`). Root has no password: log in over SSH
   with the key that the image build generated, `ssh -i target/images/ssh/id_ed25519 root@<address>`, or with one
   that `--ssh-key` added.

## Debugging

`\EFI\hv\hv.toml` on the stick is a text file on a FAT32 volume, which any OS can edit between boots:

- **hv's log:** `log = "debug"` or `"trace"` under `[hv]` shows more of it (the default is `"info"`).
- **hv's serial console:** `serial` under `[hv]` picks the port, `"com1"` (the default) to `"com4"`, or `"none"`
  without one. With IPMI SOL, pick the port that the BMC redirects. The root's console then needs another port in
  `[root] cmdline`, and its automatic login doesn't follow: the image sets it up on ttyS1 (COM2) only
  (`images/azurelinux/root.yaml`), so log in over SSH, or move that getty override and rebuild the image.
- **The panic screen:** a fatal error after BootInfo's validation leaves hv's report on the display for
  `panic_seconds` (30 by default) under `[hv]` before the reset; raise it to read or photograph the report, or set 0
  to reset at once ([crash diagnostics](architecture/crash-diagnostics.md)).
- **The root's command line:** `cmdline` under `[root]`. For example, replace `rd.shell=0` with `rd.shell rd.debug`
  to get the initramfs's shell when it can't find the root partition, or add `systemd.log_level=debug`. hv appends
  its own parameters after it ([boot](architecture/boot.md)).
- **After a crash:** the next boot's hv replays the end of the previous boot's log on its consoles, and `hvctl log`
  shows it from the root. That needs the region to survive the warm reset: hvloader claims it at the same address on
  every boot, but the firmware may still reuse its pages, so the bring-up checks it ("Crash diagnostics" below).

hvloader rejects an `hv.toml` with an unknown key or a malformed value and says which line is wrong, so a typo
stops the boot rather than being ignored.

## What hv refuses on bare metal

hv refuses to start on a machine whose firmware or hardware would leave a hole in its protections. It logs the
reason, then stops as after any fatal error, by resetting the platform ([crash
diagnostics](architecture/crash-diagnostics.md)). Where the report shows depends on how far hv got:

- Once BootInfo is valid, on every console: COM1, the log ring, and the display, with the panic screen.
- With an invalid BootInfo, only on the serial console, since hv starts the GOP console after validation.
- When hvloader and hv disagree on BootInfo's magic or version, nowhere: hv resets before its consoles start, so a
  stick that resets right after hvloader's "starting hv" points there.

The refusals that real firmware may trip:

- **No catch-all VT-d unit.** One DRHD must have INCLUDE_PCI_ALL set, since a device that no unit lists would do
  DMA without translation. QEMU's DMAR lists its devices instead, which is why only QEMU scenarios set the
  development-only override; never set it on a test machine.
- **Platform lock bits.** Before it hands over, firmware must set MSR_BIOS_DONE's IA_UNTRUSTED on every thread,
  leave SMRR valid over TSEG on every CPU, and set the host bridge's lock bits. hv checks them on the host bridges
  that its table knows: the 11th generation Intel Core's UP3, UP4, and H35 lines, the 12th generation's S and H
  lines, and the 13th and 14th generations' S lines ([boot](architecture/boot.md#vt-d-first)). The symptom is `hv
  refuses to start: firmware left NAME open on host bridge VVVV:DDDD: …`, `hv refuses to start: SMRR (…) doesn't
  cover TSEG, …`, or `hv refuses to start: CPU N's SMRR differs from the bootstrap processor's`; or `hv refuses to
  start: hv doesn't know the lock bits of host bridge VVVV:DDDD` for any other host bridge. The development-only
  `unsafe_unlocked_platform` is for QEMU, whose q35 has no such locks; never set it on a test machine.
- **Other VT-d limits:** a DMAR without units, a unit outside PCI segment 0 (v0 drives
  segment 0 alone, which rules out multi-segment servers), or register bases that are 0, not 4-KByte-aligned, or
  shared by two units; a unit that can't drain reads and writes or that needs write-buffer flushing (RWBF); a unit
  in caching mode, or without queued invalidation or 4-level second-stage tables, or narrower than 30 bits of guest
  address (MGAW); a processor without CLFLUSH; and units whose largest pages make the identity domain's tables
  outgrow the boot pool: with 4-KiB pages only, they take about 2 MiB per GiB of the memory that the platform
  describes ([boot](architecture/boot.md#vt-d-first)).
- **Firmware's invalidation queue stays on.** When firmware leaves VT-d's queued invalidation running, hv waits until
  each unit has fetched its descriptors and turns the queue off. QEMU's unit keeps the queue on unless the last
  descriptor it fetched was an invalidation wait, and real units may too. hv then refuses to start rather than add a
  wait of its own to firmware's queue (confirmed by the owner, 2026-12-03). The symptom is `hv refuses to start: VT-d
  unit N keeps firmware's invalidation queue on; its last descriptor, at 0x…, has type T, not a wait (0x5)`; or
  `… isn't in RAM that the entry identity map reaches` when the memory map doesn't list the descriptor's address as
  RAM, so hv doesn't read it; or `… it hasn't fetched the descriptors from H up to T` if the unit never fetches them;
  or `… on, although its last descriptor, at 0x…, is a wait (0x5)` if the unit keeps the queue on anyway.
  **Revisit on the test machine:** if real firmware trips this, record the log, and ask the owner about option (b),
  hv appending its own wait to firmware's queue before turning it off.
- **Invalid ACPI tables.** Every table in the root's view (each that the RSDT or XSDT lists, and the FADT's DSDT
  and FACS) must lie whole in one of the memory map's ACPI regions, with a valid checksum if it has one. In v0, hv
  stops the boot rather than leave a table out (owner decision, 2026-12-02), until real firmware shows that it must
  be more lenient.
- **A sleep register that hv can't police.** The root may enter no sleep state but S5, since the platform would
  resume without hv, so hv polices every register that requests one ([root
  partition](architecture/root-partition.md#intercepts)). It refuses a FADT with a sleep control register
  (`SLEEP_CONTROL_REG`, hardware-reduced ACPI) in any address space, a PM1 control block (`X_PM1a_CNT_BLK` or
  `X_PM1b_CNT_BLK`) outside I/O space or past its first port's bit 0, a PM1 control block or `SMI_CMD` past port
  FFFFh, which names no I/O port, and a `PM1_CNT_LEN` below 2, and names the register in the log (owner decision,
  2026-12-03, to revisit on the test machine if it trips).
- **No x2APIC**, and an invalid BootInfo (hvloader and hv out of step).

A refusal is a finding: record the log in the table below, and ask the owner before trying a workaround.

## Bring-up

| Step | Expected evidence | Result |
|---|---|---|
| hvloader starts from USB | Loader output on the firmware's console | |
| hv starts | hv's banner and the BootInfo summary on the GOP console | |
| VT-d | DMAR parsed, RMRRs reserved, every unit meeting hv's [VT-d requirements](architecture/boot.md#vt-d-first) (hv refuses to start otherwise), VT-d on every DRHD, or firmware's VT-d taken over (if hv refuses because firmware's invalidation queue stays on, see [what hv refuses](#what-hv-refuses-on-bare-metal): revisit option (b) with the owner) | |
| SMP and VMX | One hardware thread per core online in hv, and every sibling started once, then parked; VMX on each online thread; the `IA32_FEATURE_CONTROL` and TXT checks pass | |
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
- **Peer-to-peer DMA:** hv's VT-d identity domain maps nothing above the end of the memory that the platform
  describes (the highest among the first 4 GiB, RAM, hv's regions, and the RMRRs), so DMA to device memory above it,
  such as another device's high 64-bit BAR, faults, as under Linux's identity domain. The unit records the fault,
  and hv logs it at the end of boot (logging at run time, through Stats and LogRead, is in review). Record such a
  fault as a finding.
- **TXT/SMX** state affects VMXON.
- **Power management:** MWAIT and HWP pass through to the root.
- **No UEFI runtime services** in the root: no efivars, and SMBIOS needs its own strategy.
- **No serial port** on many client machines: diagnostics then come from the GOP console, the log ring, and the
  persistent crash log.

## Recovery

1. Power off, and remove the USB stick: the machine boots its own OS.
2. Restore the firmware settings that were written down, including the boot order and Secure Boot (rule 8).
3. If disk-encryption recovery starts, enter the recovery key. Once the machine's own OS is up, resume the disk
   encryption that rule 7 suspended, if any.

## Findings

| Date | Step | Result | Notes |
|---|---|---|---|
