# Bare metal

> **Deferred to v2** (owner, 2026-12-18): "Defer all physical validation to v2. Use virtualized infrastructure now;
> keep physical checks tracked as unverified." No iteration is authorized before then. Every physical check on this
> page is unverified until it runs on hardware, tracked by an issue labeled `deferred: v2`: iteration 0 (#2053),
> `root-reboot-children` across a real reboot (#2071), the TCO watchdog on newer chipsets (#2072), the AMD checks
> (#2073), the probe's MCFG on AMD (#2095), and the VT-x and VT-d checks that nesting can't make (#2111). A run nested
> under QEMU/WHPX or KVM never stands in for one.

The bring-up checklist for running hv on real hardware. It follows PLAN.md §3.3, §8.4, and §10, and the
`baremetal-laptop` todo fills it in (the todo keeps its ID, but targets the bare-metal test machine).

> **Status:** the USB image and the steps below are ready; the dedicated Intel test machine hasn't been provided
> yet, and its family isn't named. hv doesn't boot on the development machine (owner decision, 2026-12-01). v0
> supports bare metal only on the IA_UNTRUSTED host bridges that the lock table lists, whose firmware sets
> MSR_BIOS_DONE's IA_UNTRUSTED: some 11th-generation Intel Core lines, and the 12th generation onward, with no 6th
> to 10th generation part (owner decision, 2026-12-04).
>
> On `main`, hv checks the platform's lock bits on the host bridges that its table knows, and refuses any other
> host bridge (#1257, #1262, #1264, #1265; [what hv refuses](#what-hv-refuses-on-bare-metal)). It asks for the
> firmware's word on its SMI handlers (#3121). It brings VT-d up and applies its VT-d refusals, boots the root
> (`root-linux-boot`, #742), and has crash diagnostics' runtime (`crash-diagnostics`, #866): the panic screen, its
> delay, and the replay of the previous boot's log.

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

Record what bring-up needs, at the level of detail that reproduces an issue, in private storage. The machine's
records, its runs' bundles, and the reports on them never go into this repository, which is public, since even
their model-level IDs, such as the CPU's signature and the host bridge's IDs, reveal the machine's generation.
Fixtures and tests committed here use IDs that don't come from the test machine: made-up ones, or, where a test needs
a host bridge that hv knows, an entry of hv's lock table other than the test machine's.

| Item | Value |
|---|---|
| CPU family; hybrid P- and E-cores? | |
| Firmware: VT-x, VT-d, Secure Boot, memory encryption (TME, or AMD's SME and TSME) | |
| TXT/SMX state; `IA32_FEATURE_CONTROL` (lock bit, VMX outside SMX) | |
| IOMMU: DRHD units and RMRRs | |
| Host bridge: in hv's lock table? | |
| Watchdog: TCO timer; can it reset the machine (NO_REBOOT not locked)? | |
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
- [ ] The machine's ACPI tables are captured for fixtures, then scrubbed before they're committed: identifying
      strings and IDs replaced with made-up ones ([testing](testing.md#fixtures)).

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
`unsafe_vtd_without_catch_all`, `unsafe_unlocked_platform`, or `unsafe_missing_microcode`, so hv refuses a DMAR without
a catch-all VT-d unit, or without one of the processor's own units,
a platform whose lock bits it can't check or whose firmware doesn't vouch for its SMI handlers,
and a CPU that's known to lack a fix against speculation, as it must on real hardware
([what hv refuses](#what-hv-refuses-on-bare-metal)).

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
- [ ] The SMI handlers' protection on, where the firmware has a setting for it, such as "SMM Security Mitigation" on
      Dell's machines. hv starts only where the firmware vouches for its SMI handlers
      ([what hv refuses](#what-hv-refuses-on-bare-metal), which says how to look).
- [ ] On an AMD machine (#2073), SVM and the IOMMU on, in place of VT-x and VT-d. The same stick runs the root under
      SVM, which hv picks by the processor's vendor, over AMD-Vi, whose IOMMUs firmware lists in the ACPI IVRS table.
- [ ] Memory encryption off: Intel's Total Memory Encryption (TME, or TME-MK with several keys), or on an AMD machine
      Secure Memory Encryption (SME) and its transparent form (TSME), which are settings of their own.
      - **With TME or TSME on,** the processor makes a new key at every boot, so after a reset, hv's persistent log
        reads as noise ([crash diagnostics](architecture/crash-diagnostics.md#the-persistent-log-region)). The next
        boot can't replay it, and in an unattended run, a step that expects hv to stop (`"refusal"` or
        `"panic-then-replay"`) fails even where hv stops as it should, since the runner finds the stop only there.
        Otherwise, hv is meant to run that way, so a later session can turn the encryption back on to test it.
      - **TME's bypass,** where the firmware has it, keeps the log readable, so it's as good as TME off.
      - **With SME on,** hv runs no root ([what hv refuses](#what-hv-refuses-on-bare-metal)).
      - **To tell which it is:** Linux logs `x86/tme: enabled by BIOS` where TME is on, even where it's bypassed, and
        its `ccp` driver logs `psp: TSME enabled`. Bit 31 of IA32_TME_ACTIVATE says whether TME is bypassed; hvloader's
        record of each boot has that MSR ([section 5](#bootinfobin)).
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
  to reset at once ([crash diagnostics](architecture/crash-diagnostics.md)). The display shows none of the report
  before the panic screen. If it stays on hv's last records and never turns red, COM1 and the next boot's replay have
  the report, as far as hv got.
- **The root's command line:** `cmdline` under `[root]`. For example, replace `rd.shell=0` with `rd.shell rd.debug`
  to get the initramfs's shell when it can't find the root partition, or add `systemd.log_level=debug`. hv appends
  its own parameters after it ([boot](architecture/boot.md)).
- **After a crash:** the next boot's hv replays the end of the previous boot's log on its consoles, and `hvctl log`
  shows it from the root. That needs the region to survive the warm reset: hvloader claims it at the same address on
  every boot, but the firmware may still reuse its pages, so the bring-up checks it ("Crash diagnostics" below), and
  memory encryption makes it unreadable ([firmware settings](#firmware-settings-with-the-owners-approval)).

hvloader rejects an `hv.toml` with an unknown key or a malformed value and says which line is wrong, so a typo
stops the boot rather than being ignored.

## What hv refuses on bare metal

hv refuses to start on a machine whose firmware or hardware would leave a hole in its protections. It logs the
reason, then stops as after any fatal error, by resetting the platform ([crash
diagnostics](architecture/crash-diagnostics.md)). Where the report shows depends on how far hv got:

- Once BootInfo is valid, on every console: COM1, the log ring, and the display, as the panic screen.
- With an invalid BootInfo, only on the serial console, since hv starts the GOP console after validation.
- When hvloader and hv disagree on BootInfo's magic or version, nowhere: hv resets before its consoles start, so a
  stick that resets right after hvloader's "starting hv" points there.

The refusals that real firmware may trip:

- **No catch-all VT-d unit.** One DRHD must have INCLUDE_PCI_ALL set, since a device that no unit lists would do
  DMA without translation. QEMU's DMAR lists its devices instead, which is why only QEMU scenarios set the
  development-only override; never set it on a test machine.
- **A VT-d unit that the DMAR leaves out.** The processor's graphics and its imaging unit have a VT-d unit of their own,
  and so has each Thunderbolt port on the 11th generation. The catch-all doesn't replace them. hv reads from the
  processor where the firmware placed these and the default one. It starts only if the DMAR lists the default unit and
  that of each of these devices that's there, and if they're on ([boot](architecture/boot.md#vt-d-first), #3122).
  - **The symptom** is `hv refuses to start: nothing translates the DMA of the graphics (00:02.0): the DMAR leaves out
    GFXVTBAR's VT-d unit, at 0xfed90000`, or `…: GFXVTBAR reads 0x0, so its VT-d unit is off`, or the same of another
    device with its register. Where one base belongs to two devices, it's `hv refuses to start: the VT-d unit of the
    graphics (00:02.0) is at 0x…, and so is another one`. Where hv can't tell what's where, it's `…: hv can't tell where
    the host bridge's VT-d units are: MCHBAR reads …`, `…: hv can't tell where the Thunderbolt ports are: PCIEXBAR reads
    …`, or `…: hv doesn't know the VT-d unit of the Thunderbolt port at 00:07.0, VVVV:DDDD`.
  - **What helps:** VT-d turned on in the firmware's setup for that device, too, or the device turned off there, or
    newer firmware. Never set `unsafe_vtd_without_catch_all`, which makes this refusal a warning, on a test machine.
  - **A warning that needs no action:** `VT-d: IPUVTDBAR reads 0x0, so hv takes the DMAR's word on the imaging unit's
    VT-d unit`. Note the machine, since it shows how firmware uses that register.
- **Platform lock bits.** Before it hands over, firmware must set MSR_BIOS_DONE's IA_UNTRUSTED on every thread,
  leave SMRR valid over TSEG on every CPU, and set the host bridge's lock bits. hv checks them on the host bridges
  that its table knows: the 11th generation Intel Core's UP3, UP4, and H35 lines, the 12th generation's S and H
  lines, and the 13th and 14th generations' S lines ([boot](architecture/boot.md#vt-d-first)). The symptom is `hv
  refuses to start: firmware left NAME open on host bridge VVVV:DDDD: …`, `hv refuses to start: SMRR doesn't cover
  TSEG, …`, or `hv refuses to start: CPU N's SMRR differs from the bootstrap processor's`; or `hv refuses to
  start: hv doesn't know the lock bits of host bridge VVVV:DDDD` for any other host bridge. The development-only
  `unsafe_unlocked_platform` is for QEMU, whose q35 has no such locks; never set it on a test machine.
- **A CPU feature that writes memory by itself.** Firmware must leave Processor Trace, the hardware feedback interface,
  PEBS, and Remote Action Requests off on every CPU: the processor would go on writing where firmware told it to
  ([boot](architecture/boot.md#vt-d-first), #3158). The symptom is `hv refuses to start: firmware left NAME on, with
  which CPU N writes memory by itself: …`. For Processor Trace, look for an item of that name among the setup's CPU
  settings, and switch it off: EDK2 has a debugging option that leaves it on. We know of no firmware that leaves another
  one on. Linux doesn't show what firmware left: its own driver turns the hardware feedback interface on.
- **SMI handlers that the firmware doesn't vouch for.** The root calls the firmware's SMI handlers, which run above hv
  with all of memory in reach, so hv starts only where the firmware promises that they check what they're asked for: its
  ACPI table WSMT sets all three flags, FIXED_COMM_BUFFERS, COMM_BUFFER_NESTED_PTR_PROTECTION, and
  SYSTEM_RESOURCE_PROTECTION ([threat model](threat-model.md#assumptions), #3121). Where the firmware lists two, each
  must.
  - **To look before hv is installed,** run this as root under Linux. It prints `00000007` for each WSMT with all three
    flags, and an error where the firmware lists none:

    ```bash
    for table in /sys/firmware/acpi/tables/WSMT*; do od -An -tx4 -j36 -N4 "$table"; done
    ```

  - **The symptom** is `hv refuses to start: the firmware doesn't vouch for its SMI handlers: it lists no WSMT`, or
    `…: its WSMT's flags, 0x4, lack FIXED_COMM_BUFFERS, COMM_BUFFER_NESTED_PTR_PROTECTION`, which names each flag that's
    missing.
  - **What helps:** the firmware's setting for it, if it has one, such as Dell's "SMM Security Mitigation", or newer
    firmware. The development-only `unsafe_unlocked_platform` is for QEMU, whose firmware makes no such promise; never
    set it on a test machine.
  - **How common it is:** of the 89 machines with a chipset of the 11th to 14th generations in
    [linuxhw/ACPI](https://github.com/linuxhw/ACPI), 75 have all three flags, among them all nine desktops of the 12th
    to 14th generations; 6 have only the third, 6 none, and 2 no WSMT. Some of HP's list two, each with all three.
- **An open switch for the chipset's SMIs.** With it, the root could turn SMIs off, and have the firmware's SMI handler
  answer a command later, in hv's registers (#3123). The firmware locks it with SMI_LOCK. hv tries to move the switch,
  and refuses to start if it moves ([boot](architecture/boot.md#vt-d-first)). The symptom is `hv refuses to start:
  firmware left the switch for SMIs open: GBL_SMI_EN, at port 0x1830`, or `…: the FADT's PM1a control register doesn't
  lead to the switch for SMIs`, where there's no such port, or nothing answers at it. We know of no machine that has the
  switch open: Intel's reference firmware for these lines locks it unless the vendor turns that off. Newer firmware is
  all that would help.
- **A CPU without a fix against speculation.** hv refuses to start on a CPU that's known to lack what its mitigations
  need there ([speculation mitigations](architecture/partitions-and-world-switch.md#speculation-mitigations)), most of
  which microcode brings. The symptom is `hv refuses to start: CPU N lacks …; hv loads no microcode, so only newer
  firmware, a newer CPU, or the hypervisor below hv, if any, may provide them`, a line for each such CPU, which names
  what it lacks. Update the firmware (BIOS), which loads its own microcode before hvloader starts: hv loads none, and
  drops the root's loads, so a newer microcode package in the root changes nothing. The development-only
  `unsafe_missing_microcode` is for test setups whose outer hypervisor hides the fixes; never set it on a test machine.
- **A processor outside hv.** Every enabled processor in the MADT must run hv, the SMT siblings that hv parks among
  them, since the root could run code of its own on one that doesn't
  ([boot](architecture/boot.md#every-processor-runs-hv)). hv runs on 64 at most. The symptom is `hv refuses to start:
  the firmware lists N more processors than the 64 that hv runs on: switch SMT off in the firmware, or some cores`; or
  `hv refuses to start: the root could run code outside hv on the processor with x2APIC ID N, which didn't come online`,
  or `…, which has neither VMX nor SVM on, …`, as where firmware leaves VT-x off on one thread alone, and then an
  earlier line of hv's says why (`vmx: CPU N: unusable: …`). hv also refuses a processor that the platform can turn on
  later: `hv refuses to start: the firmware lists a processor that can be turned on later, …`. Of the 662 machines in
  [linuxhw/ACPI](https://github.com/linuxhw/ACPI), two list more than 64 processors: Intel servers, whose host bridges
  hv refuses anyway (#3107).
- **Other VT-d limits:** a DMAR without units, a unit outside PCI segment 0 (v0 drives
  segment 0 alone, which rules out multi-segment servers), or register bases that are 0, not 4-KByte-aligned, or
  shared by two units; a unit that can't drain reads and writes or that needs write-buffer flushing (RWBF); a unit
  in caching mode, or without queued invalidation or 4-level second-stage tables, or narrower than 30 bits of guest
  address (MGAW); a processor without CLFLUSH; and units whose largest pages make the identity domain's tables
  outgrow the boot pool: with 4-KiB pages only, they take about 2 MiB per GiB of the memory that the platform
  describes ([boot](architecture/boot.md#vt-d-first)).
- **A VT-d unit that doesn't finish a command.** hv polls a unit's status up to 1,000,000 times for each command, and
  then refuses to start. The symptom is `hv refuses to start: VT-d: Unit(N, Timeout)`. The first such wait isn't for a
  command of hv's: if firmware changed whether the unit's protected memory regions are enabled (PMEN_REG's EPM), and
  the unit hasn't followed yet (PRS), hv waits until it has, since a unit takes one command at a time. The record of a
  native boot shows PMEN_REG ([`bootinfo.bin`](#bootinfobin), "VT-d at hand-over").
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
  refuses rather than leave a table out (owner decision, 2026-12-02), until real firmware shows that it must be
  more lenient. A table that the XSDT lists (the RSDT without an XSDT) stops hv's boot: the symptom is `hv refuses to
  start: the firmware's ACPI tables: ERROR`, where ERROR names the check, such as `Address` (outside the ACPI regions)
  or `Checksum`. Any other table, such as the DSDT or the FACS, leaves hv running without a root: `the root kernel
  can't boot: the root's ACPI view: ERROR; hv runs no root`.
- **A missing ACPI table, or a second one.** hv takes the processors from the MADT, the sleep registers that it
  polices from the FADT, and the IOMMUs from the DMAR or the IVRS. It reads one of each, so it refuses firmware that
  lists no MADT or no FADT (`NoMadt` and `NoFadt`, as ERROR above), and firmware that lists a second FADT, DMAR, or
  IVRS, whose registers or IOMMUs it would leave out (`SecondFadt`, `SecondDmar`, and `SecondIvrs`). On AMD's
  platforms, it also refuses a second MCFG (`SecondMcfg`): the IOMMUs are PCI functions there, and hv hides them from
  the root in the ECAM ranges of the first one alone. The same table listed twice counts as two. None of the 662
  machines in [linuxhw/ACPI](https://github.com/linuxhw/ACPI), a public collection, has any of these (#3046). A few
  list two MADTs, which give the same processors, or two HPETs, or on Intel two MCFGs, and hv takes the first one, as
  Linux does.
- **A sleep register that hv can't police.** The root may enter no sleep state but S5, since the platform would
  resume without hv, so hv polices every register that requests one ([root
  partition](architecture/root-partition.md#intercepts)). It refuses a FADT with a PM1 control block
  (`X_PM1a_CNT_BLK` or `X_PM1b_CNT_BLK`) outside I/O space or past its first port's bit 0, a PM1 control block or
  `SMI_CMD` past port FFFFh, which names no I/O port, and a `PM1_CNT_LEN` below 2, and names the register in the log
  (owner decision, 2026-12-03, to revisit on the test machine if it trips). It also refuses a PM1 control block for
  which the older field (`PM1a_CNT_BLK` or `PM1b_CNT_BLK`) and the newer one name different registers, and a sleep
  control register (`SLEEP_CONTROL_REG`) on a hardware-reduced platform, and on any other platform unless it's the
  first or second byte of PM1a's control register, where hv polices it. Many real machines name one there (#3046): hv's
  check takes 656 of the 662 FADTs in [linuxhw/ACPI](https://github.com/linuxhw/ACPI), and the other 6 are of
  hardware-reduced platforms. If a machine under hv doesn't suspend, or doesn't turn off, hv's log says whether hv
  dropped the root's request: `dropped the root's request for sleep type 5 (byte 1 of PM1a's control register)`, for
  example, or `dropped the root's request for S4BIOS (port 0x…)`. hv logs only the first request of each kind in a
  boot, so one line can stand for many.
- **No x2APIC**, and an invalid BootInfo (hvloader and hv out of step).
- **Memory past the root's tables.** The root's EPT or NPT ends at 48 address bits at most, and lower where Intel's
  TME-MK takes some of the processor's. hv's frame table ends there too. If the memory map lists memory past that end,
  hv refuses to start: `frame table: memory at 0x…..0x… (Firmware(Persistent)) reaches past its end`, for example, then
  `hv refuses to start: the memory map's regions are empty, …`. hvloader refuses memory, or a framebuffer, past 128 TiB
  (2^47) before that: `hvloader: memory at 0x…..0x… ends above 128 TiB`, for example. hv leaves out what holds no memory
  there, such as MMIO, which the root then can't reach, and logs it: `frame table: left out 0x…..0x… (Firmware(Mmio)),
  which reaches past its end`. Processors with more than 48 bits leave firmware room for all of these, as AMD's EPYC
  9004 and 9005 series do, which have 52.
- **Many address bits without 1-GByte pages.** The root's EPT or NPT maps all that the frame table covers. In 2-MByte
  pages, that takes 4 MiB of tables per TiB, or 1 GiB with 48 address bits, more than hv's boot pool has: `hv refuses to
  start: the root's NPT: OutOfMemory`. No real processor that we know is like that, but a virtual one can be.
- **AMD's memory encryption (SME or SME-MK).** hv runs no root with it on ([nested
  paging](architecture/svm-events-and-paging.md#nested-paging)), so turn it off in the firmware. The symptom is `root
  NPT: none, SVM lacks MemoryEncryptionOff`, then `no root to run`.
- **Intel's memory encryption with several keys (TME-MK), if it takes too many address bits.** The top bits of a
  physical address then choose the key, and hv maps only the memory that the others address, at key ID 0
  ([memory](architecture/memory.md#the-roots-ept)). hv starts with it on, but it runs no root where that leaves fewer
  than 36 bits. The Intel lines above that have TME-MK, from the 12th generation on, aren't near that, with 46-bit
  addresses. The symptom is `root EPT: none, VMX lacks AddressWidths`, then `no root to run`.
- **The processor's virtualization.** hv picks its backend by the processor's vendor: VMX on Intel's, and SVM on
  AMD's and Hygon's. Where that backend can't run, hv runs without a root, and says why: `root EPT: none, VMX lacks
  …` or `root NPT: none, SVM lacks …`, then `no root to run`, for a processor without what the backend needs, as
  with SVM off in firmware (VM_CR.SVMDIS); or `vmx: CPU N: unusable: …`, then `no root to run without VMX`, for VT-x
  off in `IA32_FEATURE_CONTROL`. On another vendor's processor, it names the vendor and runs no root either.

A refusal is a finding: record it in the table below without the machine's IDs, keep its log in private storage
([machine record](#machine-record)), and ask the owner before trying a workaround.

## Bring-up

| Step | Expected evidence | Result |
|---|---|---|
| hvloader starts from USB | Loader output on the firmware's console | |
| hv starts | hv's banner and the BootInfo summary on the GOP console | |
| VT-d | DMAR parsed, RMRRs reserved, every unit meeting hv's [VT-d requirements](architecture/boot.md#vt-d-first) (hv refuses to start otherwise), VT-d on every DRHD, or firmware's VT-d taken over (if hv refuses because firmware's invalidation queue stays on, see [what hv refuses](#what-hv-refuses-on-bare-metal): revisit option (b) with the owner) | |
| SMP and VMX | One hardware thread per core online in hv, and every sibling started once, then parked; VMX on each online thread; the `IA32_FEATURE_CONTROL` and TXT checks pass | |
| `vmx-smoke`'s guests | hv's `test-vmx` variant, booted before any other: on every CPU, hv logs that the guest enters with IA32_DEBUGCTL `0x4803`, bits 11 and 14 among them, and that its exit leaves hv 0. The guest reads `0x4803` back on an 11th-generation Core, and `0x4802` from the 12th on, where the LBRs are architectural, so bit 0 always reads 0 (SDM, Vol. 3B, 21.4.2), and hv stops if it reads anything else. No nested run has set bits 11 and 14, and the root's Linux sets bit 14 on each CPU as it starts, so hv would stop there if a VM entry refused it (#2927). If a healthy machine stops with "reads 0x4802, not 0x4803", look at LBR_FMT first, bits 5:0 of `IA32_PERF_CAPABILITIES`, before suspecting the VM entry: hv expects 0x4802 where it's 3FH, and that it is from the 12th generation on rests on the SDM alone (Vol. 3B, 21.4.3) | |
| The root boots | Azure Linux reaches `multi-user.target` with every root vCPU online | |
| The root's freeze of its counters in SMM | In the root, after `modprobe msr`, MSR 1D9H reads 4000H on every CPU *N*: `dd if=/dev/cpu/N/msr bs=8 count=1 iflag=skip_bytes skip=$((0x1d9)) \| od -An -tx8`, or `rdmsr -a 0x1d9` with msr-tools, which the root image doesn't have. That shows that Linux's bit holds, not that the counters stop (#2927) | |
| Root devices | Display (or the efifb/simpledrm fallback), USB, and network (or USB Ethernet) | |
| `hvdrv` | The module loads, and `hvctl log` shows hv's log | |
| A child | A Linux child runs | |
| Shutdown paths | Reboot and poweroff work | |
| A machine check in a child | hv stops, and reports the partition, the VP, and each bank that holds an error, with its address and its MISC register ([crash diagnostics](architecture/crash-diagnostics.md#machine-checks)), with the child's own CR4.MCE set and with it clear. It takes a real error, such as one that the root injects into a page of the child's through ACPI's EINJ, where the firmware has it, and that the child then reads. The KVM lane's `child-machine-check` gets its machine check from QEMU, so no run has shown that a CPU's own exits to hv, nor what its banks hold then (#2111 for Intel, #2073 for AMD) | |
| Crash diagnostics | After an induced panic and a warm reboot, with memory encryption off, the persistent log is readable. With the `test-crash` variant, it has the record that the panic cuts short, right before the report (#3205) | |

## Unattended runs

> **Status:** being built (2026-12-04): the stick's extra partitions and its runner, hvloader's native mode and its
> record, the probe, and the report. Nothing boots real hardware until the owner approves an iteration (rule 1).

An unattended run boots the test machine many times from one stick, with no one at the keyboard, and powers it off
at the end. A controller on the stick, the runner, follows a plan: a list of steps, each of one or more boots in one
of two stages.

- `native`: Linux boots natively, without hv. Its tests can include the probe, which records the machine and
  predicts which of hv's refusals the machine would trip.
- `hv`: one of the stick's builds of hv, its variants, boots the root, and the runner runs the step's tests there.

Every boot leaves its evidence on the stick. At the end, the runner packs the run into a bundle, which
`cargo xtask bare-metal report` turns into a report.

```mermaid
flowchart TD
    P["power on: the stick boots"] --> L["hvloader: reads and deletes the one-shot,<br/>records the boot"]
    L --> C{"the one-shot?"}
    C -- "native, or none" --> N["native Linux, no hv:<br/>the runner runs the step's tests"]
    C -- "hv and a variant" --> H["hv starts"]
    H -- "the root boots" --> Q["the root: the runner runs<br/>the step's tests"]
    H -- "hv refuses, stops on a fatal<br/>error, or a watchdog fires" --> R["reset"]
    N --> D{"the next step?"}
    Q --> D
    D -- "a boot to make" --> S["write the one-shot; reboot"]
    S --> R
    D -- "none left, or a limit reached" --> E["pack the bundle; power off"]
    R --> L
```

One wait looks like a hang. An SMI that comes between hv's INIT to the other processors and the last AP's start may hold
hv for two seconds, and then each AP that starts, where the firmware's SMI handler waits for processors that take no SMI
yet ([boot](architecture/boot.md#starting-hvs-cpus)). On 32 threads that's about a minute, in which hv logs nothing. If
the firmware started a processor that the MADT doesn't mark as enabled, every later SMI may take two seconds.

Nothing hangs for good:

- each step has a timeout, after which the runner stops its test and reboots for a retry or the next step;
- the platform's watchdog resets a machine that stops: hvloader arms it right before it hands over, and the OS
  feeds it. An unattended stick never boots without it: hvloader powers the machine off if it can't arm it;
- the plan's limits on boots and minutes end any loop that the runner sees, and hvloader's own limit ends one that
  it doesn't, as when native Linux hangs before the runner starts;
- a plan or a state that doesn't parse ends the run: the runner packs what it has and powers off.

### The stick

| Partition | Label | Contents |
|---|---|---|
| ESP (FAT32) | `HV-ESP` | As in the [USB image](#the-usb-image), plus the variants (`\EFI\hv\v\<variant>\`: `hv.elf`, `hv.toml`, and `build.json`), the image's `\EFI\hv\image.json`, the default plan (`\EFI\hv\plan.toml`), and the one-shot (`\EFI\hv\oneshot`) |
| Linux root (ext4) | | Azure Linux, with the runner, the probe, and a persistent journal; and, on a stick that updates itself, its update key ([self-update](#self-update-hvresultsupdateconf-and-the-manifest)) |
| Linux data | `HVCHILD` | The Azure Linux child's disk image |
| Microsoft basic data (FAT32) | `HVRESULTS`, its GPT name and its volume label | The plan, the run's state, a directory per boot, and the bundles; any OS reads it |

`cargo xtask image usb --ladder <plan.toml>` builds the stick, with that plan as its default. It writes `image.json`,
and each variant's `build.json`, from the build: the commit, whether the tree had changes beyond it, untracked files
included, and, for hv, its profile (`release` or `dev`) and features. The variants are those that the plan names:
`release` and `debug` are hv's two builds, and any other variant is named after the cargo feature of hv that it's
built with, such as `test-crash`, in the image's profile. Like the USB image's, a variant's `hv.toml` never sets a
development-only setting. It logs in full (`log = "debug"`), shows the panic screen for 10 seconds, and its root
command line has `hv.bm.stage=hv hv.bm.variant=<variant>`. The stick's own `hv.toml` has the `[ladder]` below, with
`max_boots` twice the plan's, and its root command line, which only native boots use, adds the probe's
`iomem=relaxed intel_iommu=on iommu=pt`. Every boot's root command line has `systemd.watchdog_sec=120`, so that
systemd takes the platform's watchdog over from hvloader and feeds it, and arms it for a reboot too.

Every iteration's stick runs under QEMU first, on the same commits. The scenario `rehearsal` (tests/scenarios/README.md)
builds a stick as `cargo xtask image usb --ladder` does, and boots it under OVMF, through its plan's steps and their
reboots, until the runner powers it off. It then checks `HVRESULTS`: that the run ended as planned, that the bundle
matches its `.sha256`, and that `cargo xtask bare-metal report` reads the bundle without a problem. Its own plan runs
the probe, then a boot of hv that expects hv to refuse, as hv does under QEMU, whose host bridge it doesn't know. The
step passes only through the refusal that the next boot finds in its copy of hv's log. `--plan` rehearses another
plan, such as an iteration's, and then checks only that the run ended, with its bundle whole and readable. No native
boot needs VT-x, so the rehearsal runs under TCG too. A loaded host slows TCG's guest down, so there the stick's root
command lines triple systemd's timeouts for devices and units (`systemd.default_device_timeout_sec=270`
and `systemd.default_timeout_start_sec=270`), and a run that fails after systemd timed out in the guest runs once more:

```powershell
cargo xtask qemu rehearsal --accel tcg
cargo xtask qemu rehearsal --accel tcg --release --plan <iteration's plan.toml>
```

The scenario `rehearsal-hang` rehearses a hang: its one native step runs the test `hang`, so that only the platform's
watchdog, which hvloader armed and systemd took over, ends the boot. The next boot's hvloader keeps TCO2_STS in
`bootinfo.bin`'s section 11, the runner records the step `hung` from it, and the run ends `plan-done`
(`cargo xtask qemu rehearsal-hang --accel tcg`).

**hvloader** reads a `[ladder]` table in `\EFI\hv\hv.toml`, which only the unattended stick has. It reads it from
that file alone, on every boot, so a variant's `hv.toml` has none:

```toml
[ladder]
default = "native"        # the stage without a one-shot: "native" (also without the key) or "hv"
watchdog_seconds = 600    # required, 1 to 1227: the platform's watchdog resets the machine this long after hand-over
max_boots = 48            # required: powers off instead of booting once HVRESULTS holds this many boots
```

The platform's watchdog is the chipset's TCO timer. hvloader arms it right before hand-over, so that its second
timeout, about `watchdog_seconds` later, resets the machine, unless the OS takes it over first: Linux's `iTCO_wdt`,
which systemd feeds. hvloader knows the TCO of the ICH9 LPC bridge, QEMU's q35's, for now. On a machine whose TCO it
doesn't know, it can't arm the watchdog, so it powers the machine off. hvloader leaves the TCO's SMI (SMI_EN's
TCO_EN) as the firmware set it, as Linux's `iTCO_wdt` does by default for this TCO. Firmware whose SMI handler
reloads the timer at its first timeout would keep the second from resetting the machine: the follow-up that adds
the newer PCHs' TCOs, which the ladder's machines have, settles that with their firmware.

On every boot, hvloader:

1. reads `\EFI\hv\oneshot`, if there is one, and deletes it, with the deletion flushed to the stick before it acts,
   so that a boot that resets, hangs into the watchdog, or stops on a fatal error doesn't come back to that choice;
2. finds `HVRESULTS` by its volume label, on the disk that it booted from only, and makes the boot's directory there
   with its record (below). If it can't, or if `HVRESULTS` already holds `max_boots` boots' directories, it logs why
   on the console and powers the machine off, writing nothing. That ends a loop that no runner sees, such as native
   Linux hanging before the runner starts, and the watchdog resetting it, again and again;
3. boots the one-shot's stage, or the default. If a variant fails before hand-over, as for a missing `hv.toml` or
   `hv.elf`, hvloader logs why and boots the default instead. If the default fails too, or if hvloader can't arm
   the watchdog, it logs why and powers the machine off. It writes the boot's record before it arms the watchdog,
   so such a machine still leaves its record and the reason, and again once it has armed it, or tried to, with the
   watchdog as it left it (section 12). An unattended stick never returns to the firmware, which could boot the
   machine's own OS; only the USB image, which someone watches, does.

The one-shot is one line of ASCII, with an optional line break at its end, and hvloader logs and ignores any other
content:

- `native`: boot the root's kernel natively, through its EFI stub, with `\EFI\hv\hv.toml`'s root command line and
  `hv.bm.stage=native`. Native mode uses only `[root]` and `[ladder]`; it ignores `[hv]`, which every `hv.toml`
  still has, so that the file is valid in both modes;
- `hv <variant>`: boot hv with `\EFI\hv\v\<variant>\hv.toml`;
- `hv <variant> fresh`: the same, but hvloader first clears the persistent log region's header, after it has copied
  the region to the boot's record, so that hv starts the region over at its boot 0. The copy is best-effort: without
  `[ladder]`, or if the copy fails, hvloader clears the header anyway, and the previous log is lost. The runner asks
  for it on the first boot of each attempt of a `panic-then-replay` step (below), whose variant stops on purpose on
  the region's boot 0, whatever earlier boots left in the region.

hvloader also appends `hv.bm.seq=<seq>` to the command line, the number of the boot's directory, when it made that
directory. In native mode, it keeps the persistent log region reserved, by appending `memmap=68K$0x<base>` too, so
that Linux leaves it alone and the next boot of hv still finds the last one's log. The runner starts only on a
command line with `hv.bm.stage`.

### The runner

`hv-bm.service` starts the runner, `/usr/libexec/hv/hv-bm` (`root/hv-bm`), once the system is up, and only on a
command line with `hv.bm.stage`: native Linux, or the root under hv. On each boot, the runner:

1. reads the plan and the state on `HVRESULTS`, which `hv-stick.service` mounts at `/run/hv-stick/results`, after
   copying the stick's default plan there if it has none;
2. records the boot of the current step that ended without its runner, if there's one, from the evidence that
   hvloader saved;
3. runs the tests of the current step that this boot can run, and goes on with the steps after it that this boot
   can run too;
4. writes the state, then the one-shot for the next boot, and this boot's `boot.json` last, and reboots. At the run's
   end, it packs the bundle and powers off instead.

Whatever else goes wrong, the machine powers off: the runner does it when it fails, and the service when the runner
can't start or runs for more than 24 hours. A boot that falls into emergency or rescue mode before the runner, such as
one whose file systems don't mount, powers off too (`hv-stick-emergency.service`), and the next boot's runner finds it
without a record of its own. No one waits at the machine. On a boot of hv, the runner follows hv's
log into `hv.log` as it comes, and it writes each test's output to `tests/<test>.log` as it comes too, so that a boot
that hangs keeps them up to then.

#### Tests

A step's test is a program, `/usr/libexec/hv/bm/<test>`, which the runner starts as root with `--out <dir>`, where
`<dir>` is `boot\<seq>\<test>\` on `HVRESULTS`. The test writes its records there, and makes the directory if it
writes any. The probe is the test `probe`. `reboot` and `poweroff` are the runner's own, not programs. In a native
boot, the runner loads the `msr` module before its first test, for the probe.

| A test | When |
|---|---|
| Passes | It exits with status 0 before the step's deadline |
| Fails | It exits with any other status. Its reason is the last line of its output that isn't blank, so a test prints why it failed last |
| Times out | It runs to the step's deadline, `step_started` plus `timeout_minutes`: the runner sends its process group SIGTERM, and SIGKILL 10 s later |
| Asks to run again | It exits with status 75 (`EX_TEMPFAIL`) before the step's deadline: the runner records `again`, writes the state and the one-shot for the step's stage and variant, flushes the journal, syncs it and the stick's two volumes, and reboots at once with `systemctl reboot --force --force --no-sync`, which stops no process and no unit, and syncs nothing else, first, so that the reset ends what the test left running. The step's next boot runs the test again, with `HV_BM_AGAIN` set |

Once a test's own process ends, whatever is left of its process group, such as a helper that it started, gets
SIGTERM, and SIGKILL 10 s later, unless the test asked to run again. Each boot for a test that asks to run again
counts against the run's `max_boots`, and the step's timeout counts from the attempt's first boot as for any of its
boots, so a test that keeps asking ends as `timeout`, or with the run's boots spent: no other cap applies. The next
boot saves the asking boot's journal and kernel log in that boot's directory, since the reboot syncs the journal but
doesn't wait to export it.

| Environment variable | Value |
|---|---|
| `HV_BM_RUN`, `HV_BM_STEP` | The run's and the step's names |
| `HV_BM_SEQ` | The boot's directory, such as `0003` |
| `HV_BM_STAGE` | `native` or `hv` |
| `HV_BM_VARIANT` | hv's variant, on a boot of hv only |
| `HV_BM_RESULTS` | Where `HVRESULTS` is mounted |
| `HV_BM_AGAIN` | On a test's run after it asked to run again, how many times in a row it asked, from 1. A test's first run doesn't have it, so a test reads it with a default, as `${HV_BM_AGAIN:-}` |

A test's output, stdout and stderr together, goes to `tests\<test>.log`, and its result to `tests\<test>.json`.

`root-checks` checks the OS that runs it, as the root-azurelinux scenario's checks do under QEMU, in this order:
1. the boot reached `multi-user.target` with no unit failed;
2. every CPU is online;
3. no ACPI table has a bad checksum, and, on a boot of hv, the root sees no DMAR;
4. the stick is the only disk that Linux brought up, and its root partition reads;
5. each wired NIC comes up, and each whose link comes up within 10 s gets an IPv4 address by DHCP within 60 s;
6. on a boot of hv, none of the root's RAM is in hv's pool, as hv's log locates it; on every boot, Linux writes
   three quarters of its free RAM;
7. every CPU but the first goes offline and comes back, on a machine with more than one.

The first check that fails ends the test, with its line as the reason. On a native boot, the same checks give a
baseline, so that a check that fails only under hv points at hv.

`hang` stops the OS dead, to rehearse the platform watchdog's evidence: it crashes the kernel with panics left
waiting, so that only the watchdog ends the boot, and the next boot's runner records the step `hung`. It never
returns, so a plan names it only where a hang is the point.

The child tests run the drivers of the QEMU scenarios of the same names, on a boot of hv only, and check what those
scenarios check ([tests/scenarios](../tests/scenarios/README.md)):

| Test | Checks |
|---|---|
| `lifecycle-churn` | A child created, run, stopped or run to its exit, and destroyed, 20 times: no frame leaks |
| `child-triple-fault` | A child's triple fault ends only its own VMM, while another child runs on |
| `map-stress` | A child's pages unmapped and mapped again while it runs: no access reaches an unmapped page |
| `isolation-probes` | A child's reads and writes where hv maps nothing all exit to its VMM, while another runs |
| `root-reboot-children` | The root resets with two children running: after it, hv holds no child, replays the first boot's log, and runs a new child |

Each takes hv-tools-tests' copy of what its scenario puts on hv's ESP, from `/usr/lib/hv/tests/esp`, where it
points `/run/hv-esp` first (`root/hv-bm/child-test.sh`). The drivers' helpers (`lib/hv-test.sh`) see
`HV_BM_STAGE`, and work for the runner: the driver's lines are the test's output, its failure's line comes last, and
it never writes port 0xF4, which is QEMU's isa-debug-exit but not the machine's. Only tests make partitions on the
stick, whose root disk keeps their manifests across boots, so a child test destroys every partition installed when
it starts, and fails if one stays installed, or if hv still holds a child a minute later, which an earlier test
leaked. It destroys them again when it ends, even on SIGTERM, saving each one's output from the journal first, as
`<name>.log` in its directory; what the runner's SIGKILL cuts short, the next child test's start cleans.
`root-reboot-children` resets the root under its children by asking to run again ([tests](#tests)): once both
children run, it exits with status 75 without that clean, and prints the time first, and its run after the reboot,
with `HV_BM_AGAIN`, checks what the reset left. Its partitions' manifests are still installed then, so its start's
clean removes them.

### Formats

The runner, hvloader, the probe, and the report share these formats, and this section is their reference.

- Integers in binary files are little-endian.
- Every TOML and JSON file has a `format` key, 1 for the formats below; a reader refuses a format it doesn't know.
- The names of runs, steps, variants, and tests are 1 to 32 lowercase letters, digits, and `-`, starting with a
  letter or a digit. None is a name that Windows reserves for a device (`con`, `prn`, `aux`, `nul`, `com1` to
  `com9`, and `lpt1` to `lpt9`), or, to be safe, `com0` or `lpt0`, since they become file names, on the stick and
  on the hosts that read a bundle.
- Times are RFC 3339 strings in UTC, from the OS's clock. The machine's clock may be off, so a report compares
  durations, never absolute times.
- Every file is written as `<name>.tmp`, flushed, and then renamed, so a reset loses at most the file being
  written. Two files grow during a boot instead, and are written in place, since a boot that hangs would otherwise
  lose them: `hv.log` and `tests/<test>.log`. A reset can cut either one short; with memory encryption off, hv's own
  log survives in the next boot's `prevlog.bin`.

#### The plan: `HVRESULTS\plan.toml`

When `HVRESULTS` has no plan, the runner copies the stick's default there.

```toml
format = 1
run = "lab-a-001"         # names the run and its bundle
budget_minutes = 90       # then the runner packs the bundle and powers off
max_boots = 24
upload = "none"           # or "https"

[[step]]
name = "probe"
stage = "native"
tests = ["probe"]
timeout_minutes = 10

[[step]]
name = "hv-release"
stage = "hv"
variant = "release"       # \EFI\hv\v\release\
tests = ["root-checks", "reboot"]
timeout_minutes = 15

[[step]]
name = "crash-replay"
stage = "hv"
variant = "test-crash"
expect = "panic-then-replay"
timeout_minutes = 10
```

| Key | Meaning |
|---|---|
| `run` | The run's name, which names its bundle |
| `budget_minutes`, `max_boots` | The run's limits: once either is spent, the runner packs the bundle and powers off, and the steps left are `skipped` |
| `upload` | `"none"`, or `"https"` ([below](#the-bundle)) |
| `wake_on_lan`, `rtc_wake_minutes` | Off by default: they wake a stick that updates itself ([below](#self-update-hvresultsupdateconf-and-the-manifest)) |
| `step.name` | The step's name, unique in the plan |
| `step.stage` | `"native"` or `"hv"` |
| `step.variant` | For `"hv"`: the variant, in `\EFI\hv\v\<variant>\` |
| `step.tests` | The tests to run once the OS is up, in order, each at most once; none by default. A test that reboots, such as `reboot`, splits the step across boots: the runner boots the same stage and variant again, and goes on with the next test, or, after a test that asked to run again, runs that test again ([tests](#tests)). `poweroff` ends the run, so it comes last |
| `step.timeout_minutes` | From the step's first boot to its end. When it runs out during a test, the runner stops the test (SIGTERM, then SIGKILL 10 seconds later), records `timeout`, and reboots for the retry or the next step. A boot that hangs where no runner runs is the platform watchdog's, and its step is `hung` |
| `step.on_failure` | `"continue"` with the next step (the default), or `"stop"`: pack the bundle and power off |
| `step.retries` | How many more times a failed step runs; 0 by default |
| `step.expect` | What passes: `"up"` (the default), the OS comes up and the step's tests pass; `"refusal"`, hv refuses to start; `"panic-then-replay"`, the variant stops on purpose on its first boot of the attempt, which the runner makes with `fresh`, and its second boot, without it, replays that stop's report from the persistent log region |

#### The run's state: `HVRESULTS\state.json`

The runner's own record, which it rewrites at each milestone and before each reboot:

```json
{
  "format": 1,
  "run": "lab-a-001",
  "started": "2026-01-01T09:00:12Z",
  "boots": 3,
  "step": 1,
  "attempt": 0,
  "test": 1,
  "step_started": "2026-01-01T09:06:30Z",
  "step_boots": [1, 2],
  "status": "launched",
  "results": [{ "step": "probe", "result": "passed", "boots": [0], "reason": null }],
  "end": null
}
```

| Key | Meaning |
|---|---|
| `started`, `boots` | When the run's first boot started, and how many boots it has had |
| `step`, `attempt`, `test` | The current step's index in the plan, its attempt, and the index of its next test, all from 0 |
| `again` | How many times in a row the current test asked to run again ([tests](#tests)), which its next run gets as `HV_BM_AGAIN`. The runner leaves it out at 0, and a state without it reads as 0 |
| `step_started`, `step_boots` | When the current attempt's first boot started, which its timeout counts from, and the attempt's boots so far, which tell the first boot of `panic-then-replay` from its second |
| `status` | The current step's progress: `launched` (its boot started), `up` (its OS came up: native Linux, or the root under hv), `done`, `failed`, `timeout`, or `hung` |
| `results` | One entry per finished step: its name, its result (`passed`, `failed`, `timeout`, `hung`, or `skipped`), its last attempt's boots, and its first error line or null |
| `end` | Null while the run goes on, and then why it ended: `plan-done`, `budget`, `max-boots`, `stopped` (a step failed with `on_failure = "stop"`), `bad-plan`, or `bad-state` |

When a boot finds the current step `launched` but not `up`, the step's last boot failed before its OS came up, as
when hv refuses to start, and the runner records that boot from the evidence that hvloader saved. A step whose boot
the platform watchdog reset is `hung`, as the next boot's record shows ([section 11](#bootinfobin)): its TCO2_STS has
SECOND_TO_STS, and its GCS, as that boot's hvloader found it, has NO_REBOOT clear, since firmware that leaves the timer
running with NO_REBOOT set sets the bit without a reset. Where the lost boot's own record has section 12, that must
show its timer armed too, with TMR_HLT and NO_REBOOT clear. Where the next boot left no record, or one without section
11, the runner asks the watchdog's driver for its flags about the last reset (`bootstatus`), which tell only on the
boot right after the lost one, and only where the driver can tell. Otherwise it can't tell, and the step is `failed`.

The runner finds why hv stopped in the lost boot's own records, the next boot's `prevlog.bin`, by one exact line. hv
starts every fatal report with `hv: error: fatal error; hv stops`, which nothing else logs, and the report's first
error line after it is the cause, such as `hv refuses to start: …`, or the marker itself when hv logged nothing after
it. The runner skips the lines that hv replays from the boot before (`previous boot: `), and reads no other error
line as a stop, but a `hv refuses to start: ` line without the marker still counts as a refusal. hv adopts the
persistent log region only once BootInfo is valid, so a boot that stopped before then leaves nothing of its own
there: the region still holds the log of the boot before it, marker and all, and only the boot number in the region's
header, unchanged since the lost boot's own copy, shows that it's stale ([`prevlog.bin`](#prevlogbin)). After a
`fresh` start, whose header hvloader clears first, such a boot leaves no copy at all. A lost boot without a marker of
its own stopped that early, hung, or left no log that survived, as when hv ran without the region, hvloader couldn't
keep it in place, or the machine encrypts its memory
([persistent log region](architecture/crash-diagnostics.md#the-persistent-log-region)):
section 11 shows a watchdog reset, or else the driver's flags (above), and without either the runner leaves the
cause unknown.

When the plan names a new run, the runner first moves the previous run's boot directories to
`runs\<previous run>\boot\` (`runs\<previous run>-2\`, `-3`... if a finished archive has that name), all but the
current boot's, which becomes `boot\0000`, and then starts a new state. Until that state is written, the archive is
`runs\<name>.partial\`, so a reset in between leaves it partial, and the next boot resumes it rather than start
another: a run's boots never split. A boot that such a reset cut short joins the archive after its last boot.

#### A boot's directory: `HVRESULTS\boot\<seq>\`

Each boot gets a directory, named by four decimal digits from `0000`. hvloader makes it on every boot, native or hv,
before it hands over: the number after the highest directory there, or `0000`. It passes the number on as
`hv.bm.seq=<seq>`. Without that parameter, the runner makes the next directory itself.

A boot hosts at most one step attempt: the one that launched it, or, for a boot that the runner didn't launch, such
as the run's first or the default boot after a lost one, the first attempt that it begins. Once a test fails or
times out, or the step passes, the runner records it and reboots for the retry or the next step: hv with the step's
variant, with `fresh` for a `panic-then-replay` attempt, or native. Three things split an attempt across boots: a
`reboot` test, after which the attempt's next tests land in the next boot's directory; a test that asks to run
again, which runs again in the next boot's directory; and a `panic-then-replay` attempt's stop, after which its
second boot replays the stop's report. So `boot.json` names one step attempt or none, and `tests/<test>.json` holds
that attempt's only run of the test in that boot: a test that asked to run again has an `again` record in one
boot's directory, and its next run's record in the next one's.

| File | Written by | Contents |
|---|---|---|
| `boot.json` | The runner | The boot's summary (below) |
| `bootinfo.bin` | hvloader | What hv gets from the firmware and hvloader ([below](#bootinfobin)) |
| `prevlog.bin` | hvloader | The persistent log region, as hvloader found it ([below](#prevlogbin)) |
| `hvloader.log` | hvloader | Its console lines, in ASCII with LF line ends |
| `hv.log` | The runner, in the root | `hvctl log --follow` |
| `journal.txt`, `dmesg.txt` | The runner | The OS's logs of this boot, or, for a boot that came up and then ended without its runner, the next boot's runner exports them by that boot's ID |
| `boot-id` | The runner | The kernel's ID of this boot (`/proc/sys/kernel/random/boot_id`), which names its journal |
| `probe/` | The probe | The machine's record, and the predictions (below) |
| `tests/<test>.json`, `tests/<test>.log` | The runner | Each test's result, and its output |

`boot.json`:

```json
{
  "format": 1,
  "run": "lab-a-001",
  "seq": 2,
  "step": "hv-release",
  "attempt": 0,
  "stage": "hv",
  "variant": "release",
  "image": { "commit": "<40 hex digits>", "dirty": false },
  "hv": { "commit": "<40 hex digits>", "dirty": false, "profile": "release", "features": [] },
  "start": "2026-01-01T09:12:40Z",
  "end": "2026-01-01T09:19:02Z",
  "outcome": "done",
  "reason": null,
  "fresh": false,
  "written_by": "this-boot"
}
```

- `stage` is `native` or `hv`. `step` is null for a boot outside any step, and `variant` and `hv` are null on a
  native boot.
- `image` and `hv` repeat `image.json` and the variant's `build.json`, without their `format` keys.
- `start` and `end` are null where they aren't known.
- `outcome` is `done` (the boot did its part), `failed` (a test failed), `timeout` (the step's timeout ran out),
  `hv-stopped` (hv refused to start, or stopped on a fatal error, before the root came up), `hung` (the platform
  watchdog reset the machine, as the next boot's record shows), or `unknown`.
- `reason` is the first error line, or null. For a boot that hv stopped, it's the first error line of hv's fatal
  report, after the report's marker (above), such as `hv refuses to start: …`, or the marker itself when nothing
  follows it, or a refusal's own line where hv logged no marker.
- `fresh` says whether the boot's one-shot had `fresh`, so that hv started the persistent log region over.
- `written_by` is `this-boot`, or `next-boot` for a boot that never reached the runner, such as a boot of hv that
  refused to start: the next boot's runner writes it from the state and `prevlog.bin`.

`tests/<test>.json` is `{ "format": 1, "test": …, "result": …, "start": …, "end": …, "reason": … }`, whose `result`
is `passed`, `failed`, `timeout`, `skipped`, or `again` (the test asked to run again).

#### The probe's predictions: `probe/predict.json`

The probe runs hv's own refusal checks on the machine's records, and lists them in the order that hv runs them,
abridged here:

```json
{
  "format": 1,
  "checks": [
    { "id": "bootinfo", "verdict": "unknown", "stops": true, "message": null, "detail": "…" },
    { "id": "dmar-units", "verdict": "refuse", "stops": true, "message": "hv refuses to start: …", "detail": "…" },
    { "id": "x2apic", "verdict": "pass", "stops": true, "message": null, "detail": null }
  ],
  "children_on_every_cpu": true,
  "cpus_without_children": []
}
```

- `id` names the check, as the table below does.
- `verdict` is `pass`, `refuse`, or `unknown`. A check is `unknown` when the native boot's records can't decide it:
  it needs BootInfo, which only a boot of hv's record holds, as the frame table's does, or only the hardware decides
  it, as whether a unit turns firmware's invalidation queue off. `vtd-domain-pool` is also `unknown` where the
  identity domain's tables would take more than 256 MiB on the replay's host. `detail` says why.
- `stops` says whether the check's refusal stops hv. Each one does but two: after `survey-smt`'s, hv runs on with
  fewer root vCPUs, and after `acpi-root-view`'s, without a root.
- `message` is the line that hv would log, after `hv: error: `, or null where it would log nothing or where the
  records can't say which line, as `detail` says.
- `children_on_every_cpu` says whether every CPU enumerates the same IA32_SPEC_CTRL controls as the bootstrap
  processor, which hv requires of a CPU that runs children, and `cpus_without_children` lists those that don't, by
  x2APIC ID. It's null where the probe can't tell, as when it can't read a CPU's CPUID, and the list is then empty.

The checks, in hv's order:

| Id | What hv checks |
|---|---|
| `bootinfo` | BootInfo's magic and version, then its validation against the memory map and the root's command line, then the sort of the map's regions. A wrong magic or version has no message: hv stops before its log starts |
| `locks-host-bridge` | hv's lock table knows the host bridge (00:00.0) by its vendor and device IDs |
| `locks-closed` | Firmware closed every lock that the table lists for that host bridge, both the configuration-space bits and the MSRs, read on the bootstrap processor. An MSR whose RDMSR faults counts as open |
| `locks-smrr-tseg` | The bootstrap processor's SMRR is valid and covers TSEG (TSEGMB up to BGSM) |
| `acpi-tables` | hv's boot lookup: the RSDP, the root table (the XSDT, else the RSDT), and each table that it lists lie whole in the ACPI regions and sum to zero; the firmware lists a MADT and a FADT, and no second FADT, DMAR, or IVRS, nor a second MCFG beside an IVRS; and the MADT, FADT, HPET, and each WSMT parse |
| `acpi-wsmt` | The firmware vouches for its SMI handlers: it lists a WSMT, and each one that it lists has all three flags |
| `survey-smt` | CPUID leaf 0BH gives the SMT level, with bits enough for the threads that it counts in a core, and leaves 1FH and 80000026H give the same or are empty. Otherwise, only the bootstrap processor runs a root vCPU, and hv's line says whether no leaf gives the level or CPUID contradicts itself on it |
| `survey-cpus` | The MADT's enabled processors, each ID counted once, are at most as many as hv runs on |
| `survey-tsc` | CPUID, the FADT's PM timer, or the HPET gives the TSC's frequency |
| `dmar-present` | The firmware lists a DMAR |
| `dmar-table` | The DMAR parses |
| `dmar-units` | At least one unit, each on PCI segment 0, with a nonzero, 4-KByte-aligned register base that no other unit shares, and one unit with INCLUDE_PCI_ALL |
| `dmar-unit-count` | At most 1024 units, the status words that one frame holds |
| `dmar-unit-window` | Each unit's registers end inside the entry identity map |
| `dmar-own-units` | On a host bridge that hv knows, the registers that place the processor's own VT-d units show the default one, and that of each device that's there, on, and the DMAR lists each, at a base of its own. [Boot](architecture/boot.md#vt-d-first) has the rules, and what hv does where the imaging unit's is off |
| `acpi-sleep` | hv can police every sleep control that the FADT names: its PM1 control blocks are I/O ports below 64 KiB, at bit offset 0, and at least 2 bytes long, and each block's older and newer field, where both name one, give the same port; its sleep control register, if it names one, is the first or second byte of PM1a's, and the platform isn't hardware-reduced; and its SMI command port is below 64 KiB. Whether `\_S5_` is usable is no refusal, and goes in `detail` |
| `frame-table` | hv's frame table over the memory map, hv's ranges from BootInfo, the RMRRs, and the units' registers, below the physical-address limit that CPUID gives, capped at the root EPT's width |
| `x2apic` | The bootstrap processor has an x2APIC |
| `vtd-pool-reach` | The DMAR's host address width is at least 12 bits and covers the boot pool |
| `vtd-clflush` | The bootstrap processor has CLFLUSH |
| `vtd-units` | Before hv touches a unit, each one fits the identity domain: a host address width of 12 to 52 bits that covers the domain's tables, 4-level tables, the domain's page sizes, and a guest address width (MGAW) that covers the frames below the domain's bound |
| `vtd-domain-pool` | The identity domain's tables and the context tables fit in the boot pool |
| `vtd-takeover` | hv takes over each unit, from the last to the first: the unit's queue, status word, and root table lie within its host address width; it needs no write-buffer flushing, isn't in caching mode, drains, and has queued invalidation, 4-level tables, and an MGAW of 30 bits or more; its fault-recording registers lie inside its page; a change of its protected memory regions that firmware left pending completes; firmware's invalidation queue, if it's on, is fully fetched and then turns off; and the unit finishes hv's commands in time. One id covers them all, since hv checks them unit by unit |
| `root-mtrrs` | The processor has at most 16 variable MTRRs (IA32_MTRRCAP.VCNT), as many as the root has. A processor without MTRRs passes |
| `root-maxphyaddr` | The processor's MAXPHYADDR (CPUID.80000008H:EAX[7:0]) is 32 to 52 bits, as the root's MTRRs need |
| `root-ept` | The root's EPT covers the frame table, and its tables fit in the boot pool |
| `acpi-root-view` | The root's ACPI view: every table that the XSDT and the RSDT list, and the FADT's DSDT and FACS, are valid; the view and its reserved ranges fit hv's limits; the DMAR's RMRRs are page-aligned, and the IVRS's IVMD ranges end before the address space's last page; and each root vCPU's x2APIC ID is below 255. hv logs the same line for the root kernel's own problems, which no check predicts |
| `locks-smrr-cpus` | Each AP's IA32_SMRR_PHYSBASE and IA32_SMRR_PHYSMASK equal the bootstrap processor's |
| `mitigations` | No CPU is known to lack a fix against speculation that it needs. The replay sees the bootstrap processor alone, so it never passes the check, and gives hv's message only where no other CPU could change it. On AMD's CPUs, what only hv's own writes find leaves it `unknown`, or a refusal without its message. The probe reads the CPUs under Linux, with the microcode that Linux loaded, if any, where hv loads none: the stick's initramfs has none for Intel's CPUs, but AMD's for AMD's, on which the probe may pass what hv refuses |

The root's three checks run only when hv's VMX discovery accepts the processor: otherwise hv runs no root, and they
pass. A test machine's hv.toml never sets the development-only overrides: with `unsafe_unlocked_platform`, hv only
warns about the locks' checks, about a CPU feature that firmware left on and that writes memory by itself, about SMI
handlers that the firmware doesn't vouch for, about an open switch for the chipset's SMIs, and about an AMD IOMMU's
capability block that doesn't lock; with `unsafe_vtd_without_catch_all`, it needs no catch-all unit, and only warns
about a DMAR that leaves out one of the processor's own units; and with `unsafe_missing_microcode`, it only warns of
what the CPUs lack. hv's other stops depend on hv.toml and on what its boot pool has left, rather than on the machine,
and have no id: the deposit pool's and the partition table's refusals, and the boot pool's running out for VT-d, hv's
page tables, the CPUs' stacks, or the APs' trampoline. Nor has the refusal of a processor that would stay outside hv
([boot](architecture/boot.md#every-processor-runs-hv)): only hv's boot shows whether each CPU comes online, in VMX
operation or with SVM on. Nor has the refusal of an open switch for the chipset's SMIs
([boot](architecture/boot.md#vt-d-first)): only a write shows whether the firmware locked it, and the probe doesn't
make one. And the refusal of a CPU feature that writes memory by itself has none, since Linux, under which the probe
runs, may have turned one on itself.

The probe predicts which CPUs run root vCPUs with SMT off, as on every stick that xtask builds: it reads no `hv.toml`,
and none there sets `smt`. `survey-cpus`' count of root vCPUs, in its `detail`, and `acpi-root-view` go by that. An
edit or an update can put an `hv.toml` that sets `smt` on a stick. Where CPUID gives the SMT level, hv then runs a root
vCPU on every CPU that it lists, so the count isn't hv's, and hv may refuse the root's view over a sibling's x2APIC ID
where the probe predicts a pass.

The report compares the checks with hv's log in order, up to the first refusal that stopped hv, since hv runs no
check after it. It compares each boot of hv with the last probe before it, and with none if that probe's
`predict.json` doesn't read. A predicted refusal that hv didn't log is a mismatch, and so is a stop other than the
predicted one. A predicted refusal without a message matches a boot of hv that stopped there: with no line, or with a
line that no other check names. Where a line in the log marks records that it may lack, where hv overwrote them
before anything read them, or atop a log of which the report reads only the end, a missing refusal that doesn't stop
hv may be among them, and the report lists its check as unseen instead. A stop where the probe predicted none, or a
`the root kernel can't boot` line that no check predicts, shows as unpredicted: it may come from a check that the
probe couldn't decide or got wrong, or from a stop that no check names, such as a test variant's panic. A predicted
`bootinfo` refusal matches only a boot of hv that stopped before its persistent log started, which leaves the next
boot's copy of the region as it found it, since hv checks BootInfo before that log starts. hv's log names CPUs by
hv's own index, and gives each one's x2APIC ID at boot, which the report matches the predictions' IDs with.

The report runs the replay (`hv-bm-replay`) itself, over each boot's `bootinfo.bin`. A check that the probe leaves to
the replay takes the verdict of the replay of the probe's own boot, where that decides it. A native boot's record
shows no BootInfo, so no override of `hv.toml`'s either: there, the replay refuses what an override would let hv run
past. The report also compares each boot of hv's log with the replay of that boot's own record, which shows the
overrides, by the same rules, and counts its mismatches apart. A record that doesn't read is a problem, and isn't
replayed, and so is one whose memory reaches past 1 TiB, since the replay sizes its frame table by the highest RAM
address.

The probe's other records are raw dumps and summaries: the CPUs, the platform's locks, VT-d, the ACPI tables, the
memory maps, the devices, the firmware, and the watchdog.

#### `bootinfo.bin`

hvloader's record of what hv gets at hand-over, so that a host can replay hv's boot checks on it. It starts with the
8 bytes `HVBMREC1`, followed by sections, each a `u32` tag, a `u32` length, and that many bytes, with no padding.
Each tag appears at most once, and a reader skips tags that it doesn't know. A section with tag 0 and length 0 ends
the record once it holds every section that hvloader meant to write. A record without it was cut short, hvloader
couldn't write one of its sections, or it couldn't tell whether the machine has a DMAR: only its whole sections
count, and a section that it lacks says nothing about the machine.

Sections 5, 6, 9, 11, 12 and 13 hold readings: 16-byte records of a register's space and its index there (`u32` each),
and its value (`u64`).

| Space | Registers | Index |
|---|---|---|
| 1 | The host bridge's configuration space (00:00.0), through the legacy configuration ports | A doubleword's offset |
| 2 | The MSRs | The MSR's number |
| 3 | The platform watchdog's I/O registers | The offset from TCOBASE |
| 4 | The chipset's 32-bit registers in its root complex's register block, RCBA | The offset in the block |
| 5 | The configuration space of bus 0's other functions, through the same ports | The function's device in bits 15:11, its function in bits 10:8, and a doubleword's offset in bits 7:0 |
| 6 | The 64-bit registers in the window that the host bridge's MCHBAR places | The offset in the window |

| Tag | Section | Contents |
|---|---|---|
| 1 | BootInfo | Its physical address (`u64`), then the BootInfo that hvloader hands hv, byte for byte: its `size` bytes, magic and version included |
| 2 | UEFI memory map | The descriptor size and version (`u32` each), then the descriptors, as GetMemoryMap returned them for ExitBootServices: the map that BootInfo describes |
| 3 | DMAR | The DMAR table, as hv finds it: the first that the XSDT lists, or the RSDT without an XSDT; no section without one, or when that lookup fails, which hvloader logs, and which ends the record without the end marker, so that readers take the DMAR and VT-d's sections as unknown |
| 4 | CPUID | 24-byte records from the bootstrap processor: leaf, subleaf, EAX, EBX, ECX, and EDX (`u32` each). Leaves 0 and 80000000H come first, and give the last leaf of each range; then each leaf and subleaf that hv reads at boot, where its leaf is no later than its range's last (1, 7 with subleaves 0 to 2, 15H, 16H, 0DH with subleaves 0 to 62, 80000001H, 80000007H, 80000008H, and 80000021H); then the topology's walks, as hv's root policy walks them: leaves 0BH's and 1FH's subleaves, and AMD's 80000026H's where the extended range reaches it and its subleaf 0 counts logical processors, each up to the first whose level type is 0 |
| 5 | VMX | Readings of every MSR that hv's VMX discovery reads, under the same conditions: the VMX capabilities, IA32_ARCH_CAPABILITIES, and IA32_TME_ACTIVATE. The root's EPT, and so the frame table's limit, depends on all of them. hvloader reads only MSRs that the processor enumerates, since a faulting read would stop it, so an MSR that it didn't read has no record, and the replay takes it as 0, as hv's discovery does |
| 6 | Platform locks | Readings of what hv's lock check reads: the host bridge's 64 configuration doublewords (00h to FCh), its IDs at offset 0 included; IA32_MTRRCAP where CPUID reports MTRRs; IA32_SMRR_PHYSBASE and IA32_SMRR_PHYSMASK where MTRRCAP reports SMRR, except on the processors whose SMRR is elsewhere or absent (family 6's models 0FH, 17H, 1CH, 26H, 27H, 35H, and 36H, as EDK II lists them); and MSR_BIOS_DONE where hv's table knows the host bridge and CPUID.01H:ECX[31] reports no hypervisor, which might report a known host bridge without it. As in section 5, hvloader reads only MSRs that exist, since it can't survive a fault before ExitBootServices, where hv's own reads can: a missing reading means that its condition doesn't hold, never a fault. Under the two exceptions, hv still reads what hvloader leaves out, so the record can't tell what hv found there, and the replay's verdict is unknown where its check reaches one of those MSRs. On a known host bridge without SMRR, hv's read of the SMRR MSRs faults, which its check takes as unlocked. The replay computes the verdict from them with hv's own check, for the build of hv that it runs against |
| 7 | Root command line | The bytes that BootInfo's root command line names, with their terminating NUL |
| 8 | VT-d at hand-over | 72-byte records, one per DRHD, read (never written) right before ExitBootServices: the register base, CAP, and ECAP (`u64` each); VER, GSTS, and PMEN (`u32` each), and a reserved `u32` of 0; RTADDR (`u64`); PLMBASE and PLMLIMIT (`u32`); and PHMBASE and PHMLIMIT (`u64`), which hvloader reads only where CAP reports protected-memory regions, and which are 0 otherwise. Neither VT-d section is there where the record can't tell the units: if the DMAR's lookup failed, the DMAR doesn't parse, or hv refuses a unit's register base (0, or not 4-KiB aligned), at which hvloader reads nothing |
| 9 | MTRRs | Readings of MSRs (space 2) only: IA32_MTRRCAP, IA32_MTRR_DEF_TYPE, the fixed-range MTRRs where MTRRCAP reports them, and the variable-range pairs that MTRRCAP counts, all only where CPUID reports MTRRs; MTRRCAP alone where it counts more than the 16 variable ranges that hv takes, since hv then refuses to start |
| 10 | VT-d queues | 32-byte records, one per DRHD: the register base, then IQH, IQT, and IQA (`u64` each), read where ECAP reports queued invalidation, and 0 otherwise |
| 11 | Watchdog | Readings of the platform watchdog's (the TCO's) registers as hvloader finds them, before it clears their status bits and arms the timer: TCO1_STS (04h), TCO2_STS (06h), and TCO1_CNT (08h) in space 3, and GCS (3410h) in space 4, the root complex's register block; no section without a TCO that hvloader finds. TCO2_STS's SECOND_TO_STS set means that the timer ran out a second time since something last cleared the bit, which resets the machine unless GCS's NO_REBOOT is set: firmware may leave the timer running with NO_REBOOT set, which sets the bit without a reset. So a reader can take the bit for the previous boot's watchdog reset only where this section's GCS has NO_REBOOT clear, and where the previous boot's section 12, if it has one, shows its timer armed |
| 12 | Watchdog, armed | Readings of the TCO as hvloader left it once it armed the timer, or tried to, right before hand-over: TCO1_CNT (08h) and TCO_TMR (12h) in space 3, and GCS (3410h) in space 4. A boot that hvloader hands over has TCO1_CNT's TMR_HLT and GCS's NO_REBOOT clear, and TCO_TMR's low ten bits at the 2 to 1023 ticks that hvloader programmed and read back. hvloader writes the record before it arms the timer too, so a record with the end marker but without this section is of a boot that never got past arming it, or whose second write failed, which its `hvloader.log` may not tell: hvloader saves the log before it writes the record, and again only where it powers the machine off, as when arming fails, so a boot that goes on shows a failed write on the console only; no section without a TCO that hvloader finds |

| 13 | VT-d's own units | Readings of the registers that place the processor's own VT-d units, which hv compares the DMAR with, where hv's table knows the host bridge and its MCHBAR is on, and empty otherwise. In space 6: VTDPVC0BAR (5410h) and GFXVTBAR (5400h). In space 5: the IDs of the graphics (00:02.0) and of the imaging unit (00:05.0), and, where they're there, the graphics' own copy of its unit's base (C8h and CCh) and IPUVTDBAR (F0h and F4h), with the place that Intel's firmware code has for the latter, 7880h in space 6. On the 11th generation, also the IDs of the Thunderbolt ports (00:07.0 to 00:07.3), and the registers that place their units, 7888h to 78A0h in space 6. hv reads neither the graphics' copy nor 7880h: they show whether the sources agree |

A native boot writes sections 2 to 6 and 8 to 13, and a boot of hv writes them all. hv's link address and image
size come from the build of hv that the replay runs against. Section 2 is the map that hv gets, and section 1's
BootInfo locates it: writing the record may change the map, as the firmware's file system allocates, so hvloader
reads the map again after each write, and writes the record again while the descriptors changed, three times at
most once it has armed the watchdog, after the write before. A write that moves only the map's key, as when the file
system frees what it allocated, leaves the record as it is, and ExitBootServices takes the new key. If the
descriptors still changed after the last write, the record shows the map before it, which hvloader logs on the
console; if the firmware changes the map before ExitBootServices, ExitBootServices fails once, and hvloader retries
with a new map, which neither section shows.
`cargo xtask qemu` fails a boot of hv whose map has another count of descriptors than hv's `BootInfo` line
reports. On a native boot, section 2 is the map as
hvloader read it right before writing the record, after loading the kernel: it lists the map's own buffer, which
hvloader frees before it starts the kernel, and not what the record's write allocates. The kernel's EFI stub reads
its own map when it exits boot services.

#### `prevlog.bin`

A copy of the [persistent log region](architecture/crash-diagnostics.md) as hvloader found it on this boot: its
32-byte header, its 64 KiB ring of hv's log text, and the ring's 8-byte count of bytes written, 65,576 bytes in all.
hvloader writes it only if the header checks out as hv checks it (its magic, version, size, and checksum). While the
count is below the ring's size, the copy has zeros for the ring's bytes past the count, which no boot of hv wrote,
and which may hold what the memory held before; the region itself stays as it is.

The report checks the header too, decodes the ring's text by hv's rule (only printable ASCII and line breaks pass),
and writes it as `prevlog.txt`. If hv wrote more than the ring holds, a line atop the text marks how many bytes hv
overwrote, as `hvctl log` marks them, in place of the line that they cut. A copy holds the log of the boot of hv
before it, unless that boot stopped before it took the region over and so left the previous log in place. The report
tells the two apart by comparing each copy with the copy before it, count and text, and by `boot.json`'s `fresh`.
After a `fresh` start, the region's count starts again at 0, so a log can repeat an earlier log's count and even its
text, and it's still new.

#### The bundle

At the end of a run, the runner packs it into `HVRESULTS\bundles\<run>.tar.gz`, a gzip-compressed tar archive, with
`<run>.sha256` beside it in `sha256sum`'s format:

```text
<run>/
  plan.toml           the plan, as run
  manifest.toml       the self-update's manifest, if the run came from one (below)
  manifest.toml.sig   its signature
  state.json          the final state
  boot/<seq>/         each boot's directory
```

With `upload = "https"`, `HVRESULTS\upload.conf` holds one line: a directory URL with its query, write-only and
expiring, such as a storage container's shared-access URL. It never goes into a repository. The runner puts
`<run>.tar.gz`, then `<run>.sha256`, each to that URL with `/<file>` appended to its path, the query unchanged, and
the header `x-ms-blob-type: BlockBlob`, which Azure Blob Storage requires. It retries for 5 minutes, gives each
file 30 minutes in all, and counts a file as put only when the server answers 2xx, so a redirect, which it never
follows, is a failure. The bundle stays on the stick either way. A run that ends because its state doesn't parse
uploads too.

A raw bundle carries the machine's serial numbers, so it stays outside every repository, and the report on it goes
only to private storage ([machine record](#machine-record)).

#### Self-update: `HVRESULTS\update.conf` and the manifest

Off by default: only a stick built with an update key updates itself, and nobody makes that key until the owner
settles who holds it. Such a stick fetches its next iteration's builds of hv and plan from a URL, instead of being
written again, and each manifest that it applies is one iteration that the owner approved ([rule 1](#safety-rules)).

`cargo xtask image usb --update-key <file.pub>` takes one OpenSSH `ssh-ed25519` public key, and writes it into the
root filesystem, never the ESP, as `/etc/hv/bm/allowed_signers`:

```text
hv-bm-update namespaces="hv-bm-update" ssh-ed25519 AAAA…
```

`HVRESULTS\update.conf` holds one line, as `upload.conf` does: a directory URL with an optional query. It never
goes into a repository or a bundle. The directory holds `manifest.toml` and its signature, `manifest.toml.sig`:

```toml
format = 1
run = "lab-a-002"                  # the plan's run, new to the stick

[[file]]
path = "EFI/hv/v/release/hv.elf"   # a variant's file, or "plan.toml" for HVRESULTS's plan
sha256 = "<64 hex digits>"
size = 1234567
```

The key's holder signs the manifest, and the runner checks the signature against the stick's key:

```sh
ssh-keygen -Y sign -n hv-bm-update -f <key> manifest.toml
ssh-keygen -Y verify -f /etc/hv/bm/allowed_signers -I hv-bm-update -n hv-bm-update -s manifest.toml.sig < manifest.toml
```

An update changes only hv's variants and the plan. hvloader, `\EFI\hv\hv.toml` with its `[ladder]` and the root's
command line, the root's kernel and initramfs, and the root filesystem need a new stick, so the native boot never
runs an updated file. A stick built with an update key has `[ladder] default = "native"`, which
`cargo xtask image usb` enforces, so that every wake reaches the updater. On a native boot, before it reads the plan,
the runner first finishes an interrupted update (below). Then, only once the plan's run has ended, that is, when the
state names the plan's run and has ended, it fetches the manifest and its signature, at most 64 KiB and 4 KiB, limits
that it enforces as it receives them, before it parses or checks either, and checks them. A fresh stick runs its
default plan first. An update is due only when the manifest's run is new to the stick: it isn't the plan's run, the
state's, or one under `runs\` (`<name>.partial` counting as `<name>`, without regard to case, as FAT compares names).
So the stick never runs an iteration twice, and never replaces a run that it hasn't started.

- `run` follows the names' rule, and the manifest lists `plan.toml`, whose `run` is the manifest's.
- Each `path` is `plan.toml`, or `EFI/hv/v/<variant>/<file>`, where `<variant>` follows the names' rule and `<file>`
  is `hv.elf`, `hv.toml`, or `build.json`. No two paths name the same file when compared without regard to case,
  as FAT compares them, and the runner refuses a target that the stick holds as a directory.
- The manifest lists all three files of every variant that the plan names, changed or not, so that the image and
  the manifest name everything that the run boots. The runner checks each one: the files that it keeps on the
  stick, and those that it fetches.
- The runner refuses a manifest whose `hv.toml` files set any `unsafe_` key, since a test machine never sets them,
  or boot anything but their own variant's `hv.elf` and the stick's kernel and initramfs, which no update changes:
  each one's `[hv].image` is `\EFI\hv\v\<variant>\hv.elf`, its `[root].kernel` is `\EFI\hv\vmlinuz`, and its
  `[root].initrd` is `\EFI\hv\initramfs.img`. So the hashes name everything that the run's boots of hv load. Each
  one's `[root].cmdline` also has `hv.bm.stage=hv` and `hv.bm.variant=<variant>`, without which the runner wouldn't
  start in the variant's boots, and no double quote, which could hide them in another parameter's value. hv must
  take it too: no `--` token and no NUL, and room for hv's own parameters in the kernel's 2047 bytes.
- The runner checks that the stick has room. It then fetches each file that differs from the stick's to
  `<path>.tmp`, from the directory's URL with `/<path>` appended to its path and the query unchanged, and the
  manifest and its signature to `HVRESULTS\manifest.toml.tmp` and `HVRESULTS\manifest.toml.sig.tmp`. It stops a
  download that goes past `size`, retries for 5 minutes, as the upload does, and checks each file's size and SHA-256.
- Once every file checks out, the runner commits: it writes `HVRESULTS\update.commit`, which names the run. It then
  renames each `.tmp` file into place, the plan last, and deletes the marker. Each stage reaches both volumes before
  the next begins, the files and their directories flushed: the staged files before the marker, the marker before
  the first rename, every other rename before the plan's, and the plan's before the marker's deletion. The run then
  starts in the same boot, since no file that the native boot runs has changed.
- On every native boot, before it reads the plan, the runner finishes an interrupted update. If `update.commit` is
  there, it renames the `.tmp` files left into place, the plan last, in the same stages, since each of them checked
  out before the commit, and then deletes the marker. If it isn't, it deletes the `.tmp` files that an interrupted
  download left. Until the plan names the new run, no boot runs a changed variant.
- A failure before the commit changes nothing, and goes in the boot's `boot.json` as its `reason`. The old plan,
  which has ended, stays, so the machine powers off.

Two of the plan's keys wake the machine again after the run's power-off, so that it looks for the next update.
Both are off by default, and the runner honors them only on a stick with an update key. Once the plan parses, it arms
them right before any power-off, after the upload, even when an error ends the run, with `ethtool -s <nic> wol g` on
each wired NIC and `rtcwake -m no`. A wake that it can't arm doesn't stop the power-off:

| Key | Meaning |
|---|---|
| `wake_on_lan` | `true` to leave Wake-on-LAN armed for a magic packet on every wired NIC |
| `rtc_wake_minutes` | Powers the machine on again after this many minutes, through the RTC |

Each wake is a native boot, which makes a boot directory. So hvloader's `max_boots` ends the wakes that find no new
run. A new run archives the boot directories, and each one is an iteration that the owner approved, with its own
limits.

### Reports

`cargo xtask bare-metal report <bundle>` reads a bundle, packed or unpacked, and writes `report.md` and
`facts.json`. A packed bundle keeps its name, `<run>.tar.gz`, and unpacks only if its gzip stream ends whole and it
matches the `.sha256` beside it, when there's one; only the run's own files and directories unpack, under names that
Windows and Linux both take as plain files', no two of them differing only in case, at most 65,536 of them and 64 GiB
in all, with the host's own permissions. Of each file, the report reads at most 4 MiB of a plan or a JSON record,
1 MiB of a `bootinfo.bin`, and the last 16 MiB of a log: a plan past its limit stops the report, and any other file
past its limit is a problem, but for a journal's or a test's log, whose last lines are all that the report shows.
The report holds:

- each step's result, with its boots, its time, and its first error;
- for a run that came from a self-update, its manifest's SHA-256, which the owner's approval names;
- for each boot of hv, its log, from the next boot's copy of the persistent log region or else `hv.log`, and what
  stopped hv, which it finds as the runner finds `boot.json`'s `reason`, by hv's fatal-report marker;
- the probe's predicted refusals against those that hv logged, with each mismatch first, since it's a bug in one or
  the other, and each boot of hv's log against the replay of its own `bootinfo.bin`;
- for each boot of a step that failed, timed out, or hung, its earlier attempts' included, the last 30 lines of hv's
  log, of the journal, and of the output of each test that didn't pass. A test that left its output but no result, as
  when a reset stopped it, shows as `no result`, and a test whose result is `again`, which asked the runner to reboot
  and run it again, is listed apart, as a test that went on: the next boot's run of it decides. For a boot of hv that
  stopped on a check's refusal, which the predictions find by hv's stop line, the report adds the facts that the
  check reads, from the records of the last probe before it: the host bridge's and the lock registers
  (`hostbridge.json` and `locks.json`) for the locks' checks, `dmar.json` for the DMAR's (and `hostbridge.json` for
  `dmar-own-units`, whose registers `hv-bm-replay` prints from the boot's `bootinfo.bin`), the parts of `acpi.json`
  that the ACPI tables' checks read (`acpi-*` and `survey-cpus`), and `cpu.json` for `mitigations`. A stop that names
  no check that the predictions know gets a note instead. For a boot that hung, or whose end nothing explained
  (`unknown`), the report adds the platform watchdog's evidence: how the boot's hvloader armed the TCO
  ([section 12](#bootinfobin)), how the next boot's hvloader found it (section 11), and whether the watchdog reset the
  machine, as the runner reads those records;
- the machine's record, from the last probe's records: the CPUs, the firmware, `IA32_FEATURE_CONTROL`, the IOMMU,
  the host bridge, the watchdog, and the drivers of the display, storage, USB, and network devices, for the
  [table above](#machine-record), whose other items, such as the serial console, no probe records.

A run that ended because its plan didn't parse (`bad-plan`) keeps that plan as evidence. The report reads a plan with
the runner's own parser, and for such a run names the run as its state does, shows why the runner refused the plan,
and lists no steps, but it still reports the boots. A state that didn't parse stays as the `state.json.bad` of the
boot that found it, which the report names.

The report keeps model-level identifiers, which debugging needs, and drops serial numbers, UUIDs, asset tags, MAC
addresses, and devices' serial-number capabilities, so it stays in private storage. A fixture or test made from a
bundle replaces the machine's IDs with made-up ones before it's committed ([machine record](#machine-record),
[testing](testing.md#fixtures)).

## Platform hazards

- **Hybrid CPUs:** P- and E-cores report different CPUID data, so child CPUID must be normalized, and the RFDS
  mitigation matters on the E-cores.
- **Firmware quirks:** RMRRs (for example for the integrated GPU), and devices that keep doing DMA after
  ExitBootServices.
- **Peer-to-peer DMA:** hv's VT-d identity domain maps nothing above the end of the memory that the platform
  describes (the highest among the first 4 GiB, RAM, hv's regions, and the RMRRs), so DMA to device memory above it,
  such as another device's high 64-bit BAR, faults, as under Linux's identity domain. The unit records the fault,
  and hv logs it at the end of boot, and at run time whenever the root asks for stats or reads hv's log. Record such
  a fault as a finding.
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
