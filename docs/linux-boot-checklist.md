# Linux boot-protocol checklist

hv boots its root kernel, `kernel-hv`, the way a 64-bit boot loader would, through the Linux x86 boot protocol
(`Documentation/arch/x86/boot.rst` and `zero-page.rst`, Linux 6.18). This checklist pins every detail of it: what hv
requires of the kernel, what it hands the kernel, `kernel-hv`'s values, and the code that checks or provides each
item. [boot.md](architecture/boot.md#the-linux-boot-protocol-contract) gives the contract's overview, and PLAN.md
§4.2 step 4 and §9.4 (`linux-direct-boot`) give the work.

> **Status:** the `hv_boot::linux` modules that this checklist names are on `main`, with Verus proofs and host
> tests. `hv/src/linux.rs`, hv's glue, does the items marked *glue* at boot
> ([boot.md](architecture/boot.md#booting-the-root-kernel)), and the `root-azurelinux` scenario boots the Azure
> Linux root disk under hv this way.

The values are those of `kernel-hv-core-6.18.64-1.1.hv1.azl4`, the same as the unpatched `.hv` build's. When
`kernel-hv` moves to a new kernel or its patches change, check the new setup header against the first table, and add
a new kernel's header to `crates/hv-boot/tests/fixtures/linux/`.

## The kernel

`linux::header::parse` refuses an image that fails any of these checks. Verus proves that it computes
`header::spec::parse`, which restates boot.rst's rules, and that every header it accepts is well formed. The tests
take each check to its limit, and they parse the headers of `kernel-hv`, of Azure Linux 4's `kernel-core`, and of
Azure Linux 3's kernel.

| Field (offset) | hv requires | `kernel-hv` |
|---|---|---|
| The image | At least `0x264` bytes, where the last field that hv reads ends | 16,525,560 bytes |
| `boot_flag` (`0x1fe`) | `0xaa55` | `0xaa55` |
| `jump` (`0x200`) | A short jump (`0xeb`), whose offset puts the header's end from `0x264` to `0x281` | The header ends at `0x26c` |
| `header` (`0x202`) | `HdrS` | `HdrS` |
| `version` (`0x206`) | 2.12 or later, the first protocol with `xloadflags` | 2.15 |
| `setup_sects` (`0x1f1`) | The image holds the boot sector and `setup_sects` sectors of setup code (0 counts as 4); the protected-mode code starts after them | 39: the code starts at `0x5000` |
| `loadflags` (`0x211`) | `LOADED_HIGH` | `LOADED_HIGH` |
| `relocatable_kernel` (`0x234`) | Nonzero | 1 |
| `xloadflags` (`0x236`) | `XLF_KERNEL_64`. hv places the kernel and the initrd above 4 GiB only with `XLF_CAN_BE_LOADED_ABOVE_4G`, and it ignores the other flags | `0x7f`: both, plus the EFI and 5-level flags |
| `kernel_alignment` (`0x230`) | A power of two from 4 KiB to 1 GiB | 2 MiB |
| `syssize` (`0x1f4`) | The protected-mode code's size in 16-byte paragraphs: nonzero, at most `init_size`, and inside the image. Only a signature may follow the code | 16,503,296 bytes, then a signature |
| `init_size` (`0x260`) | At least the code's size | 62.7 MiB (`0x3eab000`) |
| `pref_address` (`0x258`) | Any value: it's the lowest address at which hv loads the kernel | 16 MiB |
| `cmdline_size` (`0x238`) | Any value: it's the command line's limit, without its NUL | 2047 |
| `initrd_addr_max` (`0x22c`) | Any value: it's the initrd's highest address, without `XLF_CAN_BE_LOADED_ABOVE_4G` | `0x7fffffff` |

## Placement

`linux::layout::plan` puts each object at the lowest address that its constraints allow in the root's free RAM:
the e820 map's RAM, minus what hvloader loaded (the kernel image, the initrd, and the command line), which hv reads
while it builds the root's memory. Verus proves that every object lies in free RAM, meets its constraints, and
overlaps no other object. The tests move the kernel off a taken `pref_address`, and they copy an initrd that the
kernel can't reach.

| Object, in order | Constraints | Size |
|---|---|---|
| The kernel's window | Aligned to `kernel_alignment`, at or above both `pref_address` and 1 MiB, and below 4 GiB, or below 512 GiB with `XLF_CAN_BE_LOADED_ABOVE_4G` | `init_size` |
| A copy of the initrd, only if hvloader's starts below 1 MiB or ends past `initrd_addr_max` (past 512 GiB with `XLF_CAN_BE_LOADED_ABOVE_4G`) | Page-aligned, at or above 1 MiB, within the same limit | The initrd's |
| The boot block | Page-aligned, from 1 MiB to 4 GiB | `block::size` |
| The firmware block | Page-aligned, from 1 MiB to 4 GiB | `block::firmware` |

- hv copies the protected-mode code to the window's start, the load address. The address is aligned and at or above
  `pref_address`, so the kernel runs where hv loaded it, and `init_size` counts from there.
- Nothing goes below 1 MiB, which the root keeps for its real-mode trampoline and the decompressor's paging
  trampoline.
- The boot and firmware blocks stay below 4 GiB, which hv's page tables map. The kernel reads the boot parameters
  and the command line before it builds its own page tables.

## The e820 map

The root's memory map is sorted, with one entry per run of touching regions of one type. `linux::e820::build` merges
the regions, and `linux::overlay` gives a range one type over the others.

| Memory | e820 type | Source |
|---|---|---|
| RAM that the root owns, including the kernel's window, the initrd, and the boot block | RAM (1) | *glue*, from the frame table's `Root` runs (`hv_mm::table::FrameTable::runs`), through `linux::memmap::restrict` |
| hv's memory: its image, pool, AP trampoline, entry page tables, and persistent log region, plus the loader's stack, the BootInfo record, and the memory-map buffer | RESERVED (2) | *glue*: `linux::memmap::restrict` reserves the RAM outside the `Root` runs |
| The firmware's memory: ACPI reclaim, ACPI NVS, unusable, persistent, specific-purpose (`EFI_MEMORY_SP`), and everything else (MMIO, runtime services, reserved) | ACPI (3), NVS (4), UNUSABLE (5), PMEM (7), SOFT_RESERVED (`0xefffffff`), RESERVED (2), as the EFI stub maps them | *glue*, from the memory map's regions (`hv_boot::regions`), through `linux::memmap::from_regions` |
| The DMAR's RMRRs | RESERVED (2) | *glue*, from `hv_acpi::root_view::reserved`. The frame table already keeps them out of the `Root` runs |
| The root's ACPI view, at the firmware block's start | ACPI (3) | *glue*, from `root_view::reserved` |
| hv's EFI tables, the rest of the firmware block | RESERVED (2) | *glue* |

- hv's memory is reserved, not left out. Linux treats the holes in its map as free address space, and puts PCI BARs
  there.
- The boot block is RAM. Before the kernel allocates memory, it has copied the boot parameters and the command line,
  reserved the `setup_data` nodes, and left hv's page tables and GDT.
- The map has at least two entries, because Linux ignores a shorter one (`Error::Map`).
- The boot parameters hold the first 128 entries, and one `SETUP_E820_EXT` node in the boot block holds the rest
  (`e820::write_zeropage` and `e820::write_ext`).
- The root needs RAM below 1 MiB outside hv's AP trampoline: Linux allocates its real-mode trampoline there, and it
  panics without one. hv doesn't check this yet.
- The root reads the top 1 KiB of the 640 KiB of base memory, `0x9FC00` to `0xA0000`, whatever the map says:
  Linux looks for an MP table there. hvloader keeps hv's AP trampoline below `0x9F000`, so those bytes are never
  hv's, which the root's EPT doesn't map.

## The boot parameters

`linux::params::write` fills in the boot parameters (`struct boot_params`, the boot block's first 4 KiB). Every
other byte stays zero. Verus proves that the result satisfies `params::spec::valid`, which restates this table.

| Field (offset) | Value |
|---|---|
| `screen_info` (`0x000`) | `linux::screen` fills it in from BootInfo's GOP framebuffer, as the EFI stub's `gop.c` does: `VIDEO_TYPE_EFI`, the mode, the colors' positions, `VIDEO_CAPABILITY_SKIP_QUIRKS`, and, for a framebuffer above 4 GiB, `VIDEO_CAPABILITY_64BIT_BASE` with `ext_lfb_base`. It's all zeros, so there's no screen, without a framebuffer, with an unknown pixel format, or when the mode doesn't fit its 16-bit fields |
| `acpi_rsdp_addr` (`0x070`) | The root's RSDP, the ACPI view's first byte |
| `ext_ramdisk_image`, `ext_ramdisk_size`, `ext_cmd_line_ptr` (`0x0c0`, `0x0c4`, `0x0c8`) | The high 32 bits of the initrd's address and size, and of the command line's address |
| `efi_info` (`0x1c0`) | `EL64` (a 64-bit EFI boot), hv's EFI system table, 40-byte descriptors of version 1, and hv's EFI memory map and its size |
| `e820_entries` (`0x1e8`), `e820_table` (`0x2d0`) | The e820 map's first 128 entries |
| The setup header (`0x1f1` to its end) | The kernel's own bytes, except for the five loader fields below |
| `vid_mode` (`0x1fa`) | `0xffff`: the mode that the firmware left |
| `type_of_loader` (`0x210`) | `0xff`: a boot loader without an assigned ID |
| `ramdisk_image`, `ramdisk_size` (`0x218`, `0x21c`) | The initrd's address and size, or zeros without an initrd |
| `cmd_line_ptr` (`0x228`) | The command line's address |
| `setup_data` (`0x250`) | The `SETUP_E820_EXT` node, or 0 |

## The command line

`linux::cmdline::write` writes `hv.toml`'s command line, then hv's parameters, then a NUL, in the boot block. hv
refuses the line when:

- with hv's parameters, it's longer than `cmdline_size` (`TooLong`);
- it holds a NUL (`Nul`), which would end it early;
- it holds a `--` token, or a quoted one, `"--"`, which Linux's `next_arg` unquotes (`InitArgs`): Linux hands
  everything after one to init. Tokens are separated by Linux's `isspace` characters, whose Latin-1 table
  includes the no-break space, 0xa0;
- it holds an odd number of double quotes (`Quote`): Linux would read everything after the unpaired one, hv's
  parameters included, as one quoted value.

Verus proves that `write` succeeds exactly when none of these applies, and that it then writes the line, hv's
parameters, and the NUL, and leaves every other byte alone.

| hv appends | Why |
|---|---|
| `efi=noruntime` | hv's EFI system table has no runtime services. Without the parameter, Linux would call `SetVirtualAddressMap` through a null pointer |
| `nmi_watchdog=0` | hv's cross-CPU kicks are NMIs, and an NMI that the root expects can merge with one |
| `mem_sleep_default=s2idle` | hv lets the root enter no ACPI sleep state but S5 (owner decision), and ACPICA spins forever on a refused S3. Linux defaults to S3 where the FADT lacks `LOW_POWER_S0` |
| `nohibernate` | Hibernation powers off through S5, but a freshly booted hv couldn't resume its image |
| `x2apic_phys` | Physical destination mode. Without interrupt remapping, a device interrupt carries 8 destination bits, which in cluster mode reach only the CPUs with x2APIC IDs below 8. Linux picks physical mode by itself only when it detects a hypervisor that supports x2APIC without remapping |

- hv's parameters come last, so they override any earlier value of the same parameter.
- The rest is `hv.toml`'s: `root=PARTUUID=…`, from the Azure Linux image, and the consoles. The root's serial
  console must be a port other than hv's. With hv on COM1, the default, that's `console=ttyS1`.

## SMBIOS and EFI

The root has no UEFI runtime services. It finds SMBIOS as it would on a UEFI boot, through an EFI configuration
table. `linux::efi::write` writes hv's stand-ins in the firmware block, from the first page boundary after the ACPI
view.

| Table | Content |
|---|---|
| The system table (`efi_system_table_64_t`) | Signature `IBI SYST`, revision 2.10, header size `0x78`, and no CRC. Its firmware vendor is `hv`, and its `tables` field points at the configuration table. Every other field is zero: there's no console, and there are no runtime or boot services |
| The configuration table | `ACPI_20_TABLE_GUID` with the root's RSDP. `SMBIOS3_TABLE_GUID` with the firmware's `_SM3_` entry point, and `SMBIOS_TABLE_GUID` with its `_SM_` entry point, each only if BootInfo has it |
| The memory map | A mirror of the e820 map: one 40-byte descriptor of version 1 per entry, with the UEFI type and attributes that the EFI stub maps back to the entry's type: write-back for RAM, and write-back with `EFI_MEMORY_SP` for soft-reserved memory, whose type is conventional. Linux's KASLR reads it instead of the e820 map. It has at most 6,548 descriptors (`linux::efi::MAX_DESCRIPTORS`): Linux maps it with `early_memremap`, which maps at most 64 pages, and it starts `0xc8` bytes into its first page |

hv doesn't copy the SMBIOS anchor to the legacy F-segment, which depends on the chipset's PAM and ROM shadowing.

## The entry state

`linux::entry::entry` gives the state of the root's first vCPU at the kernel's 64-bit entry point, as data that
`linux::start` loads into the bootstrap processor's root vCPU before `root::run` enters it. `linux::block::write`
writes the GDT and the page tables that it points at, in the boot block, which the root's EPT maps. Verus proves the
tables' entries against `entry::spec`.

| Register | Value |
|---|---|
| RIP | The load address plus `0x200`, the 64-bit entry point |
| RSI | The boot parameters, at the boot block's start |
| RFLAGS | `0x2`: interrupts are disabled |
| CR0 | `0x80010033`: PE, MP, ET, NE, WP, and PG |
| CR3 | hv's PML4, in the boot block |
| CR4 | `0x20`: PAE, for 4-level paging |
| EFER | `0x500`: LME and LMA |
| CS | `__BOOT_CS` (`0x10`): a flat 64-bit code segment, with access rights `0xa09b` |
| DS, ES, SS | `__BOOT_DS` (`0x18`): a flat data segment, with access rights `0xc093` |
| GDTR | hv's 32-byte GDT in the boot block: two null descriptors, then `__BOOT_CS` and `__BOOT_DS` |
| The LAPIC | x2APIC mode (`root-vmx`) |

- The other general-purpose registers, FS, GS, LDTR, TR, and the IDT don't matter: the kernel loads its own GDT,
  IDT, and page tables early.
- The page tables map the first 4 GiB, which hold the boot and firmware blocks and the low memory of the kernel's
  paging trampoline, and every 1 GiB region that the kernel's window touches, with 2 MiB pages: a PML4, a page of
  page-directory pointers, and up to nine page directories. Since `init_size` is a 32-bit field, a window above
  4 GiB touches at most five regions.

## Platform requirements

- Every root CPU's x2APIC ID is below 255. In physical mode, a device interrupt addresses 8 bits of x2APIC ID, and
  `0xff` is the broadcast. `hv_acpi::root_view::build` refuses any other ID (`Error::ApicId`), and hv then runs no
  root.
- The root has RAM below 1 MiB (see the e820 map).

## Tests

`crates/hv-boot/tests/linux_boot.rs` runs the whole setup, from Azure Linux 4's real setup header, on a modeled
machine with RAM up to 9 GiB. It covers the kernel at its preferred address, the kernel moved off a taken preferred
address, a large initrd that the kernel can't reach, a fragmented map that `setup_data` chains, and the ACPI view of
a machine with many CPUs. Under WHPX, the `root-azurelinux` scenario boots `kernel-hv` with its initramfs from the
Azure Linux root disk, brings up every CPU, and mounts the root filesystem by `root=PARTUUID`, and
`vmx-root-payloads` runs the root test payloads through the same loader.
