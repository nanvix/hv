//! The boot protocol: how hvloader hands the machine over to hv.
//!
//! hvloader loads hv and the root partition's payloads, collects the platform information below,
//! exits UEFI boot services, and enters hv on the bootstrap processor with a [`BootInfo`] record.
//!
//! # Entry state
//! - 64-bit mode at CPL 0, with `RFLAGS.IF = 0` and `RFLAGS.DF = 0`, at the entry point of hv's
//!   ELF image.
//! - `RDI` holds the physical address of the [`BootInfo`]. `RSP` is the top of
//!   [`EntryState::stack`] minus 8 and points at a zero return address, as if hv's entry point had
//!   been called. The other general-purpose registers are undefined.
//! - `CR3` points at the initial page tables ([`EntryState::page_tables`]), with 4-level paging:
//!   - `[0, EntryState::identity_end)` is identity-mapped, read-write and executable, with 2 MiB
//!     pages, but for the gigabytes past the first 4 that hold neither memory nor the framebuffer:
//!     a 1 GiB page may map each of those;
//!   - hv's image is mapped at its link addresses with 4 KiB pages, writable only where its ELF
//!     segment is;
//!   - every mapping is supervisor-only. The 1 GiB pages use PAT entry 3, and exist only where the
//!     firmware left it UC. All others use entry 0 (write-back unless the firmware changed it), so
//!     that the MTRRs decide their memory types.
//! - The rest of `CR0`, `CR4`, and `EFER`, and `GDTR`, `IDTR`, and the segment registers, are as the
//!   firmware left them. The firmware's GDT and IDT live in boot-services memory, so hv installs its
//!   own before it reuses that memory or takes an exception.
//!
//! # Layout
//! - Every structure is `repr(C)`, with explicit padding and a compile-time size check. Reserved
//!   fields are zero, apart from [`MemoryDescriptor::reserved`], the firmware's padding.
//! - Addresses are physical, and a [`PhysRange`] with a size of zero is absent.
//! - [`BOOT_INFO_VERSION`] changes whenever a layout or a meaning changes. hv rejects a record whose
//!   magic or version it doesn't know.

/// [`BootInfo::magic`]: `"hvbootin"` in little-endian byte order.
pub const BOOT_INFO_MAGIC: u64 = u64::from_le_bytes(*b"hvbootin");

/// [`BootInfo::version`] of the layout in this module.
pub const BOOT_INFO_VERSION: u32 = 6;

/// The UEFI page size: the unit of memory-map descriptors and of hvloader's allocations.
pub const PAGE_SIZE: u64 = 4096;

/// [`HvMemory::partitions`] unless `hv.toml` sets it: the most partitions that hv hosts, the
/// root's included.
pub const DEFAULT_PARTITIONS: u32 = 256;

/// The most partitions that hv can host, the root's included: as many as hv's frame table can name
/// as frame owners.
pub const MAX_PARTITIONS: u32 = 0x4000;

/// The bytes of the boot pool that hv sets aside for each partition that it can host: the slots
/// of the partition's VPs in the directory that DispatchVp reads without a lock, about 84 KiB, each
/// with the lock of a stage B VP's APIC side, whether or not the partition is a stage B one; the VP
/// port's entries for them, 32 KiB (256 entries of 128 bytes); and the partition's state in the EPT
/// invalidation protocol, the partition table, and the VP port.
pub const PARTITION_BYTES: u64 = 120 << 10;

/// The bytes of the boot pool that hv sets aside for the hv-ctl device: its ECAM range, a
/// 1-MiB-aligned MiB, and its register window, an 8-KiB-aligned 8 KiB, with what their alignment
/// may waste of the pool (docs/architecture/hv-ctl.md).
pub const HVCTL_BYTES: u64 = (2 << 20) + (16 << 10);

/// The size of [`HvMemory::persistent_log`], in pages: a header and a log ring of 64 KiB.
pub const PERSISTENT_LOG_PAGES: u64 = 17;

/// [`Console::panic_seconds`] unless `hv.toml` sets it.
pub const DEFAULT_PANIC_SECONDS: u16 = 30;

/// The record that hvloader hands to hv.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BootInfo {
    /// [`BOOT_INFO_MAGIC`].
    pub magic: u64,
    /// [`BOOT_INFO_VERSION`].
    pub version: u32,
    /// `size_of::<BootInfo>()`.
    pub size: u32,
    /// hv's console settings.
    pub console: Console,
    /// The firmware's memory map at ExitBootServices.
    pub memory_map: MemoryMap,
    /// Firmware tables from the UEFI configuration table.
    pub firmware: FirmwareTables,
    /// The GOP framebuffer.
    pub framebuffer: Framebuffer,
    /// Memory that hvloader reserved for hv.
    pub hv: HvMemory,
    /// The address space and stack at hv's entry.
    pub entry: EntryState,
    /// The root partition's payloads.
    pub root: RootPayloads,
    /// Development-only settings that weaken hv's protections.
    pub unsafe_settings: UnsafeSettings,
    /// Settings that choose how hv runs.
    pub settings: Settings,
}

/// A physical memory range, `[base, base + size)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PhysRange {
    pub base: u64,
    pub size: u64,
}

/// hv's console settings, from `hv.toml`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Console {
    /// The I/O port base of the 16550-compatible UART that hv logs to, or 0 for none.
    pub serial_port: u16,
    /// How long hv shows its panic screen before it resets the platform, in seconds; 0 resets at
    /// once (`panic_seconds` in `hv.toml`).
    pub panic_seconds: u16,
    /// The most verbose level that hv logs.
    pub log_level: LogLevel,
}

/// A log level, numbered like the `log` crate's levels.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LogLevel(pub u32);

impl LogLevel {
    pub const ERROR: Self = Self(1);
    pub const WARN: Self = Self(2);
    pub const INFO: Self = Self(3);
    pub const DEBUG: Self = Self(4);
    pub const TRACE: Self = Self(5);
}

/// The UEFI memory map, in the firmware's format: `size / descriptor_size` descriptors, each
/// `descriptor_size` bytes long and starting with a [`MemoryDescriptor`].
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MemoryMap {
    /// The first descriptor, 8-byte aligned.
    pub base: u64,
    /// The size of the map in bytes.
    pub size: u64,
    /// The distance between descriptors: at least `size_of::<MemoryDescriptor>()`.
    pub descriptor_size: u32,
    /// The descriptor format: [`MemoryDescriptor::VERSION`].
    pub descriptor_version: u32,
}

/// UEFI's `EFI_MEMORY_DESCRIPTOR`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryDescriptor {
    /// What the range holds.
    pub memory_type: MemoryType,
    /// The padding that C adds before `physical_start`. UEFI leaves its contents unspecified, so
    /// readers ignore it.
    pub reserved: u32,
    /// The first byte of the range, page aligned.
    pub physical_start: u64,
    /// Unused: nobody calls `SetVirtualAddressMap`.
    pub virtual_start: u64,
    /// The size of the range, in pages of [`PAGE_SIZE`] bytes.
    pub number_of_pages: u64,
    /// `EFI_MEMORY_*` capability and attribute bits.
    pub attribute: u64,
}

impl MemoryDescriptor {
    /// The descriptor format of this layout, `EFI_MEMORY_DESCRIPTOR_VERSION`.
    pub const VERSION: u32 = 1;
}

/// UEFI's `EFI_MEMORY_TYPE`; the names follow the specification's.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MemoryType(pub u32);

impl MemoryType {
    pub const RESERVED: Self = Self(0);
    pub const LOADER_CODE: Self = Self(1);
    pub const LOADER_DATA: Self = Self(2);
    pub const BOOT_SERVICES_CODE: Self = Self(3);
    pub const BOOT_SERVICES_DATA: Self = Self(4);
    pub const RUNTIME_SERVICES_CODE: Self = Self(5);
    pub const RUNTIME_SERVICES_DATA: Self = Self(6);
    pub const CONVENTIONAL: Self = Self(7);
    pub const UNUSABLE: Self = Self(8);
    pub const ACPI_RECLAIM: Self = Self(9);
    pub const ACPI_NVS: Self = Self(10);
    pub const MMIO: Self = Self(11);
    pub const MMIO_PORT_SPACE: Self = Self(12);
    pub const PAL_CODE: Self = Self(13);
    pub const PERSISTENT: Self = Self(14);
    pub const UNACCEPTED: Self = Self(15);
}

/// Firmware tables from the UEFI configuration table; each address is 0 if the firmware has no
/// such table.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FirmwareTables {
    /// The ACPI RSDP, revision 2 or later (`EFI_ACPI_20_TABLE_GUID`).
    pub acpi_rsdp: u64,
    /// The SMBIOS 2.x entry point, `_SM_` (`SMBIOS_TABLE_GUID`).
    pub smbios: u64,
    /// The SMBIOS 3.x entry point, `_SM3_` (`SMBIOS3_TABLE_GUID`).
    pub smbios3: u64,
}

/// The GOP framebuffer, in the mode that the firmware left active.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Framebuffer {
    /// The linear framebuffer; absent without a GOP or in a mode without one.
    pub memory: PhysRange,
    /// The visible width, in pixels.
    pub width: u32,
    /// The visible height, in pixels.
    pub height: u32,
    /// The distance between scan lines, in pixels.
    pub stride: u32,
    /// The layout of the 32-bit pixels.
    pub format: PixelFormat,
    /// With [`PixelFormat::BITMASK`]: the pixel bits of each color and of the reserved part.
    pub red_mask: u32,
    pub green_mask: u32,
    pub blue_mask: u32,
    pub reserved_mask: u32,
}

/// UEFI's `EFI_GRAPHICS_PIXEL_FORMAT` for a framebuffer of 32-bit pixels.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PixelFormat(pub u32);

impl PixelFormat {
    /// Bytes red, green, blue, reserved.
    pub const RGB: Self = Self(0);
    /// Bytes blue, green, red, reserved.
    pub const BGR: Self = Self(1);
    /// As [`Framebuffer`]'s masks say.
    pub const BITMASK: Self = Self(2);
}

/// Memory that hvloader reserved for hv, which hv keeps for good and the root never gets, and how
/// much the root may give hv later. Every range is page aligned.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HvMemory {
    /// hv's image: its ELF segments, physically contiguous and at the same offsets from each other
    /// as in the virtual address space.
    pub image: PhysRange,
    /// The boot-time memory pool: `reserve_mib` in `hv.toml`, [`PARTITION_BYTES`] for each
    /// partition, and [`HVCTL_BYTES`]. hvloader places it below 4 GiB where it fits.
    pub pool: PhysRange,
    /// Two pages below 1 MiB for starting the APs. The first holds the startup trampoline, whose
    /// SIPI vector is `base >> 12`. The second is for the PML4 that hv fills in and that the APs
    /// start on: the trampoline loads CR3 in 32-bit mode, so the PML4 must be below 4 GiB, and it
    /// maps the trampoline and hv's image. Its lower-level tables can be anywhere.
    pub ap_trampoline: PhysRange,
    /// The most memory, in bytes, that the root may deposit into hv's pool for hv's metadata
    /// (`deposit_mib` in `hv.toml`), or 0 for hv's default: 1/64 of the root's RAM.
    pub deposit_limit: u64,
    /// The most partitions that hv hosts, the root's included (`partitions` in `hv.toml`), from 1
    /// to [`MAX_PARTITIONS`]. `pool` includes [`PARTITION_BYTES`] for each.
    pub partitions: u32,
    /// Zero.
    pub reserved: u32,
    /// The persistent log region: [`PERSISTENT_LOG_PAGES`] pages that keep hv's log across a warm
    /// reboot, which hvloader allocates at the same address on every boot and never clears; empty
    /// if hvloader can't claim them.
    pub persistent_log: PhysRange,
}

impl HvMemory {
    /// The most partitions that hv hosts: [`HvMemory::partitions`], within 1 and
    /// [`MAX_PARTITIONS`].
    pub fn partition_cap(&self) -> u32 {
        self.partitions.clamp(1, MAX_PARTITIONS)
    }
}

/// The address space and stack at hv's entry. Their frames stay in use until hv runs on its own
/// page tables and stacks; every range is page aligned.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EntryState {
    /// The initial page tables; `CR3` points at the first page, the PML4.
    pub page_tables: PhysRange,
    /// The end of the identity map, a multiple of 2 MiB.
    pub identity_end: u64,
    /// The virtual address that [`HvMemory::image`] starts at: hv's lowest link address.
    pub image_virt: u64,
    /// The boot stack, at least 64 KiB.
    pub stack: PhysRange,
}

/// The root partition's payloads, as read from the boot volume. Each range starts on a page
/// boundary, and its size is the exact length of the data.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RootPayloads {
    /// The kernel: a bzImage.
    pub kernel: PhysRange,
    /// The initramfs; absent if `hv.toml` names none.
    pub initrd: PhysRange,
    /// The kernel command line, followed by a NUL byte that the size excludes.
    pub cmdline: PhysRange,
}

/// Settings from `hv.toml` that weaken hv's protections, so that hv starts on development
/// platforms that lack what it requires, such as QEMU. Every flag is clear by default. Never set
/// one on a machine whose devices or firmware aren't trusted.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UnsafeSettings {
    /// The flags that `hv.toml` set, from the constants below; the other bits are zero.
    pub flags: u32,
    /// Zero.
    pub reserved: u32,
}

impl UnsafeSettings {
    /// `unsafe_vtd_without_catch_all` in `hv.toml`: hv starts even if no VT-d unit has
    /// INCLUDE_PCI_ALL set. Then a device that no unit's device scope lists, such as one added
    /// later, does DMA without translation and can reach any memory, hv's included. QEMU's
    /// intel-iommu lists its devices explicitly. hv also starts where the DMAR leaves out one of
    /// the processor's own units whose device is there, such as the graphics', where one of these
    /// is off, or where hv can't tell where they are. Then the DMA of the devices behind such a unit
    /// may go untranslated.
    pub const VTD_WITHOUT_CATCH_ALL: u32 = 1 << 0;
    /// `unsafe_unlocked_platform` in `hv.toml`: hv starts even if it can't tell that firmware
    /// closed the platform's lock bits, on a host bridge whose locks it doesn't know or with a lock
    /// left open. Then the root may remap memory around hv, or write SMM code, which runs above
    /// hv. QEMU's q35 has none of these locks. hv also starts where the firmware doesn't vouch for
    /// its SMI handlers, through which the root may then reach hv's memory: OVMF's WSMT, if it has
    /// one, lacks a flag. It starts where firmware left on a CPU feature that writes memory by
    /// itself, wherever firmware told it to. Or where the firmware left the chipset's switch for
    /// SMIs open, as OVMF does if it was built without SMM: the root may then have a handler change
    /// hv's registers. And it takes an AMD IOMMU whose capability block doesn't lock, with Enable
    /// clear after hv writes it, as on QEMU's AMD IOMMU.
    pub const UNLOCKED_PLATFORM: u32 = 1 << 1;
    /// `unsafe_missing_microcode` in `hv.toml`: hv starts even on a CPU that's known to lack a fix
    /// against a speculation vulnerability that affects it, most of which only microcode brings.
    /// Then a child may read hv's memory, or another partition's, through the CPU's side channels.
    /// Outer hypervisors hide some of the fixes from a nested hv, as on CI's hosted runners.
    pub const MISSING_MICROCODE: u32 = 1 << 2;
}

/// Settings from `hv.toml` that choose how hv runs. Every flag is clear by default.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Settings {
    /// The flags that `hv.toml` set, from the constants below; the other bits are zero.
    pub flags: u32,
    /// Zero.
    pub reserved: u32,
}

impl Settings {
    /// `smt` in `hv.toml`: every hardware thread runs a root vCPU, the SMT siblings included,
    /// instead of one thread per core while hv parks the others, where CPUID gives the SMT level.
    /// Isolation between the partitions that a core's threads run then rests on the root's core
    /// scheduling.
    pub const SMT: u32 = 1 << 0;
}

const _: () = {
    assert!(size_of::<PhysRange>() == 16);
    assert!(size_of::<Console>() == 8);
    assert!(size_of::<MemoryMap>() == 24);
    assert!(size_of::<MemoryDescriptor>() == 40);
    assert!(size_of::<FirmwareTables>() == 24);
    assert!(size_of::<Framebuffer>() == 48);
    assert!(size_of::<HvMemory>() == 80);
    assert!(size_of::<EntryState>() == 48);
    assert!(size_of::<RootPayloads>() == 48);
    assert!(size_of::<UnsafeSettings>() == 8);
    assert!(size_of::<Settings>() == 8);
    assert!(size_of::<BootInfo>() == 312);
    assert!(align_of::<BootInfo>() == 8);
};
