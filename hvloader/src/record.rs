//! `bootinfo.bin` (docs/bare-metal.md): hvloader's record of what hv gets from the firmware and from
//! hvloader, written to the boot's directory right before the hand-over, so that a host can replay
//! hv's boot checks on it. hvloader doesn't write every section yet, so its records end without the
//! end marker: readers then take a section that one lacks as unknown, not as the machine's lack of
//! it.

use core::arch::x86_64::__cpuid_count;
use core::slice;

use hv_abi::boot::{BootInfo, MemoryDescriptor, MemoryType, PAGE_SIZE};
use hv_acpi::root_view::{self, AcpiMemory};
use hv_acpi::rsdp::Rsdp;
use hv_acpi::{Error, dmar};
use hv_bm_format::bootinfo::{Cpuid, MemoryMap, Payload, Reading, Rejected, Tag, Writer};
use hv_boot::locks::table::MSR_BIOS_DONE;
use hv_boot::locks::{self, CONFIG_ADDRESS, CONFIG_DATA, IA32_SMRR_PHYSBASE, IA32_SMRR_PHYSMASK};
use hv_intrinsics::{msr, port};
use hvloader_core::record::smrr_elsewhere;
use uefi::boot::{self, Tpl};
use uefi::mem::memory_map::MemoryMap as _;

use crate::console::println;
use crate::error::Context;
use crate::memory::Pages;
use crate::platform;
use crate::results::Results;

/// The room in a record's buffer for what isn't the memory map or the command line.
const ROOM: usize = 64 << 10;

/// The highest XSAVE component, whose subleaf of leaf 0Dh is the last that hv reads (hv's
/// `world::MAX_COMPONENT`).
const MAX_COMPONENT: u32 = 62;

/// CPUID.01H:ECX's VMX and hypervisor-present bits, and EDX's MTRR.
const CPUID_VMX: u32 = 1 << 5;
const CPUID_HYPERVISOR: u32 = 1 << 31;
const CPUID_MTRR: u32 = 1 << 12;

/// The MSRs that hv-vmx's capability discovery reads besides the VMX capability MSRs.
const IA32_ARCH_CAPABILITIES: u32 = 0x10a;
const IA32_TME_ACTIVATE: u32 = 0x982;

/// The MTRRs (hv-partition's `root::mtrr`): IA32_MTRRCAP, with its count of variable ranges, and
/// its bits for the fixed ranges and SMRR; IA32_MTRR_DEF_TYPE; IA32_MTRR_PHYSBASE0, where the
/// variable ranges' pairs start; and the fixed ranges.
const MTRRCAP: u32 = 0xfe;
const CAP_VCNT: u64 = 0xff;
const CAP_FIX: u64 = 1 << 8;
const CAP_SMRR: u64 = 1 << 11;
const DEF_TYPE: u32 = 0x2ff;
const PHYSBASE0: u32 = 0x200;
const FIXED: [u32; 11] = [
    0x250, 0x258, 0x259, 0x268, 0x269, 0x26a, 0x26b, 0x26c, 0x26d, 0x26e, 0x26f,
];

/// The size of a buffer for a record with a memory map of `map` bytes and a command line of
/// `cmdline` bytes.
pub fn size(map: usize, cmdline: usize) -> u64 {
    (ROOM + map + cmdline) as u64
}

/// What a boot of hv adds to its record: the BootInfo record that hv gets, at its physical address,
/// and the root's command line that it locates, with its NUL.
pub struct Hv<'a> {
    pub address: u64,
    pub info: &'a BootInfo,
    pub cmdline: &'a [u8],
}

/// Writes `bootinfo.bin` to the boot's directory, through `buffer`: the memory map `map`, the DMAR
/// that the RSDP at `rsdp` leads to, the CPUID leaves that hv reads, and, on a boot of hv, `hv`'s
/// sections. It logs the sections that it leaves out, and a file that it can't write; the boot goes
/// on.
pub fn write(
    results: &mut Results,
    buffer: &mut [u8],
    map: &MemoryMap<'_>,
    rsdp: u64,
    hv: Option<&Hv<'_>>,
) {
    let Ok(mut writer) = Writer::new(buffer) else {
        println!("hvloader: no room for bootinfo.bin");
        return;
    };
    let mut full = false;
    if let Some(hv) = hv {
        full |= writer.boot_info(hv.address, hv.info).is_err();
    }
    full |= writer.memory_map(map).is_err();
    match dmar(&Regions(map), rsdp) {
        Ok(Some(table)) => full |= writer.section(Tag::DMAR, |p| p.put(table)).is_err(),
        Ok(None) => {}
        Err(error) => {
            println!("hvloader: bootinfo.bin has no DMAR: the firmware's ACPI tables: {error:?}");
        }
    }
    full |= writer.section(Tag::CPUID, cpuid).is_err();
    full |= writer.section(Tag::VMX, vmx).is_err();
    full |= writer.section(Tag::LOCKS, platform_locks).is_err();
    full |= writer.section(Tag::MTRRS, mtrrs).is_err();
    if let Some(hv) = hv {
        full |= (writer.section(Tag::CMDLINE, |p| p.put(hv.cmdline))).is_err();
    }
    if full {
        println!("hvloader: bootinfo.bin lacks the sections that its buffer has no room for");
    }
    if let Err(error) = results.write("bootinfo.bin", writer.unfinished()) {
        println!("hvloader: {error}");
    }
}

/// Writes `bootinfo.bin` for a native boot, whose kernel exits boot services itself: the memory map
/// as hvloader reads it here, after loading the kernel and right before writing the record. It
/// lists the map's own buffer, which this frees before the kernel starts, and not what the
/// record's write allocates, so it's a snapshot, not the kernel's map (docs/bare-metal.md).
pub fn write_native(results: &mut Results) {
    let written = boot::memory_map(boot::MemoryType::LOADER_DATA)
        .context("reading the memory map")
        .and_then(|map| {
            let meta = map.meta();
            let mut buffer = Pages::allocate(size(meta.map_size, 0))?;
            let map = MemoryMap {
                descriptor_size: meta.desc_size as u32,
                descriptor_version: meta.desc_version,
                descriptors: &map.buffer()[..meta.map_size],
            };
            let rsdp = platform::firmware_tables().acpi_rsdp;
            write(results, buffer.as_mut_slice(), &map, rsdp, None);
            Ok(())
        });
    if let Err(error) = written {
        println!("hvloader: bootinfo.bin: {error}");
    }
}

/// Puts the bootstrap processor's CPUID results in `payload`, for each leaf and subleaf that hv
/// reads at boot whose leaf is at most its range's maximum. Leaves 0 and 80000000H, which give the
/// maximums, come first. Then come hv-vmx's discovery, the mitigations' enumeration, the TSC's
/// frequency, and the leaves that the children's CPUID support starts from (hv's
/// `world::HOST_LEAVES`), every subleaf of leaf 0Dh among them. The topology's walks come last, as
/// hv's root policy walks them: leaves 0Bh and 1Fh, and AMD's 8000_0026h where its subleaf 0
/// reports logical processors, each up to its first level of type 0.
fn cpuid(payload: &mut Payload<'_, '_>) -> Result<(), Rejected> {
    const EXT_TOPOLOGY: u32 = 0x8000_0026;
    let mut put = |leaf, subleaf| {
        let r = __cpuid_count(leaf, subleaf);
        let entry = Cpuid {
            leaf,
            subleaf,
            eax: r.eax,
            ebx: r.ebx,
            ecx: r.ecx,
            edx: r.edx,
        };
        payload.entry(&entry).map(|()| entry)
    };
    let max = put(0, 0)?.eax;
    let max_extended = put(0x8000_0000, 0)?.eax;
    let basic = [(1, 0), (7, 0), (7, 1), (7, 2), (0x15, 0), (0x16, 0)].into_iter();
    let components = (0..=MAX_COMPONENT).map(|subleaf| (0xd, subleaf));
    for (leaf, subleaf) in basic.chain(components) {
        if leaf <= max {
            put(leaf, subleaf)?;
        }
    }
    for leaf in [0x8000_0001, 0x8000_0007, 0x8000_0008, 0x8000_0021] {
        if leaf <= max_extended {
            put(leaf, 0)?;
        }
    }
    for (leaf, last) in [(0xb, max), (0x1f, max), (EXT_TOPOLOGY, max_extended)] {
        if leaf <= last {
            for subleaf in 0..u32::from(u8::MAX) {
                let entry = put(leaf, subleaf)?;
                // hv's root policy reads AMD's leaf only if its subleaf 0 counts processors.
                let unused = leaf == EXT_TOPOLOGY && subleaf == 0 && entry.ebx & 0xffff == 0;
                if (entry.ecx >> 8) & 0xff == 0 || unused {
                    break;
                }
            }
        }
    }
    Ok(())
}

/// Puts in `payload` a reading of each MSR that hv-vmx's capability discovery reads
/// (`hv_vmx::cpu::read_raw`), where it reads it: where CPUID or another capability MSR enumerates
/// it.
fn vmx(payload: &mut Payload<'_, '_>) -> Result<(), Rejected> {
    let vmx = __cpuid_count(1, 0).ecx & CPUID_VMX != 0;
    let leaf7 = (__cpuid_count(0, 0).eax >= 7).then(|| __cpuid_count(7, 0));
    let (leaf7_ecx, leaf7_edx) = leaf7.map_or((0, 0), |leaf| (leaf.ecx, leaf.edx));
    // SAFETY: as in read_raw, capability MSRs read without side effects, and each is read only
    // where it's enumerated: IA32_TME_ACTIVATE by CPUID.(EAX=07H,ECX=0):ECX[13];
    // IA32_ARCH_CAPABILITIES by CPUID.(EAX=07H,ECX=0):EDX[29]; MSRs 480H to 489H by
    // CPUID.01H:ECX[5]; the TRUE MSRs by IA32_VMX_BASIC[55]; IA32_VMX_PROCBASED_CTLS2 by bit 63 of
    // IA32_VMX_PROCBASED_CTLS; and IA32_VMX_EPT_VPID_CAP by bit 33 or 37 of that.
    unsafe {
        read_msr(payload, leaf7_ecx & (1 << 13) != 0, IA32_TME_ACTIVATE)?;
        read_msr(payload, leaf7_edx & (1 << 29) != 0, IA32_ARCH_CAPABILITIES)?;
        let mut basic = 0;
        let mut procbased = 0;
        for index in 0x480..=0x489 {
            let value = read_msr(payload, vmx, index)?;
            match index {
                0x480 => basic = value,
                0x482 => procbased = value,
                _ => {}
            }
        }
        for index in 0x48d..=0x490 {
            read_msr(payload, basic & (1 << 55) != 0, index)?;
        }
        let procbased2 = read_msr(payload, procbased & (1 << 63) != 0, 0x48b)?;
        read_msr(payload, procbased2 & 0x22_0000_0000 != 0, 0x48c)?;
    }
    Ok(())
}

/// Puts in `payload` readings of what hv's lock check reads (hv's `locks::check`): the host
/// bridge's 64 configuration doublewords, its IDs at offset 0 among them; IA32_MTRRCAP where CPUID
/// reports MTRRs; SMRR's MSRs where IA32_MTRRCAP reports SMRR; and MSR_BIOS_DONE where hv-boot's
/// table knows the host bridge. hv reads the MSRs so that it survives their faults, which hvloader
/// can't before ExitBootServices, so hvloader leaves out SMRR's MSRs on the processors whose SMRR
/// is elsewhere or absent ([`smrr_elsewhere`]), and MSR_BIOS_DONE under a hypervisor, which may
/// report a known host bridge without it. On a known host bridge without SMRR, hv's reads of
/// SMRR's MSRs fault, which the replay takes as hv's check does.
fn platform_locks(payload: &mut Payload<'_, '_>) -> Result<(), Rejected> {
    for offset in (0..=0xfc).step_by(4) {
        let value = u64::from(config(offset));
        let index = u32::from(offset);
        let space = Reading::HOST_BRIDGE;
        payload.entry(&Reading {
            space,
            index,
            value,
        })?;
    }
    let ids = config(0);
    let known = locks::check_known(ids as u16, (ids >> 16) as u16).is_ok();
    let leaf1 = __cpuid_count(1, 0);
    let mtrr = leaf1.edx & CPUID_MTRR != 0;
    let hypervisor = leaf1.ecx & CPUID_HYPERVISOR != 0;
    // SAFETY: each MSR is read only where it's enumerated: IA32_MTRRCAP by CPUID.01H:EDX[12], SMRR's
    // MSRs by IA32_MTRRCAP[11] on the processors that have them there, and MSR_BIOS_DONE by the
    // host bridges of hv-boot's table, whose families have it, outside a hypervisor. Reading them
    // has no side effect.
    unsafe {
        let cap = read_msr(payload, mtrr, MTRRCAP)?;
        let smrr = cap & CAP_SMRR != 0 && !smrr_elsewhere(leaf1.eax);
        read_msr(payload, smrr, IA32_SMRR_PHYSBASE)?;
        read_msr(payload, smrr, IA32_SMRR_PHYSMASK)?;
        read_msr(payload, known && !hypervisor, MSR_BIOS_DONE)?;
    }
    Ok(())
}

/// Puts in `payload` readings of the MTRRs, where CPUID reports them: IA32_MTRRCAP,
/// IA32_MTRR_DEF_TYPE, the fixed ranges where IA32_MTRRCAP reports them, and each variable range's
/// pair that it counts.
fn mtrrs(payload: &mut Payload<'_, '_>) -> Result<(), Rejected> {
    let mtrr = __cpuid_count(1, 0).edx & CPUID_MTRR != 0;
    // SAFETY: CPUID.01H:EDX[12] enumerates IA32_MTRRCAP and IA32_MTRR_DEF_TYPE, and IA32_MTRRCAP the
    // fixed and variable ranges. Reading MTRRs has no side effect.
    unsafe {
        let cap = read_msr(payload, mtrr, MTRRCAP)?;
        read_msr(payload, mtrr, DEF_TYPE)?;
        for index in FIXED {
            read_msr(payload, cap & CAP_FIX != 0, index)?;
        }
        for index in PHYSBASE0..PHYSBASE0 + 2 * (cap & CAP_VCNT) as u32 {
            read_msr(payload, true, index)?;
        }
    }
    Ok(())
}

/// Reads MSR `index` into `payload`, if `exists`, and returns its value, or 0.
///
/// # Safety
///
/// If `exists`, the processor has the MSR, which reads without side effects: hvloader runs on the
/// firmware's exception handlers, which wouldn't survive the fault of a RDMSR of another.
unsafe fn read_msr(
    payload: &mut Payload<'_, '_>,
    exists: bool,
    index: u32,
) -> Result<u64, Rejected> {
    if !exists {
        return Ok(0);
    }
    // SAFETY: the caller guarantees that the MSR exists and that reading it is harmless.
    let value = unsafe { msr::read(index) };
    payload.entry(&Reading {
        space: Reading::MSR,
        index,
        value,
    })?;
    Ok(value)
}

/// The doubleword at `offset` of the host bridge's configuration space, through the legacy
/// configuration ports, as hv's lock check reads it.
fn config(offset: u8) -> u32 {
    // SAFETY: no event's notification runs at TPL_NOTIFY, the highest level that UEFI leaves to
    // applications, so none uses the ports between the write and the read; the guard restores the
    // TPL. CONFIG_ADDRESS selects a register of the host bridge, which a read of CONFIG_DATA
    // doesn't change.
    unsafe {
        let _tpl = boot::raise_tpl(Tpl::NOTIFY);
        port::write_u32(CONFIG_ADDRESS, locks::config_address(offset));
        port::read_u32(CONFIG_DATA)
    }
}

/// The ACPI regions of a memory map, ACPI reclaim and NVS memory, where hv reads the firmware's
/// tables from (hv's `acpi::Memory`).
struct Regions<'a>(&'a MemoryMap<'a>);

impl AcpiMemory for Regions<'_> {
    fn bytes_at(&self, address: u64) -> Option<&[u8]> {
        const ACPI: [MemoryType; 2] = [MemoryType::ACPI_RECLAIM, MemoryType::ACPI_NVS];
        let stride = self.0.descriptor_size as usize;
        if address == 0 || stride < size_of::<MemoryDescriptor>() {
            return None;
        }
        let (_, end) = (self.0.descriptors.chunks_exact(stride))
            .filter_map(|bytes| {
                // SAFETY: `bytes` holds at least a descriptor, made of integers only, and
                // `read_unaligned` needs no alignment.
                let d = unsafe { bytes.as_ptr().cast::<MemoryDescriptor>().read_unaligned() };
                let end = (d.number_of_pages.checked_mul(PAGE_SIZE))
                    .and_then(|size| d.physical_start.checked_add(size))?;
                ACPI.contains(&d.memory_type)
                    .then_some((d.physical_start, end))
            })
            .find(|(start, end)| (*start..*end).contains(&address))?;
        // SAFETY: UEFI identity-maps memory, the firmware's ACPI regions don't change while
        // hvloader runs, and the bytes end where the region does. `address` isn't null.
        Some(unsafe { slice::from_raw_parts(address as *const u8, (end - address) as usize) })
    }
}

/// The DMAR, as hv finds it: the first that the root table lists, through the RSDP at `rsdp`, in
/// `regions`. `None` if the firmware lists none.
fn dmar<'m>(regions: &'m Regions<'_>, rsdp: u64) -> Result<Option<&'m [u8]>, Error> {
    let rsdp = Rsdp::parse(regions.bytes_at(rsdp).ok_or(Error::Address)?)?;
    match root_view::find(regions, &rsdp, &dmar::SIGNATURE) {
        Ok(table) => Ok(Some(table)),
        Err(Error::Missing) => Ok(None),
        Err(error) => Err(error),
    }
}
