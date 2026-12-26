//! `bootinfo.bin` (docs/bare-metal.md): hvloader's record of what hv gets from the firmware and from
//! hvloader, written to the boot's directory right before the hand-over, so that a host can replay
//! hv's boot checks on it. It ends with the end marker once it holds every section that hvloader
//! means to write, which leaves out only what the machine lacks, such as a TCO that hvloader knows.

use core::arch::x86_64::{__cpuid_count, CpuidResult};
use core::slice;

use hv_abi::boot::{BootInfo, MemoryDescriptor, MemoryType, PAGE_SIZE};
use hv_acpi::dmar::{Dmar, RemappingStructure};
use hv_acpi::root_view::{self, AcpiMemory};
use hv_acpi::rsdp::Rsdp;
use hv_acpi::{Error, dmar};
use hv_bm_format::bootinfo::{
    Cpuid, MemoryMap, Payload, Reading, Rejected, Tag, VtdQueue, VtdUnit, Writer,
};
use hv_boot::locks;
use hv_boot::locks::units::{HOST_BRIDGE, MCHBAR, WINDOW_BASE};
use hv_intrinsics::msr;
use hvloader_core::record;
use uefi::boot;
use uefi::mem::memory_map::MemoryMap as _;

use crate::console::println;
use crate::error::Context;
use crate::memory::Pages;
use crate::results::Results;
use crate::{pci, platform};

/// The room in a record's buffer for what isn't the memory map or the command line.
const ROOM: usize = 64 << 10;

/// The highest XSAVE component, whose subleaf of leaf 0Dh is the last that hv reads (hv's
/// `world::MAX_COMPONENT`).
const MAX_COMPONENT: u32 = 62;

/// A VT-d unit's registers, by their offsets from its register base (VT-d specification, §11.4).
const VER: u64 = 0x00;
const CAP: u64 = 0x08;
const ECAP: u64 = 0x10;
const GSTS: u64 = 0x1c;
const RTADDR: u64 = 0x20;
const PMEN: u64 = 0x64;
const PLMBASE: u64 = 0x68;
const PLMLIMIT: u64 = 0x6c;
const PHMBASE: u64 = 0x70;
const PHMLIMIT: u64 = 0x78;
const IQH: u64 = 0x80;
const IQT: u64 = 0x88;
const IQA: u64 = 0x90;

/// CAP's PLMR and PHMR, the protected low- and high-memory regions, and ECAP's QI, queued
/// invalidation.
const CAP_PLMR: u64 = 1 << 5;
const CAP_PHMR: u64 = 1 << 6;
const ECAP_QI: u64 = 1 << 1;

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
    let regions = Regions(map);
    let dmar = dmar(&regions, rsdp).inspect_err(|error| {
        println!("hvloader: bootinfo.bin has no DMAR: the firmware's ACPI tables: {error:?}");
    });
    if let Ok(Some(table)) = dmar {
        full |= writer.section(Tag::DMAR, |p| p.put(table)).is_err();
    }
    full |= writer.section(Tag::CPUID, cpuid).is_err();
    full |= writer.section(Tag::VMX, vmx).is_err();
    full |= writer.section(Tag::LOCKS, platform_locks).is_err();
    full |= writer.section(Tag::VTD_BASES, vtd_bases).is_err();
    // The units, where the record can tell them: none without a DMAR, and unknown if the lookup
    // failed, the DMAR doesn't parse, or hv refuses a unit's register base, which leaves their
    // sections out.
    let units = match dmar {
        Ok(None) => Some(None),
        Ok(Some(table)) => Dmar::parse(table)
            .ok()
            .filter(|&dmar| takes(dmar))
            .map(Some),
        Err(_) => None,
    };
    if let Some(dmar) = units {
        full |= writer
            .section(Tag::VTD, |p| vtd_units(p, drhds(dmar)))
            .is_err();
        full |= (writer.section(Tag::VTD_QUEUES, |p| vtd_queues(p, drhds(dmar)))).is_err();
    }
    full |= writer.section(Tag::MTRRS, mtrrs).is_err();
    // The watchdog as hvloader found it, and as it left it once it armed it, or tried to.
    if let Some(found) = results.watchdog.found() {
        let section = writer.section(Tag::WATCHDOG, |p| found.iter().try_for_each(|r| p.entry(r)));
        full |= section.is_err();
    }
    if let Some(armed) = results.watchdog.armed() {
        let section = writer.section(Tag::WATCHDOG_ARMED, |p| {
            armed.iter().try_for_each(|r| p.entry(r))
        });
        full |= section.is_err();
    }
    if let Some(hv) = hv {
        full |= (writer.section(Tag::CMDLINE, |p| p.put(hv.cmdline))).is_err();
    }
    if full {
        println!("hvloader: bootinfo.bin lacks the sections that its buffer has no room for");
    }
    // A record that can't tell whether the machine has a DMAR ends without the end marker, so that
    // readers take the DMAR and VT-d's sections as unknown, not as absent.
    let record = if dmar.is_err() {
        writer.unfinished()
    } else {
        writer.finish()
    };
    if let Err(error) = results.write("bootinfo.bin", record) {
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

/// CPUID's basic `leaf`, subleaf 0, or zeros where leaf 0 says that the processor lacks it: a
/// processor answers a basic leaf past its last with the last one's values, which would read as
/// features.
fn basic(leaf: u32) -> CpuidResult {
    if __cpuid_count(0, 0).eax >= leaf {
        __cpuid_count(leaf, 0)
    } else {
        CpuidResult {
            eax: 0,
            ebx: 0,
            ecx: 0,
            edx: 0,
        }
    }
}

/// What CPUID's basic leaves 1 and 7 report of this processor, where it decides which MSRs the
/// record reads.
fn cpu() -> record::Cpu {
    let (leaf1, leaf7) = (basic(1), basic(7));
    record::Cpu {
        version: leaf1.eax,
        ecx: leaf1.ecx,
        edx: leaf1.edx,
        ecx7: leaf7.ecx,
        edx7: leaf7.edx,
    }
}

/// Puts in `payload` a reading of each MSR that hv-vmx's capability discovery reads
/// (`hv_vmx::cpu::read_raw`), where the processor has it (`hvloader_core::record::vmx_msrs`).
fn vmx(payload: &mut Payload<'_, '_>) -> Result<(), Rejected> {
    record::vmx_msrs(&cpu(), |index| {
        // SAFETY: `vmx_msrs` reads each MSR only where CPUID or another capability MSR enumerates
        // it, as `read_raw` does, and capability MSRs read without side effects.
        unsafe { read_msr(payload, index) }
    })
}

/// Puts in `payload` readings of what hv's lock check reads (hv's `locks::check`): the host
/// bridge's 64 configuration doublewords, its IDs at offset 0 among them, and the MSRs that
/// `hvloader_core::record::lock_msrs` reads. hv reads the MSRs so that it survives their faults,
/// which hvloader can't before ExitBootServices, so `lock_msrs` leaves out SMRR's MSRs on the
/// processors whose SMRR is elsewhere or absent, and MSR_BIOS_DONE under a hypervisor, which may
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
    record::lock_msrs(&cpu(), config(0), |index| {
        // SAFETY: `lock_msrs` reads each MSR only where it's enumerated: IA32_MTRRCAP by
        // CPUID.01H:EDX[12], SMRR's MSRs by IA32_MTRRCAP[11] on the processors that have them
        // there, and MSR_BIOS_DONE by the host bridges of hv-boot's table, whose families have it,
        // outside a hypervisor. Reading them has no side effect.
        unsafe { read_msr(payload, index) }
    })
}

/// Puts in `payload` readings of the registers that place the processor's own VT-d units, which hv
/// compares the DMAR with (hv's `vtd::check_units`), on a host bridge that hv knows
/// (`hvloader_core::record::vtd_bases`).
fn vtd_bases(payload: &mut Payload<'_, '_>) -> Result<(), Rejected> {
    let mchbar = u64::from(config(MCHBAR)) | u64::from(config(MCHBAR + 4)) << 32;
    record::vtd_bases(config, |space, index| {
        let value = if space == Reading::CONFIG {
            pci::read(locks::config_address((index >> 8) as u8, index as u8)).into()
        } else {
            // SAFETY: `vtd_bases` reads the window only where the host bridge is one of hv-boot's
            // table and MCHBAR has it on: 128 KiB of registers, which the firmware's identity map
            // covers as it covers the units'. `index` is a multiple of 8 in it, from a base that's
            // a multiple of the window's size, and reading a register there changes nothing.
            unsafe { register(mchbar & WINDOW_BASE, index.into()) }
        };
        payload.entry(&Reading {
            space,
            index,
            value,
        })?;
        Ok(value)
    })
}

/// Puts in `payload` readings of the MTRRs, where CPUID reports them: IA32_MTRRCAP, then those that
/// it reports (`hvloader_core::record::mtrr_msrs`).
fn mtrrs(payload: &mut Payload<'_, '_>) -> Result<(), Rejected> {
    record::mtrr_msrs(&cpu(), |index| {
        // SAFETY: CPUID.01H:EDX[12] enumerates IA32_MTRRCAP and IA32_MTRR_DEF_TYPE, and
        // IA32_MTRRCAP the fixed and variable ranges, as `mtrr_msrs` reads them. Reading MTRRs has
        // no side effect.
        unsafe { read_msr(payload, index) }
    })
}

/// Reads MSR `index` into `payload`, and returns its value.
///
/// # Safety
///
/// The processor has the MSR, which reads without side effects: hvloader runs on the firmware's
/// exception handlers, which wouldn't survive the fault of a RDMSR of another.
unsafe fn read_msr(payload: &mut Payload<'_, '_>, index: u32) -> Result<u64, Rejected> {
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
    pci::read(locks::config_address(HOST_BRIDGE, offset))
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

/// The register bases of `dmar`'s hardware units, if there's a DMAR, in the order that it lists
/// them.
fn drhds(dmar: Option<Dmar<'_>>) -> impl Iterator<Item = u64> + '_ {
    (dmar.into_iter().flat_map(|dmar| dmar.structures())).filter_map(|structure| match structure {
        RemappingStructure::Drhd(drhd) => Some(drhd.register_base),
        _ => None,
    })
}

/// Whether hv takes the register base of each of `dmar`'s units, as hv-iommu's `drhd` checks it:
/// nonzero and 4-KiB aligned, as hvloader's reads of the units' registers need too. A DMAR parses
/// with any bases, so hvloader logs a refusal.
fn takes(dmar: Dmar<'_>) -> bool {
    let takes = drhds(Some(dmar)).all(|base| base != 0 && base & 0xfff == 0);
    if !takes {
        println!("hvloader: bootinfo.bin has no VT-d units: hv refuses a unit's register base");
    }
    takes
}

/// Puts in `payload` the registers of the units at `bases`, read right before the hand-over: as
/// the firmware left them, which hv takes them over from. The protected-memory regions' registers
/// are read where CAP reports them, and are 0 otherwise.
fn vtd_units(
    payload: &mut Payload<'_, '_>,
    bases: impl Iterator<Item = u64>,
) -> Result<(), Rejected> {
    for base in bases {
        // SAFETY: `base` is a unit's, from the DMAR, which `takes` found nonzero and page-aligned,
        // and each offset one of its registers, which PLMR and PHMR enumerate for the
        // protected-memory regions'.
        let unit = unsafe {
            let cap = register(base, CAP);
            let (low, high) = (cap & CAP_PLMR != 0, cap & CAP_PHMR != 0);
            VtdUnit {
                base,
                cap,
                ecap: register(base, ECAP),
                ver: register(base, VER),
                gsts: register(base, GSTS),
                pmen: register(base, PMEN),
                reserved: 0,
                rtaddr: register(base, RTADDR),
                plmbase: if low { register(base, PLMBASE) } else { 0 },
                plmlimit: if low { register(base, PLMLIMIT) } else { 0 },
                phmbase: if high { register(base, PHMBASE) } else { 0 },
                phmlimit: if high { register(base, PHMLIMIT) } else { 0 },
            }
        };
        payload.entry(&unit)?;
    }
    Ok(())
}

/// Puts in `payload` the invalidation queues of the units at `bases`, as the firmware left them,
/// where ECAP reports queued invalidation, and 0s otherwise.
fn vtd_queues(
    payload: &mut Payload<'_, '_>,
    bases: impl Iterator<Item = u64>,
) -> Result<(), Rejected> {
    for base in bases {
        // SAFETY: as in `vtd_units`; ECAP's QI enumerates the queue's registers.
        let queue = unsafe {
            if register::<u64>(base, ECAP) & ECAP_QI != 0 {
                VtdQueue {
                    base,
                    iqh: register(base, IQH),
                    iqt: register(base, IQT),
                    iqa: register(base, IQA),
                }
            } else {
                VtdQueue {
                    base,
                    ..VtdQueue::default()
                }
            }
        };
        payload.entry(&queue)?;
    }
    Ok(())
}

/// The register at `offset` from `base`, a VT-d unit's register base or MCHBAR's window's.
///
/// # Safety
///
/// `base` is page-aligned, and a unit's nonzero register base or the window's, which the firmware's
/// identity map covers as it covers the rest of the address space, and `offset` that of one of the
/// registers there, which reads change nothing on.
unsafe fn register<T>(base: u64, offset: u64) -> T {
    // SAFETY: the caller's; the registers are aligned to their sizes, from a page-aligned base.
    unsafe { ((base + offset) as *const T).read_volatile() }
}
