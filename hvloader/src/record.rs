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
use hv_bm_format::bootinfo::{Cpuid, MemoryMap, Payload, Rejected, Tag, Writer};
use uefi::boot;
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
