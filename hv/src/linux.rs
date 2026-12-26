// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root kernel's loader (docs/architecture/boot.md, "Booting the root kernel"; PLAN §4.2
//! steps 4 and 5): hv boots the bzImage that hvloader loaded as the root through hv-boot's
//! verified Linux boot protocol, and the bootstrap processor's root vCPU starts at its 64-bit
//! entry point.
//!
//! [`load`] runs at boot, on the entry identity map. It narrows the memory map to the RAM that the
//! root owns in hv's frame table, places the kernel, the initrd, the boot block, and the firmware
//! block there, and copies the kernel and, if it must, the initrd. Then it writes the root's ACPI
//! view and hv's EFI tables into the firmware block, and the boot parameters, the command line,
//! and the kernel's page tables and GDT into the boot block. The e820 map reserves the RMRRs, the
//! IVMDs' ranges, the view, and the EFI tables, and leaves the hv-ctl device's register window out.
//! The blocks' sizes depend on the map, which placing the firmware block changes, so hv sizes them
//! for the longest map that the reserved ranges and the window can make.

use alloc::vec;
use alloc::vec::Vec;
use core::{fmt, mem, ptr, slice};

use hv_abi::boot::{BootInfo, PAGE_SIZE, PhysRange};
use hv_acpi::lookup;
use hv_acpi::root_view;
use hv_acpi::root_view::reserved::{self, Reserved, ReservedKind};
use hv_boot::linux::block::{self, Root};
use hv_boot::linux::e820::{self, Kind, Region};
use hv_boot::linux::efi::{self, Tables};
use hv_boot::linux::entry::Entry;
use hv_boot::linux::layout::{self, Loaded};
use hv_boot::linux::place::Span;
use hv_boot::linux::{NoRoot, header, memmap, overlay};
use hv_boot::regions::Region as MapRegion;
use hv_mm::table::{FrameTable, Owner};
use hv_partition::root::cr::{actual_cr0, actual_cr4};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Reg, Segment};

use crate::hvctl::{self, WINDOW_BYTES};
use crate::log::{error, info};
use crate::percpu::{self, Role};
use crate::{acpi, memory};

/// RSI, which points at the boot parameters, by its number.
const RSI: u8 = 6;

/// The fewest bytes that an RMRR takes in the DMAR: its fixed part.
const RMRR_LEN: usize = 24;

/// The fewest bytes that an IVMD takes in the IVRS (Table 112).
const IVMD_LEN: usize = 32;

/// Why hv can't boot the root kernel.
enum Error {
    /// The kernel isn't a bzImage that hv boots.
    Kernel(header::Error),
    /// The firmware's ACPI tables give the root no view.
    Acpi(hv_acpi::Error),
    /// The e820 map could be longer than an EFI memory map that Linux maps early.
    Map(usize),
    /// The boot pool can't spare the storage for overlaying the reserved ranges on the map: room
    /// for this many entries, twice.
    Memory(usize),
    /// The root's RAM has no room for an object.
    Layout(layout::Error),
    /// The boot block can't be written: hv refuses the command line.
    Block(block::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Kernel(error) => write!(f, "it isn't a bzImage that hv boots: {error:?}"),
            Self::Acpi(error) => write!(f, "{}", root_view::Refusal(*error)),
            Self::Map(entries) => write!(f, "its e820 map could have {entries} entries"),
            Self::Memory(entries) => write!(
                f,
                "the boot pool can't spare two maps of {entries} entries for its e820 map"
            ),
            Self::Layout(object) => write!(f, "the root's RAM has no room for: {object:?}"),
            Self::Block(error) => write!(f, "the boot block: {error:?}"),
        }
    }
}

/// Loads the root kernel of `boot` into the RAM that the frame `table` gives the root out of the
/// memory map's `regions`, and returns the state in which the bootstrap processor's root vCPU
/// starts it. Returns `None`, with the reason logged, if hv can't boot it: then hv runs no root.
/// `hvctl` holds the hv-ctl device's frames, if hv presents it, whose register window the e820
/// map leaves out.
///
/// It runs on the entry identity map, which covers RAM and the ACPI tables, after validation has
/// checked that the kernel, the initrd, and the command line lie in RAM outside hv's memory, and
/// before anything runs in the root.
pub fn load(
    boot: &BootInfo,
    regions: &[MapRegion],
    table: &FrameTable,
    hvctl: Option<hvctl::Frames>,
) -> Option<Entry> {
    match prepare(boot, regions, table, hvctl) {
        Ok(entry) => Some(entry),
        Err(reason) => {
            error!("{}", NoRoot(reason));
            None
        }
    }
}

fn prepare(
    boot: &BootInfo,
    regions: &[MapRegion],
    table: &FrameTable,
    hvctl: Option<hvctl::Frames>,
) -> Result<Entry, Error> {
    let payloads = boot.root;
    // SAFETY: hvloader loaded the kernel and the command line into RAM, which the entry identity
    // map covers, and nothing changes them before the root runs.
    let (image, user) = unsafe { (bytes(payloads.kernel), bytes(payloads.cmdline)) };
    let header = header::parse(image).map_err(Error::Kernel)?;
    // The memory map, with the RAM that the root doesn't own reserved: hv's memory, and the
    // RMRRs, which the frame table keeps as firmware memory.
    let own: Vec<Span> = table
        .runs(Owner::Root, table.frames())
        .iter()
        .map(|run| Span {
            start: run.start * PAGE_SIZE,
            end: (run.start + run.pages) * PAGE_SIZE,
        })
        .collect();
    let base = e820::build(&memmap::restrict(&memmap::from_regions(regions), &own));
    let memory = acpi::Memory::new(boot);
    let rsdp = boot.firmware.acpi_rsdp;
    let found = lookup::tables(&memory, rsdp).map_err(Error::Acpi)?;
    let (dmar, ivrs) = (found.dmar, found.ivrs);
    // The device that the view describes, if hv presents it: its ECAM range lies below 4 GiB.
    let device = hvctl.filter(|_| hvctl::PRESENTED).and_then(|frames| {
        let (ecam, window) = (u32::try_from(frames.ecam).ok()?, frames.window);
        Some(root_view::Device { ecam, window })
    });
    let view_len = root_view::max_len(&memory, rsdp, device.is_some()).map_err(Error::Acpi)?;
    if view_len > u64::from(u32::MAX) {
        return Err(Error::Acpi(hv_acpi::Error::Space));
    }
    // Each range that the map reserves splits one entry into three at most: the RMRRs, at most
    // one per RMRR_LEN bytes of the DMAR, the IVMDs' ranges, at most one per IVMD_LEN bytes of the
    // IVRS, the view, and the EFI tables. The hv-ctl device's register window, which the map
    // leaves out, splits one entry into two at most.
    let ranges =
        dmar.map_or(0, <[u8]>::len) / RMRR_LEN + ivrs.map_or(0, <[u8]>::len) / IVMD_LEN + 2;
    let gap = usize::from(hvctl.is_some());
    let most = base.len() + 2 * ranges + gap;
    if most > efi::MAX_DESCRIPTORS {
        return Err(Error::Map(most));
    }
    let free: Vec<Span> = base
        .iter()
        .filter(|region| region.kind == Kind::Ram)
        .map(|region| Span {
            start: region.start,
            end: region.end,
        })
        .collect();
    let loaded = Loaded {
        kernel: span(payloads.kernel, 0),
        initrd: span(payloads.initrd, 0),
        cmdline: span(payloads.cmdline, 1),
    };
    let boot_size = block::size(header.cmdline_size, most);
    let (tables, firmware_size) = block::firmware(view_len, most);
    let layout =
        layout::plan(&header, &free, loaded, boot_size, firmware_size).map_err(Error::Layout)?;
    let code = &image[header.code_offset as usize..][..header.code_size as usize];
    // SAFETY: `plan` put the kernel's window and the initrd's copy in RAM that the root owns,
    // which the entry identity map covers, away from what hvloader loaded, and nothing else uses
    // them before the root runs; the window holds the code, and the copy the initrd.
    unsafe {
        ptr::copy_nonoverlapping(code.as_ptr(), memory::virt(layout.kernel.start), code.len());
        if layout.initrd != loaded.initrd {
            let initrd = bytes(payloads.initrd);
            ptr::copy_nonoverlapping(
                initrd.as_ptr(),
                memory::virt(layout.initrd.start),
                initrd.len(),
            );
        }
    }
    // SAFETY: as for the kernel's window, for the blocks, which overlap nothing else that `plan`
    // placed.
    let (boot_block, firmware) = unsafe { (zeroed(layout.boot), zeroed(layout.firmware)) };
    let (view_block, efi_block) = firmware.split_at_mut(tables as usize);
    // Every CPU that hv gives the root: the APs start later, so one that fails to come up stays in
    // the view without a root vCPU, and Linux gives up on it after its start-up timeout.
    let ids: Vec<u32> = percpu::cpus()
        .iter()
        .filter(|cpu| cpu.role == Role::Root)
        .map(|cpu| cpu.apic_id)
        .collect();
    let view = root_view::build(
        &memory,
        rsdp,
        &ids,
        device,
        view_block,
        layout.firmware.start,
    )
    .map_err(Error::Acpi)?;
    // hv emulates the device that the view presents, with an MSI-X entry for each processor that
    // its MADT lists (`hvctl::install`).
    match (view.hvctl, hvctl) {
        (Some(presented), Some(frames)) => {
            info!(
                "the root's ACPI view presents hv-ctl in segment {:#x}",
                presented.segment
            );
            hvctl::install(frames, ids.len());
        }
        (None, _) if device.is_some() => {
            info!("the root's ACPI view has no free segment for hv-ctl")
        }
        _ => {}
    }
    let empty = Reserved {
        start: 0,
        end: 0,
        kind: ReservedKind::Rmrr,
    };
    let mut kept = vec![empty; ranges];
    let count = reserved::reserved(dmar, ivrs, &view, &mut kept).map_err(Error::Acpi)?;
    let tables_at = layout.firmware.start + tables;
    let mut overlays: Vec<Region> = kept[..count]
        .iter()
        .map(|range| Region {
            start: range.start,
            end: range.end,
            kind: match range.kind {
                ReservedKind::Rmrr | ReservedKind::Ivmd => Kind::Reserved,
                ReservedKind::Tables => Kind::Acpi,
            },
        })
        .collect();
    overlays.push(Region {
        start: tables_at,
        end: layout.firmware.end,
        kind: Kind::Reserved,
    });
    // The overlays' storage, taken up front: each step's map has 2 entries more than the last at
    // most, and leaving the register window out 1 more, and the heap never takes back what a step
    // leaves behind.
    let room = base.len() + 2 * overlays.len() + gap;
    let (mut overlaid, mut scratch) = (Vec::new(), Vec::new());
    overlaid
        .try_reserve_exact(room)
        .and_then(|()| scratch.try_reserve_exact(room))
        .map_err(|_| Error::Memory(room))?;
    overlay::overlay_all(&base, &overlays, &mut overlaid, &mut scratch);
    // The register window is a gap in the map, which Linux leaves to hv-ctl's host bridge; the map
    // reserves the ECAM range, as it does all of hv's frames (docs/architecture/hv-ctl.md). The
    // EFI memory map mirrors this one.
    if let Some(frames) = hvctl {
        overlay::omit(
            &overlaid,
            frames.window,
            frames.window + WINDOW_BYTES,
            &mut scratch,
        );
        mem::swap(&mut overlaid, &mut scratch);
    }
    let map = e820::build(&overlaid);
    if map.len() > most {
        return Err(Error::Map(map.len()));
    }
    let systab = Tables {
        acpi_rsdp: view.rsdp,
        smbios3: boot.firmware.smbios3,
        smbios: boot.firmware.smbios,
    };
    let efi = efi::write(
        &mut efi_block[..efi::size(map.len())],
        tables_at,
        systab,
        &map,
    );
    let root = Root {
        header,
        layout,
        framebuffer: boot.framebuffer,
        acpi_rsdp: view.rsdp,
        efi,
    };
    let len = block::size(header.cmdline_size, map.len()) as usize;
    let entry = block::write(
        &mut boot_block[..len],
        layout.boot.start,
        image,
        user,
        &map,
        &root,
    )
    .map_err(Error::Block)?;
    info!(
        "root kernel at {:#x}, initrd at {:#x}, boot parameters at {:#x}, ACPI and EFI tables at \
         {:#x}: {} e820 entries",
        layout.kernel.start,
        layout.initrd.start,
        layout.boot.start,
        layout.firmware.start,
        map.len()
    );
    Ok(entry)
}

/// Starts the root vCPU of `block`, as INIT left it, in the state `entry` at the root kernel's
/// 64-bit entry point, under either backend: CR4 holds the bits that the block's backend fixes
/// (`ControlBlock::fixed`), VMXE under VMX and none under SVM. Its IA-32e mode follows EFER.LMA,
/// and LDTR and TR keep their INIT values, which the 64-bit entry checks accept.
pub fn start<B: ControlBlock>(block: &mut B, entry: &Entry) {
    let registers = [
        (Reg::Rip, entry.rip),
        (Reg::Gpr(RSI), entry.rsi),
        (Reg::Rflags, entry.rflags),
        (Reg::Cr0, actual_cr0(entry.cr0)),
        (Reg::Cr3, entry.cr3),
        (Reg::Cr4, actual_cr4(entry.cr4, B::fixed().cr4)),
        (Reg::Efer, entry.efer),
        (Reg::GdtrBase, entry.gdt_base),
        (Reg::GdtrLimit, entry.gdt_limit.into()),
    ];
    for (register, value) in registers {
        block.set_reg(register, value);
    }
    let segments = [
        (Segment::Cs, entry.code),
        (Segment::Ds, entry.data),
        (Segment::Es, entry.data),
        (Segment::Ss, entry.data),
    ];
    for (segment, value) in segments {
        block.set_reg(Reg::Selector(segment), value.selector.into());
        block.set_reg(Reg::Base(segment), value.base);
        block.set_reg(Reg::Limit(segment), value.limit.into());
        block.set_reg(Reg::Attributes(segment), value.rights.into());
    }
}

/// The bytes of `range`, plus `extra` after it, as a span.
fn span(range: PhysRange, extra: u64) -> Span {
    if range.size == 0 {
        return Span { start: 0, end: 0 };
    }
    Span {
        start: range.base,
        end: range.base + range.size + extra,
    }
}

/// The bytes of `range`: none if it's empty.
///
/// # Safety
///
/// The range is mapped RAM, and nothing changes it while the slice lives.
unsafe fn bytes<'a>(range: PhysRange) -> &'a [u8] {
    if range.size == 0 {
        return &[];
    }
    // SAFETY: the caller guarantees that the range is mapped and stays unchanged.
    unsafe { slice::from_raw_parts(memory::virt(range.base), range.size as usize) }
}

/// The bytes of `span`, zeroed.
///
/// # Safety
///
/// The span is mapped RAM that nothing else uses while the slice lives.
unsafe fn zeroed<'a>(span: Span) -> &'a mut [u8] {
    let len = (span.end - span.start) as usize;
    // SAFETY: the caller guarantees that the span is mapped and that only the slice uses it.
    unsafe {
        let start = memory::virt(span.start);
        ptr::write_bytes(start, 0, len);
        slice::from_raw_parts_mut(start, len)
    }
}
