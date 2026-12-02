// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VT-d at boot (docs/architecture/boot.md, "VT-d first"): hv finds the units in the DMAR, gives
//! each its registers, a queue frame, and a status word from hv's boot pool, and brings them up
//! with the identity domain over every frame that hv doesn't keep.

use alloc::vec::Vec;

use hv_abi::boot::BootInfo;
use hv_acpi::dmar::{Dmar, RemappingStructure};
use hv_iommu::boot::{self, Frames, Resources};
use hv_iommu::domain::Domain;
use hv_iommu::drhd::{self, Drhd};
use hv_iommu::iommu::Iommu;
use hv_iommu::mem::VtdMem;
use hv_iommu::regs::{Mmio, Status};
use hv_paging::mem::FrameAlloc;

/// The frames that each of VT-d's allocators takes from hv's pool.
const FRAMES: u64 = 256;

/// The frames below 4 GiB, which the identity domain covers.
const BOUND: u64 = 0x10_0000;

/// Hands out the frames of a range of hv's pool, in order, zeroed.
pub struct Bump {
    next: u64,
    end: u64,
}

impl FrameAlloc for Bump {
    fn alloc(&mut self) -> Option<u64> {
        if self.end - self.next < 0x1000 {
            return None;
        }
        let frame = self.next;
        self.next += 0x1000;
        // SAFETY: the frame is in hv's pool, on the entry identity map, and nothing else uses it.
        unsafe { core::ptr::write_bytes(frame as *mut u8, 0, 0x1000) };
        Some(frame)
    }

    fn release(&mut self, _frame: u64) {}
}

/// Why VT-d didn't come up.
#[derive(Debug)]
pub enum Error {
    Dmar(hv_acpi::Error),
    Drhd(drhd::Invalid),
    Pool,
    Boot(boot::Error),
}

/// Brings VT-d up on every unit that the DMAR `dmar` describes.
pub fn start(info: &BootInfo, dmar: &[u8]) -> Result<Iommu<Mmio, VtdMem, Bump>, Error> {
    let dmar = Dmar::parse(dmar).map_err(Error::Dmar)?;
    let haw = dmar.host_address_width();
    let mut units = Vec::new();
    let mut windows = Vec::new();
    for structure in dmar.structures() {
        if let RemappingStructure::Drhd(unit) = structure {
            units.push(Drhd {
                base: unit.register_base,
                segment: unit.segment,
                flags: unit.flags,
            });
            let start = unit.register_base >> 12;
            windows.push(Frames {
                start,
                end: start + (1 << (unit.size & 0xf)),
            });
        }
    }
    drhd::check(&units).map_err(Error::Drhd)?;
    let pool = info.hv.pool;
    if pool.size < 3 * FRAMES * 0x1000 {
        return Err(Error::Pool);
    }
    let mut tables = Bump {
        next: pool.base,
        end: pool.base + FRAMES * 0x1000,
    };
    let mut queues = Bump {
        next: tables.end,
        end: tables.end + FRAMES * 0x1000,
    };
    let frames = Bump {
        next: queues.end,
        end: queues.end + FRAMES * 0x1000,
    };
    let words = queues.alloc().ok_or(Error::Pool)?;
    let mut resources = Vec::new();
    for (i, unit) in units.iter().enumerate() {
        let frame = queues.alloc().ok_or(Error::Pool)?;
        let word = words + 4 * i as u64;
        resources.push(Resources {
            // SAFETY: the DMAR puts the unit's registers at its base, which the entry identity
            // map covers, uncached under the MTRRs, and only this unit's driver touches them.
            bus: unsafe { Mmio::new(unit.base as usize) },
            // SAFETY: the queue frame comes from hv's pool, on the identity map, and the memory
            // writes every change back, since QEMU's units don't snoop.
            mem: unsafe { VtdMem::new(0, true) },
            frame,
            // SAFETY: the word lies in hv's pool, which the identity domain leaves out.
            status: unsafe { Status::new(word as usize, word) },
        });
    }
    let keep = kept(info, &windows);
    let max_leaf = boot::largest_pages(&resources, haw);
    // SAFETY: the domain's frames come from hv's pool, on the identity map.
    let domain = Domain::new(unsafe { VtdMem::new(0, true) }, frames, max_leaf, BOUND << 12)
        .map_err(|_| Error::Pool)?;
    // SAFETY: as for the domain, and every unit's word is its own.
    unsafe {
        boot::start(
            resources,
            haw,
            domain,
            VtdMem::new(0, true),
            &mut tables,
            &keep,
            BOUND,
        )
    }
    .map_err(Error::Boot)
}

/// hv's frames: its image, its pool, the AP trampoline, the entry page tables and stack, and the
/// units' register windows, sorted and merged.
fn kept(info: &BootInfo, windows: &[Frames]) -> Vec<Frames> {
    let ranges = [
        info.hv.image,
        info.hv.pool,
        info.hv.ap_trampoline,
        info.entry.page_tables,
        info.entry.stack,
    ];
    let mut frames: Vec<Frames> = ranges
        .iter()
        .filter(|range| range.size != 0)
        .map(|range| Frames {
            start: range.base >> 12,
            end: (range.base + range.size).div_ceil(0x1000),
        })
        .chain(windows.iter().copied())
        .collect();
    frames.sort_unstable_by_key(|range| range.start);
    let mut merged: Vec<Frames> = Vec::new();
    for range in frames {
        match merged.last_mut() {
            Some(last) if range.start <= last.end => last.end = last.end.max(range.end),
            _ => merged.push(range),
        }
    }
    merged
}

/// The PCI ECAM window that OVMF programs on QEMU's q35.
const ECAM: u64 = 0xe000_0000;

fn read32(addr: u64) -> u32 {
    // SAFETY: trial code: `addr` is in ECAM or in the edu device's BAR, both identity-mapped.
    unsafe { (addr as *const u32).read_volatile() }
}

fn write32(addr: u64, value: u32) {
    // SAFETY: as for `read32`.
    unsafe { (addr as *mut u32).write_volatile(value) }
}

fn write64(addr: u64, value: u64) {
    // SAFETY: as for `read32`.
    unsafe { (addr as *mut u64).write_volatile(value) }
}

/// Trial: has QEMU's edu device read 8 bytes from `hv_frame`, which the identity domain leaves
/// out, and then from frame 0x100, which it maps, and logs the faults that unit 0 records.
pub fn probe_dma(iommu: &mut Iommu<Mmio, VtdMem, Bump>, hv_frame: u64) {
    let Some(dev) = (0..32u64).find(|dev| read32(ECAM + (dev << 15)) == 0x11e8_1234) else {
        crate::log::info!("VT-d probe: no edu device");
        return;
    };
    let cfg = ECAM + (dev << 15);
    let bar = u64::from(read32(cfg + 0x10) & !0xf);
    write32(cfg + 4, read32(cfg + 4) | 0x6);
    crate::log::info!("VT-d probe: edu at 00:{dev:02x}.0, BAR0 {bar:#x}");
    for src in [hv_frame, 0x10_0000] {
        write64(bar + 0x80, src);
        write64(bar + 0x88, 0x4_0000);
        write64(bar + 0x90, 8);
        write64(bar + 0x98, 1);
        let mut spins = 0u64;
        while read32(bar + 0x98) & 1 != 0 && spins < 2_000_000_000 {
            spins += 1;
            core::hint::spin_loop();
        }
        match iommu.take_fault(0) {
            Some(fault) => crate::log::info!(
                "VT-d probe: DMA read of {src:#x} faulted: source {:#x}, page {:#x}, read {}, reason {:#x}",
                fault.source_id,
                fault.page,
                fault.read,
                fault.reason
            ),
            None => crate::log::info!("VT-d probe: DMA read of {src:#x} went through"),
        }
    }
}
