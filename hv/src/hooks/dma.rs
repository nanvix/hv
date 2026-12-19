// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The DMA probe: QEMU's edu device reads hv's memory, which VT-d must stop, and then the root's
//! RAM, which VT-d must let through. On AMD-Vi, the hook only has QEMU's AMD IOMMU translate edu's
//! DMA (`remap`), which the root payloads' dma case then probes (svm-root-dma-isolation).

use core::hint;

use hv_abi::boot::PAGE_SIZE;
use hv_boot::info::Frames;
use hv_mm::table::{FrameTable, Owner};

use crate::log::{error, info};
use crate::ports::iommu::AmdVi;
use crate::stop;
use crate::vtd::{self, Vtd};

/// The PCI configuration space (ECAM) that OVMF sets up on QEMU's q35 machine.
const ECAM: u64 = 0xe000_0000;

/// The vendor and device IDs of QEMU's edu device, as its configuration space's first dword.
const EDU: u32 = 0x11e8_1234;

/// The edu's DMA registers: source, destination, count, and command.
const DMA_SOURCE: u64 = 0x80;
const DMA_DESTINATION: u64 = 0x88;
const DMA_COUNT: u64 = 0x90;
const DMA_COMMAND: u64 = 0x98;

/// Where the edu's DMA engine reaches its own buffer.
const EDU_BUFFER: u64 = 0x4_0000;

/// How many times hv polls for a transfer to end, which takes the edu about 100 ms.
const MAX_POLLS: u64 = 1 << 32;

/// Has the edu read 8 bytes from the first frame of `pool`, hv's boot pool, which the root
/// identity domain leaves out, and then from the first frame of the root's RAM above 1 MiB in
/// `table`, which it maps. After each read, logs the DMA faults that `vtd` recorded. Runs on the
/// entry identity map, which covers the configuration space and the edu's registers.
pub fn probe(vtd: &mut Vtd, table: &FrameTable, pool: Frames) {
    let Some(config) = (0..32)
        .map(|device| ECAM + (device << 15))
        .find(|&config| read32(config) == EDU)
    else {
        error!("DMA probe: no edu device on bus 0");
        return;
    };
    let Some(root) = table
        .runs(Owner::Root, table.frames())
        .iter()
        .find(|run| run.start >= 0x100)
        .map(|run| run.start)
    else {
        error!("DMA probe: no root RAM above 1 MiB");
        return;
    };
    // Memory space and bus mastering.
    write32(config + 4, read32(config + 4) | 0x6);
    let bar = u64::from(read32(config + 0x10) & !0xf);
    for (owner, frame) in [("hv's", pool.start), ("the root's", root)] {
        let address = frame * PAGE_SIZE;
        write64(bar + DMA_SOURCE, address);
        write64(bar + DMA_DESTINATION, EDU_BUFFER);
        write64(bar + DMA_COUNT, 8);
        // Start, from RAM to the device.
        write64(bar + DMA_COMMAND, 1);
        let mut polls = 0;
        while read32(bar + DMA_COMMAND) & 1 != 0 {
            if polls == MAX_POLLS {
                error!("DMA probe: the edu's read of {owner} frame at {address:#x} didn't end");
                return;
            }
            polls += 1;
            hint::spin_loop();
        }
        let faults = vtd::log_faults(vtd);
        info!("DMA probe: the edu read {owner} frame at {address:#x}; VT-d faults: {faults}");
    }
}

/// Has every AMD IOMMU in `amdvi` invalidate the device table entry of the edu device on bus 0:
/// QEMU's AMD IOMMU translates an emulated device's DMA only after that (`dma-remap`,
/// docs/testing.md), while on hardware INVALIDATE_IOMMU_ALL at bring-up suffices. Runs on the entry
/// identity map, which covers the configuration space.
pub fn remap(amdvi: &mut AmdVi) {
    let Some(slot) = (0..32).find(|&slot| read32(ECAM + (slot << 15)) == EDU) else {
        error!("DMA probe: no edu device on bus 0");
        return;
    };
    // Bus 0, the slot, and function 0.
    let device = (slot << 3) as u16;
    match amdvi.invalidate_entry(device) {
        Ok(()) => {
            info!("DMA probe: AMD-Vi invalidated the edu's device table entry, {device:#06x}")
        }
        // A failed request may not have invalidated, and leaves AMD-Vi without its invariant
        // (`AmdVi::wf`), which hv's later calls need: hv stops, as after a failed drain.
        Err(failed) => stop::fatal(|| {
            error!(
                "DMA probe: AMD-Vi's invalidation of {device:#06x} failed on IOMMU {} ({:?})",
                failed.iommu, failed.error
            )
        }),
    }
}

fn read32(address: u64) -> u32 {
    // SAFETY: test hook: `address` is in the configuration space or among the edu's registers,
    // which the entry identity map covers.
    unsafe { (address as *const u32).read_volatile() }
}

fn write32(address: u64, value: u32) {
    // SAFETY: as for `read32`.
    unsafe { (address as *mut u32).write_volatile(value) }
}

fn write64(address: u64, value: u64) {
    // SAFETY: as for `read32`.
    unsafe { (address as *mut u64).write_volatile(value) }
}
