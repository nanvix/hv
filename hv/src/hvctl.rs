// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The hv-ctl device's frames (docs/architecture/hv-ctl.md, "Where it appears"): its segment's ECAM
//! range, a 1-MiB-aligned MiB below 4 GiB, and its register window, an 8-KiB-aligned 8 KiB, which
//! hv takes from its boot pool. They're frames of hv's, as the whole pool is, so the root's tables
//! and the identity DMA domain leave them out (T2). The root's e820 map reserves the ECAM range, and
//! leaves the window out (`linux::load`).

use hv_abi::boot::PAGE_SIZE;

use crate::log::info;
use crate::memory;

/// The bytes of the ECAM range, for bus 0, and their alignment.
pub const ECAM_BYTES: u64 = 1 << 20;

/// The bytes of the register window, BAR0, and their alignment.
pub const WINDOW_BYTES: u64 = 8 << 10;

/// The first address past the ECAM range's reach: Linux may ignore an MCFG range above 4 GiB, and
/// with it every other one.
const ECAM_LIMIT: u64 = 1 << 32;

/// The hv-ctl device's addresses, both physical, in hv's boot pool.
#[derive(Clone, Copy, Debug)]
pub struct Frames {
    /// The ECAM range of the device's segment, bus 0: [`ECAM_BYTES`], aligned to them, below 4 GiB.
    pub ecam: u64,
    /// The register window: [`WINDOW_BYTES`], aligned to them.
    pub window: u64,
}

/// Takes the hv-ctl device's frames from the boot pool, for good. It runs after the IOMMU's and the
/// root EPT's allocations, and before the root's ACPI view, which describes the frames. Returns
/// `None`, and logs why, if the pool has no aligned MiB left below 4 GiB, or no room for the
/// window: hv then presents no device.
pub fn frames() -> Option<Frames> {
    let Some(ecam) = memory::take_below(ECAM_BYTES, ECAM_BYTES, ECAM_LIMIT) else {
        let (start, _) = memory::pool_span();
        let why = if start * PAGE_SIZE >= ECAM_LIMIT {
            "the boot pool lies above 4 GiB"
        } else {
            "the boot pool has no 1-MiB-aligned MiB left below 4 GiB"
        };
        info!("hv presents no hv-ctl device: {why}");
        return None;
    };
    let Some(window) = memory::take_below(WINDOW_BYTES, WINDOW_BYTES, u64::MAX) else {
        info!("hv presents no hv-ctl device: the boot pool has no 8 KiB left for its window");
        return None;
    };
    info!("hv-ctl's ECAM range at {ecam:#x}, its register window at {window:#x}");
    Some(Frames { ecam, window })
}
