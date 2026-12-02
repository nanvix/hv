// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The frame table's input: the physical memory regions that hv-boot reads from the firmware's
//! memory map at boot.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What a region holds, as hv-boot classifies the firmware's memory map.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegionKind {
    /// RAM for the root: conventional memory, and the boot-services and loader memory that hv
    /// doesn't keep, the root's payloads included.
    Ram,
    /// hv's own memory: its image, its boot-time pool, the AP trampoline, and the boot
    /// structures it keeps using.
    Hv,
    /// Memory the firmware keeps and the root may access: ACPI tables and NVS, runtime-services
    /// memory, reserved, unusable, and persistent ranges, MMIO, and any type hv doesn't know.
    Reserved,
}

/// The frames `start..start + pages`, all of one kind. A frame is a physical address divided by
/// the 4 KiB page size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    pub start: u64,
    pub pages: u64,
    pub kind: RegionKind,
}

/// Whether `regions` can describe the frames below `limit`: each region is nonempty and ends at
/// or below `limit`, and the regions are sorted by address and disjoint.
pub fn check(regions: &[Region], limit: u64) -> (valid: bool)
    ensures
        valid == spec::valid(regions@, limit as nat),
{
    let mut end: u64 = 0;
    let mut i: usize = 0;
    while i < regions.len()
        invariant
            i <= regions@.len(),
            end <= limit,
            if i == 0 {
                end == 0
            } else {
                end == regions@[i - 1].end()
            },
            forall|j: int| 0 <= j < i ==> #[trigger] regions@[j].fits(limit as nat),
            forall|j: int, k: int|
                #![trigger regions@[j], regions@[k]]
                0 <= j < k < i ==> regions@[j].end() <= regions@[k].start,
            forall|j: int| 0 <= j < i ==> #[trigger] regions@[j].end() <= end,
        decreases regions@.len() - i,
    {
        let (start, pages) = (regions[i].start, regions[i].pages);
        let fits = pages > 0 && start <= limit && pages <= limit - start;
        if !fits || start < end {
            proof {
                if fits {
                    assert(regions@[i - 1].end() > regions@[i as int].start);
                } else {
                    assert(!regions@[i as int].fits(limit as nat));
                }
            }
            return false;
        }
        end = start + pages;
        i += 1;
    }
    true
}

} // verus!
