// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The e820 memory map that the root kernel reads: the root's view of physical memory, as sorted,
//! disjoint regions of one type each (`E820_TYPE_*` in the kernel's `asm/e820/types.h`).
//!
//! The boot parameters hold the first [`ZEROPAGE_ENTRIES`] entries, and a `SETUP_E820_EXT`
//! `setup_data` node carries the rest.

use alloc::vec::Vec;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// How many entries the boot parameters hold.
pub const ZEROPAGE_ENTRIES: usize = 128;

/// An e820 memory type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Usable RAM.
    Ram,
    /// Memory the kernel must leave alone: firmware memory, MMIO, and hv's own memory.
    Reserved,
    /// ACPI tables.
    Acpi,
    /// ACPI non-volatile storage, which the kernel saves and restores around hibernation.
    Nvs,
    /// Memory with errors.
    Unusable,
    /// Persistent memory.
    Pmem,
    /// Memory for specific uses (`EFI_MEMORY_SP`), such as high-bandwidth memory, which the
    /// kernel leaves to drivers instead of its allocator.
    SoftReserved,
}

impl Kind {
    /// The type's number in an e820 entry.
    pub fn code(self) -> (code: u32)
        ensures
            code == spec::code(self),
    {
        match self {
            Kind::Ram => 1,
            Kind::Reserved => 2,
            Kind::Acpi => 3,
            Kind::Nvs => 4,
            Kind::Unusable => 5,
            Kind::Pmem => 7,
            Kind::SoftReserved => 0xefff_ffff,
        }
    }
}

/// The physical addresses `start..end`, all of one kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Region {
    pub start: u64,
    pub end: u64,
    pub kind: Kind,
}

/// The e820 map of `regions`, which are nonempty, sorted, and disjoint: the same memory, with
/// each run of touching regions of one kind merged into one entry.
pub fn build(regions: &[Region]) -> (map: Vec<Region>)
    requires
        spec::sorted(regions@),
    ensures
        spec::canonical(map@),
        spec::same(map@, regions@),
{
    let mut map: Vec<Region> = Vec::new();
    let mut i = 0;
    proof {
        proofs::lemma_start(regions@);
    }
    while i < regions.len()
        invariant
            i <= regions@.len(),
            proofs::merged(map@, regions@, i as int),
        decreases regions.len() - i,
    {
        let region = regions[i];
        let n = map.len();
        if n > 0 && map[n - 1].end == region.start && map[n - 1].kind.code() == region.kind.code() {
            let merged = Region { start: map[n - 1].start, end: region.end, kind: region.kind };
            proof {
                proofs::lemma_code_injective(map@[n - 1].kind, region.kind);
                proofs::lemma_extend(map@, regions@, i as int);
            }
            map[n - 1] = merged;
        } else {
            proof {
                if n > 0 {
                    proofs::lemma_code_injective(map@[n - 1].kind, region.kind);
                }
                proofs::lemma_push(map@, regions@, i as int);
            }
            map.push(region);
        }
        i += 1;
    }
    proof {
        proofs::lemma_end(map@, regions@);
    }
    map
}

} // verus!
