// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The e820 memory map that the root kernel reads: the root's view of physical memory, as sorted,
//! disjoint regions of one type each (`E820_TYPE_*` in the kernel's `asm/e820/types.h`).
//!
//! The boot parameters hold the first [`ZEROPAGE_ENTRIES`] entries, and a `SETUP_E820_EXT`
//! `setup_data` node carries the rest.

use alloc::vec::Vec;
use vstd::prelude::*;

use crate::bytes::{write_u8, write_u32, write_u64};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// How many entries the boot parameters hold.
pub const ZEROPAGE_ENTRIES: usize = 128;

/// Where the boot parameters hold the number of their entries (`e820_entries`).
pub const ZEROPAGE_COUNT: usize = 0x1e8;

/// Where the boot parameters hold their entries (`e820_table`).
pub const ZEROPAGE_TABLE: usize = 0x2d0;

/// The size of an entry (`struct boot_e820_entry`): its address, its size, and its type.
pub const ENTRY_SIZE: usize = 20;

/// The size of a `setup_data` node's header: the next node's address, the node's type, and the
/// length of its data.
pub const SETUP_HEADER_SIZE: usize = 16;

/// The `setup_data` type of the node that holds the entries past the boot parameters' ones.
pub const SETUP_E820_EXT: u32 = 1;

/// The most entries hv writes, far more than any firmware's memory map and hv's changes to it.
pub const MAX_ENTRIES: usize = 0x1_0000;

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

/// Writes `map[from..to]` as consecutive e820 entries at `off` in `b`.
pub fn write_entries(b: &mut [u8], off: usize, map: &[Region], from: usize, to: usize)
    requires
        from <= to <= map.len(),
        off + (to - from) * ENTRY_SIZE <= old(b).len(),
        spec::sorted(map@),
    ensures
        crate::bytes::spec::unchanged(
            old(b)@,
            final(b)@,
            off as int,
            (to - from) * ENTRY_SIZE as int,
        ),
        forall|j: int|
            from <= j < to ==> #[trigger] spec::entry(
                final(b)@,
                off + (j - from) * ENTRY_SIZE,
                map@[j],
            ),
{
    let ghost start = b@;
    let mut j = from;
    while j < to
        invariant
            from <= j <= to <= map.len(),
            off + (to - from) * ENTRY_SIZE <= b.len(),
            spec::sorted(map@),
            crate::bytes::spec::unchanged(start, b@, off as int, (j - from) * ENTRY_SIZE as int),
            forall|k: int|
                from <= k < j ==> #[trigger] spec::entry(
                    b@,
                    off + (k - from) * ENTRY_SIZE,
                    map@[k],
                ),
        decreases to - j,
    {
        proof {
            proofs::lemma_offsets(j - from, to - from, to - from);
        }
        let at = off + (j - from) * ENTRY_SIZE;
        let region = map[j];
        let ghost before = b@;
        write_u64(b, at, region.start);
        write_u64(b, at + 8, region.end - region.start);
        write_u32(b, at + 16, region.kind.code());
        proof {
            assert(crate::bytes::spec::unchanged(before, b@, at as int, ENTRY_SIZE as int));
            assert forall|k: int| from <= k < j implies #[trigger] spec::entry(
                b@,
                off + (k - from) * ENTRY_SIZE,
                map@[k],
            ) by {
                proofs::lemma_offsets(k - from, j - from, to - from);
                proofs::lemma_entry_unchanged(
                    before,
                    b@,
                    at as int,
                    ENTRY_SIZE as int,
                    off + (k - from) * ENTRY_SIZE,
                    map@[k],
                );
            }
        }
        j += 1;
    }
}

/// Writes the first entries of `map`, as many as the boot parameters `bp` hold, and their number.
/// Returns that number.
pub fn write_zeropage(bp: &mut [u8], map: &[Region]) -> (count: usize)
    requires
        ZEROPAGE_TABLE + ZEROPAGE_ENTRIES * ENTRY_SIZE <= old(bp).len(),
        spec::sorted(map@),
    ensures
        count == if map.len() < ZEROPAGE_ENTRIES {
            map.len()
        } else {
            ZEROPAGE_ENTRIES
        },
        final(bp)@[ZEROPAGE_COUNT as int] == count,
        count * ENTRY_SIZE <= ZEROPAGE_ENTRIES * ENTRY_SIZE,
        forall|j: int|
            0 <= j < count ==> #[trigger] spec::entry(
                final(bp)@,
                ZEROPAGE_TABLE + j * ENTRY_SIZE,
                map@[j],
            ),
        spec::zeropage_unchanged(old(bp)@, final(bp)@, count as int),
{
    let count = if map.len() < ZEROPAGE_ENTRIES {
        map.len()
    } else {
        ZEROPAGE_ENTRIES
    };
    proof {
        if count < ZEROPAGE_ENTRIES {
            proofs::lemma_offsets(count as int, ZEROPAGE_ENTRIES as int, ZEROPAGE_ENTRIES as int);
        }
    }
    write_u8(bp, ZEROPAGE_COUNT, count as u8);
    write_entries(bp, ZEROPAGE_TABLE, map, 0, count);
    proof {
        assert forall|j: int| 0 <= j < count implies #[trigger] spec::entry(
            bp@,
            ZEROPAGE_TABLE + j * ENTRY_SIZE,
            map@[j],
        ) by {
            assert(spec::entry(bp@, ZEROPAGE_TABLE + (j - 0) * ENTRY_SIZE, map@[j]));
        }
    }
    count
}

/// Writes the `SETUP_E820_EXT` node at `off` in `b`: the header of a node with no next one, and
/// the entries of `map` past the boot parameters' ones.
pub fn write_ext(b: &mut [u8], off: usize, map: &[Region])
    requires
        ZEROPAGE_ENTRIES < map.len() <= MAX_ENTRIES,
        off + spec::ext_size(map.len() as int) <= old(b).len(),
        spec::sorted(map@),
    ensures
        crate::bytes::spec::unchanged(
            old(b)@,
            final(b)@,
            off as int,
            spec::ext_size(map.len() as int),
        ),
        spec::ext(final(b)@, off as int, map@),
{
    let len = (map.len() - ZEROPAGE_ENTRIES) * ENTRY_SIZE;
    write_u64(b, off, 0);
    write_u32(b, off + 8, SETUP_E820_EXT);
    write_u32(b, off + 12, len as u32);
    write_entries(b, off + SETUP_HEADER_SIZE, map, ZEROPAGE_ENTRIES, map.len());
}

} // verus!
