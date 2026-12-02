// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where the memory map's descriptors lie, and why a write elsewhere leaves one alone.

use vstd::prelude::*;

use super::spec::desc;
use super::{DESC_SIZE, MAX_DESCRIPTORS, MEMMAP};
use crate::bytes::proofs::{lemma_unchanged_u32, lemma_unchanged_u64};
use crate::bytes::spec::unchanged;
use crate::linux::e820::{MAX_ENTRIES, Region};

verus! {

/// A memory map of at most [`MAX_DESCRIPTORS`] descriptors, at [`MEMMAP`] in tables that start on
/// the page boundary `base`, ends within the 64 pages from that page's start.
pub proof fn lemma_early(base: int, n: int)
    requires
        0 <= base,
        base % 0x1000 == 0,
        0 <= n <= MAX_DESCRIPTORS,
    ensures
        (base + MEMMAP) % 0x1000 + n * DESC_SIZE <= 0x4_0000,
{
    assert((base + 0xc8) % 0x1000 == 0xc8) by (nonlinear_arith)
        requires
            0 <= base,
            base % 0x1000 == 0,
    ;
    assert(n * 40 <= 6548 * 40) by (nonlinear_arith)
        requires
            0 <= n <= 6548,
    ;
}

/// Descriptor `k` of a memory map of `n` ends at or before the next one starts, and the map
/// takes at most 0x28_0000 bytes.
pub proof fn lemma_offsets(k: int, n: int)
    requires
        0 <= k <= n <= MAX_ENTRIES,
    ensures
        0 <= k * DESC_SIZE,
        k < n ==> k * DESC_SIZE + DESC_SIZE <= n * DESC_SIZE,
        n * DESC_SIZE <= 0x28_0000,
{
    assert(0 <= k * DESC_SIZE && (k < n ==> k * DESC_SIZE + DESC_SIZE <= n * DESC_SIZE) && n
        * DESC_SIZE <= 0x28_0000) by (nonlinear_arith)
        requires
            0 <= k <= n <= 0x1_0000,
            DESC_SIZE == 40,
    ;
}

/// A descriptor that a write of a descriptor at `off` doesn't touch still describes its region.
pub proof fn lemma_desc_unchanged(old: Seq<u8>, new: Seq<u8>, off: int, at: int, r: Region)
    requires
        unchanged(old, new, off, DESC_SIZE as int),
        0 <= at,
        at + DESC_SIZE <= old.len(),
        at + DESC_SIZE <= off,
        desc(old, at, r),
    ensures
        desc(new, at, r),
{
    lemma_unchanged_u32(old, new, off, DESC_SIZE as int, at);
    lemma_unchanged_u32(old, new, off, DESC_SIZE as int, at + 4);
    lemma_unchanged_u64(old, new, off, DESC_SIZE as int, at + 8);
    lemma_unchanged_u64(old, new, off, DESC_SIZE as int, at + 16);
    lemma_unchanged_u64(old, new, off, DESC_SIZE as int, at + 24);
    lemma_unchanged_u64(old, new, off, DESC_SIZE as int, at + 32);
}

} // verus!
