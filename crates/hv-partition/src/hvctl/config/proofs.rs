// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bit-level facts behind the configuration space's reset and writes.
use vstd::prelude::*;

use super::spec::*;
use super::*;

verus! {

/// The shifted constants' values, for the bit-vector proofs.
proof fn lemma_constants()
    ensures
        CAPABILITIES_LIST == 0x10_0000,
        FUNCTION_MASK | MSIX_ENABLE == 0xc000_0000,
{
    assert(CAPABILITIES_LIST == 0x10_0000 && FUNCTION_MASK | MSIX_ENABLE == 0xc000_0000)
        by (compute);
}

/// A write that keeps only bits in `w` leaves every other bit of `d` as it was.
pub proof fn lemma_merge_keeps(d: u32, v: u32, l: u32, w: u32)
    ensures
        merge(d, v, l & w) & !w == d & !w,
{
    assert(((d & !(l & w)) | (v & (l & w))) & !w == d & !w) by (bit_vector);
}

/// A write to a doubleword that keeps no bit leaves it as it was.
pub proof fn lemma_merge_none(d: u32, v: u32, l: u32)
    ensures
        merge(d, v, l & 0) == d,
{
    assert((d & !(l & 0)) | (v & (l & 0)) == d) by (bit_vector);
}

/// A doubleword's fixed bits and the bits that a write keeps don't overlap.
proof fn lemma_disjoint(i: int, entries: u16)
    requires
        1 <= entries <= MAX_ENTRIES,
    ensures
        fixed(i, entries) & writable(i) == 0,
{
    lemma_constants();
    let f = fixed(i, entries);
    if i == 16 {
        let n = (entries - 1) as u32;
        assert((0x11u32 | n << 16u32) & 0xc000_0000u32 == 0) by (bit_vector)
            requires
                n < 0x4000u32,
        ;
    } else if i == 1 {
        assert(0x10_0000u32 & 0x406u32 == 0) by (bit_vector);
    } else if i == 4 {
        assert(4u32 & 0xffff_e000u32 == 0) by (bit_vector);
    } else if i == 3 || i == 5 || i == 15 {
        assert(0u32 & 0xffu32 == 0 && 0u32 & 0xffff_ffffu32 == 0) by (bit_vector);
    } else {
        assert(f & 0u32 == 0) by (bit_vector);
    }
}

/// What a write keeps at reset lies within the bits that it keeps.
proof fn lemma_initial(window: u64, i: int)
    requires
        window % BAR0_SIZE == 0,
    ensures
        initial(window, i) & !writable(i) == 0,
{
    lemma_constants();
    let x = initial(window, i);
    if i == 4 {
        assert((window as u32) & !0xffff_e000u32 == 0) by (bit_vector)
            requires
                window % 0x2000u64 == 0,
        ;
    } else if i == 5 {
        assert(x & !0xffff_ffffu32 == 0) by (bit_vector);
    } else {
        assert(0u32 & !writable(i) == 0) by (bit_vector);
    }
}

/// At reset each doubleword holds its fixed bits and what a write keeps at reset: so the space is
/// well formed, and the bits that a write keeps read as `initial`.
pub proof fn lemma_reset(window: u64, entries: u16, c: ConfigView)
    requires
        window % BAR0_SIZE == 0,
        1 <= entries <= MAX_ENTRIES,
        c.entries == entries,
        c.regs.len() == REGS,
        forall|j: int|
            0 <= j < REGS ==> #[trigger] c.regs[j] == fixed(j, entries) | initial(window, j),
    ensures
        wf(c),
        forall|i: int| #[trigger] dword(c, i) & writable(i) == initial(window, i),
{
    lemma_constants();
    assert forall|i: int| 0 <= i < REGS implies #[trigger] c.regs[i] & !writable(i) == fixed(
        i,
        entries,
    ) && c.regs[i] & writable(i) == initial(window, i) by {
        let (f, x, w) = (fixed(i, entries), initial(window, i), writable(i));
        lemma_disjoint(i, entries);
        lemma_initial(window, i);
        assert((f | x) & !w == f && (f | x) & w == x) by (bit_vector)
            requires
                f & w == 0,
                x & !w == 0,
        ;
    }
    assert forall|i: int| #[trigger] dword(c, i) & writable(i) == initial(window, i) by {
        if !(0 <= i < REGS) {
            assert(0u32 & 0u32 == 0) by (bit_vector);
        }
    }
}

} // verus!
