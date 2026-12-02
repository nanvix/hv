// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The boot block's arithmetic, and why what the first writes leave survives the later ones.

use vstd::prelude::*;

use super::CMDLINE;
use crate::bytes::spec::{le_u32, le_u64};
use crate::linux::cmdline::{SUFFIX, spec::line};
use crate::linux::e820::proofs::lemma_offsets;
use crate::linux::e820::spec::{entry, ext, ext_size};
use crate::linux::e820::{ENTRY_SIZE, MAX_ENTRIES, Region, SETUP_HEADER_SIZE, ZEROPAGE_ENTRIES};

verus! {

/// The `SETUP_E820_EXT` node of `map` at `off` in `b` is still there in `c`, which holds the
/// same bytes there.
pub proof fn lemma_ext_kept(b: Seq<u8>, c: Seq<u8>, off: int, map: Seq<Region>)
    requires
        ZEROPAGE_ENTRIES < map.len() <= MAX_ENTRIES,
        0 <= off,
        off + ext_size(map.len() as int) <= b.len(),
        b.len() == c.len(),
        ext(b, off, map),
        forall|i: int| off <= i < off + ext_size(map.len() as int) ==> #[trigger] c[i] == b[i],
    ensures
        ext(c, off, map),
{
    let n = map.len() - ZEROPAGE_ENTRIES;
    assert(le_u64(c, off) == le_u64(b, off));
    assert(le_u32(c, off + 8) == le_u32(b, off + 8));
    assert(le_u32(c, off + 12) == le_u32(b, off + 12));
    assert forall|j: int| ZEROPAGE_ENTRIES <= j < map.len() implies #[trigger] entry(
        c,
        off + SETUP_HEADER_SIZE + (j - ZEROPAGE_ENTRIES) * ENTRY_SIZE,
        map[j],
    ) by {
        let at = off + SETUP_HEADER_SIZE + (j - ZEROPAGE_ENTRIES) * ENTRY_SIZE;
        assert(entry(b, at, map[j]));
        lemma_offsets(j - ZEROPAGE_ENTRIES, n, n);
        assert(le_u64(c, at) == le_u64(b, at));
        assert(le_u64(c, at + 8) == le_u64(b, at + 8));
        assert(le_u32(c, at + 16) == le_u32(b, at + 16));
    }
}

/// The `SETUP_E820_EXT` node of a map of at most [`MAX_ENTRIES`] entries takes at most
/// 0x14_0000 bytes of entries.
pub proof fn lemma_ext_size(entries: int)
    requires
        ZEROPAGE_ENTRIES < entries <= MAX_ENTRIES,
    ensures
        (entries - ZEROPAGE_ENTRIES) * ENTRY_SIZE <= 0x14_0000,
{
    assert((entries - ZEROPAGE_ENTRIES) * ENTRY_SIZE <= 0x14_0000) by (nonlinear_arith)
        requires
            0 < entries - ZEROPAGE_ENTRIES <= 0x1_0000,
            ENTRY_SIZE == 20,
    ;
}

/// The command line in `b` is still there in `c`, which holds the same bytes there.
pub proof fn lemma_line_kept(b: Seq<u8>, c: Seq<u8>, user: Seq<u8>)
    requires
        CMDLINE + user.len() + SUFFIX@.len() + 1 <= b.len(),
        b.len() == c.len(),
        b.subrange(CMDLINE as int, CMDLINE + user.len() + SUFFIX@.len() + 1) == line(user),
        forall|i: int|
            CMDLINE <= i < CMDLINE + user.len() + SUFFIX@.len() + 1 ==> #[trigger] c[i] == b[i],
    ensures
        c.subrange(CMDLINE as int, CMDLINE + user.len() + SUFFIX@.len() + 1) == line(user),
{
    let end = CMDLINE + user.len() + SUFFIX@.len() + 1;
    assert(c.subrange(CMDLINE as int, end) =~= b.subrange(CMDLINE as int, end));
}

} // verus!
