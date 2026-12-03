// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The invariants of the page tables' loops, and why the tables they leave are right.

use vstd::prelude::*;

use super::spec::{high, large, mapped, pds, region, tables, window};
use super::{LARGE, PD, PDPT, TABLE, TABLES_SIZE};
use crate::bytes::proofs::lemma_unchanged_u64;
use crate::bytes::spec::{le_u64, unchanged};
use crate::linux::layout::END_4G;
use crate::linux::place::Span;

verus! {

/// The 1 GiB region `g` is one of the first `p` page directories'.
pub open spec fn among(w: Span, g: int, p: int) -> bool {
    (0 <= g < 4 && g < p) || (high(w) <= g < high(w) + p - 4)
}

/// `b` holds the pointers of the first `p` page directories, and is `pml4` elsewhere.
pub open spec fn pointers(b: Seq<u8>, pml4: Seq<u8>, off: int, phys: int, w: Span, p: int) -> bool {
    &&& b.len() == pml4.len()
    &&& forall|q: int|
        0 <= q < p ==> #[trigger] le_u64(b, off + PDPT + 8 * region(w, q)) == phys + PD + 0x1000 * q
            + TABLE
    &&& forall|i: int|
        0 <= i < b.len() && !(off + PDPT <= i < off + PD && among(w, (i - off - PDPT) / 8, p))
            ==> #[trigger] b[i] == pml4[i]
}

/// `b` holds the page directories' first `s` entries, and is `pointed` elsewhere.
pub open spec fn pages(b: Seq<u8>, pointed: Seq<u8>, off: int, w: Span, s: int) -> bool {
    &&& b.len() == pointed.len()
    &&& forall|t: int|
        0 <= t < s ==> #[trigger] le_u64(b, off + PD + 8 * t) == large(w, t) * 0x20_0000 + LARGE
    &&& forall|i: int|
        0 <= i < b.len() && !(off + PD <= i < off + PD + 8 * s) ==> #[trigger] b[i] == pointed[i]
}

/// A window that reaches past 4 GiB needs one to five page directories there, for regions
/// below 512 GiB.
pub proof fn lemma_pds(w: Span)
    requires
        window(w),
        w.end > END_4G,
    ensures
        high(w) <= (w.end - 1) / 0x4000_0000 <= 511,
        (w.end - 1) / 0x4000_0000 + 1 - high(w) <= 5,
{
}

/// Page directory `p` maps a region below 512 GiB that the tables map, and after those of the
/// directories before it.
pub proof fn lemma_region(w: Span, p: int)
    requires
        window(w),
        0 <= p < pds(w),
    ensures
        0 <= region(w, p) <= 511,
        mapped(w, region(w, p)),
        forall|q: int| 0 <= q < p ==> region(w, q) < region(w, p),
{
    if w.end > END_4G {
        lemma_pds(w);
    }
}

/// Writing the pointer of page directory `p` extends the pointers to `p + 1`.
pub proof fn lemma_pointer(
    before: Seq<u8>,
    after: Seq<u8>,
    pml4: Seq<u8>,
    off: int,
    phys: int,
    w: Span,
    p: int,
)
    requires
        window(w),
        0 <= p < pds(w),
        0 <= off,
        off + TABLES_SIZE <= before.len(),
        pointers(before, pml4, off, phys, w, p),
        le_u64(after, off + PDPT + 8 * region(w, p)) == phys + PD + 0x1000 * p + TABLE,
        unchanged(before, after, off + PDPT + 8 * region(w, p), 8),
    ensures
        pointers(after, pml4, off, phys, w, p + 1),
{
    lemma_region(w, p);
    let at = off + PDPT + 8 * region(w, p);
    assert forall|q: int| 0 <= q < p implies #[trigger] le_u64(after, off + PDPT + 8 * region(w, q))
        == phys + PD + 0x1000 * q + TABLE by {
        lemma_unchanged_u64(before, after, at, 8, off + PDPT + 8 * region(w, q));
    }
    assert forall|i: int|
        0 <= i < after.len() && !(off + PDPT <= i < off + PD && among(
            w,
            (i - off - PDPT) / 8,
            p + 1,
        )) implies #[trigger] after[i] == pml4[i] by {
        assert(before[i] == pml4[i]);
    }
}

/// Writing the page directories' entry `s` extends their entries to `s + 1`.
pub proof fn lemma_page(
    before: Seq<u8>,
    after: Seq<u8>,
    pointed: Seq<u8>,
    off: int,
    w: Span,
    s: int,
)
    requires
        0 <= s,
        0 <= off,
        off + PD + 8 * s + 8 <= before.len(),
        pages(before, pointed, off, w, s),
        le_u64(after, off + PD + 8 * s) == large(w, s) * 0x20_0000 + LARGE,
        unchanged(before, after, off + PD + 8 * s, 8),
    ensures
        pages(after, pointed, off, w, s + 1),
{
    assert forall|t: int| 0 <= t < s implies #[trigger] le_u64(after, off + PD + 8 * t) == large(
        w,
        t,
    ) * 0x20_0000 + LARGE by {
        lemma_unchanged_u64(before, after, off + PD + 8 * s, 8, off + PD + 8 * t);
    }
}

/// The PML4's entry, the pointers, and the page directories' entries make the tables, and the
/// writes touch nothing else.
pub proof fn lemma_tables(
    b: Seq<u8>,
    pml4: Seq<u8>,
    pointed: Seq<u8>,
    start: Seq<u8>,
    off: int,
    phys: int,
    w: Span,
)
    requires
        window(w),
        4 <= pds(w) <= 9,
        0 <= off,
        off + TABLES_SIZE <= start.len(),
        forall|i: int| off <= i < off + TABLES_SIZE ==> #[trigger] start[i] == 0,
        le_u64(pml4, off) == phys + PDPT + TABLE,
        unchanged(start, pml4, off, 8),
        pointers(pointed, pml4, off, phys, w, pds(w)),
        pages(b, pointed, off, w, 512 * pds(w)),
    ensures
        tables(b, off, phys, w),
        unchanged(start, b, off, TABLES_SIZE as int),
{
    assert(le_u64(b, off) == le_u64(pml4, off));
    assert forall|p: int| 0 <= p < pds(w) implies #[trigger] le_u64(
        b,
        off + PDPT + 8 * region(w, p),
    ) == phys + PD + 0x1000 * p + TABLE by {
        lemma_region(w, p);
        let at = off + PDPT + 8 * region(w, p);
        assert(le_u64(b, at) == le_u64(pointed, at));
    }
    assert forall|i: int|
        0 <= i < TABLES_SIZE && !super::spec::written(w, i) implies #[trigger] b[off + i] == 0 by {
        assert(b[off + i] == pointed[off + i]);
        assert(pointed[off + i] == pml4[off + i]);
    }
}

/// The page tables at `off` in `b` are still there in `c`, which holds the same bytes there.
pub proof fn lemma_tables_kept(b: Seq<u8>, c: Seq<u8>, off: int, phys: int, w: Span)
    requires
        window(w),
        0 <= off,
        off + TABLES_SIZE <= b.len(),
        b.len() == c.len(),
        tables(b, off, phys, w),
        forall|i: int| off <= i < off + TABLES_SIZE ==> #[trigger] c[i] == b[i],
    ensures
        tables(c, off, phys, w),
{
    if w.end > END_4G {
        lemma_pds(w);
    }
    assert(le_u64(c, off) == le_u64(b, off));
    assert forall|p: int| 0 <= p < pds(w) implies #[trigger] le_u64(
        c,
        off + PDPT + 8 * region(w, p),
    ) == phys + PD + 0x1000 * p + TABLE by {
        lemma_region(w, p);
        assert(le_u64(c, off + PDPT + 8 * region(w, p)) == le_u64(
            b,
            off + PDPT + 8 * region(w, p),
        ));
    }
    assert forall|s: int| 0 <= s < 512 * pds(w) implies #[trigger] le_u64(c, off + PD + 8 * s)
        == large(w, s) * 0x20_0000 + LARGE by {
        assert(le_u64(c, off + PD + 8 * s) == le_u64(b, off + PD + 8 * s));
    }
    assert forall|i: int|
        0 <= i < TABLES_SIZE && !super::spec::written(w, i) implies #[trigger] c[off + i] == 0 by {
        assert(c[off + i] == b[off + i]);
    }
}

} // verus!
