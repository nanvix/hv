// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about 4-level and 5-level paging.

use vstd::prelude::*;

use super::*;

verus! {

/// Whether a present entry sets a reserved bit, as `reserved(mode)(entry, level)`.
pub open spec fn reserved(mode: PagingMode) -> spec_fn(u64, nat) -> bool {
    |entry: u64, level: nat| reserved_bit_set(mode, entry, level)
}

/// Whether the walk of `la` through the paging structures that `cr3` locates reads the entry at
/// `gpa`.
pub open spec fn walk_reads(mem: PhysMem, mode: PagingMode, cr3: u64, la: u64, gpa: u64) -> bool {
    is_canonical(mode, la) && crate::table::proofs::walk_from_reads(
        mem,
        reserved(mode),
        la,
        levels(mode),
        cr3,
        gpa,
    )
}

/// Values that agree outside the accessed and dirty flags agree on every mask that excludes them.
proof fn lemma_and_ignores_accessed_dirty(e1: u64, e2: u64, m: u64)
    requires
        e1 & !ACCESSED_DIRTY == e2 & !ACCESSED_DIRTY,
        m & ACCESSED_DIRTY == 0,
    ensures
        e1 & m == e2 & m,
{
    assert(e1 & m == e2 & m) by (bit_vector)
        requires
            e1 & !ACCESSED_DIRTY == e2 & !ACCESSED_DIRTY,
            m & ACCESSED_DIRTY == 0,
    ;
}

/// Translation does not depend on the accessed and dirty flags of an entry.
pub proof fn lemma_entry_ignores_accessed_dirty(mode: PagingMode, a: u64, b: u64, level: nat)
    requires
        a & !ACCESSED_DIRTY == b & !ACCESSED_DIRTY,
        12 <= mode.maxphyaddr,
    ensures
        bit(a, 0) == bit(b, 0),
        reserved_bit_set(mode, a, level) == reserved_bit_set(mode, b, level),
        is_leaf(a, level) == is_leaf(b, level),
        entry_rights(a) == entry_rights(b),
        a & mask(51, 12) == b & mask(51, 12),
        forall|r: Rights| #[trigger] leaf_translation(a, level, r) == leaf_translation(b, level, r),
{
    assert forall|i: u64| i < 64 && i != 5 && i != 6 implies #[trigger] bit(a, i) == bit(b, i) by {
        assert((1u64 << i) & ACCESSED_DIRTY == 0) by (bit_vector)
            requires
                i < 64 && i != 5 && i != 6,
        ;
        lemma_and_ignores_accessed_dirty(a, b, 1u64 << i);
    }
    assert forall|hi: u64, lo: u64| lo <= hi < 64 && (7 <= lo || hi < 5) implies a
        & #[trigger] mask(hi, lo) == b & mask(hi, lo) by {
        assert((u64::MAX >> ((63 - hi) as u64)) & (u64::MAX << lo) & ACCESSED_DIRTY == 0)
            by (bit_vector)
            requires
                lo <= hi < 64 && (7 <= lo || hi < 5),
        ;
        lemma_and_ignores_accessed_dirty(a, b, mask(hi, lo));
    }
    assert(bit(a, 0) == bit(b, 0));
    assert(bit(a, 7) == bit(b, 7));
    if mode.maxphyaddr < 52 {
        assert(a & mask(51, mode.maxphyaddr) == b & mask(51, mode.maxphyaddr));
    }
    assert(a & mask(29, 13) == b & mask(29, 13));
    assert(a & mask(20, 13) == b & mask(20, 13));
    assert(a & mask(4, 3) == b & mask(4, 3));
    assert(a & mask(51, 12) == b & mask(51, 12));
    assert(a & mask(51, 21) == b & mask(51, 21));
    assert(a & mask(51, 30) == b & mask(51, 30));
}

/// Translation from any table does not depend on the accessed and dirty flags of any entry.
pub proof fn lemma_walk_from_ignores_accessed_dirty(
    m1: PhysMem,
    m2: PhysMem,
    mode: PagingMode,
    la: LinearAddr,
    level: nat,
    t: PhysAddr,
    r: Rights,
)
    requires
        forall|a: PhysAddr| #[trigger] m1(a) & !ACCESSED_DIRTY == m2(a) & !ACCESSED_DIRTY,
        12 <= mode.maxphyaddr,
    ensures
        walk_from(m1, mode, la, level, t, r) == walk_from(m2, mode, la, level, t, r),
    decreases level,
{
    let a = entry_addr(t, la, level);
    lemma_entry_ignores_accessed_dirty(mode, m1(a), m2(a), level);
    if level > 0 {
        let r = r.and(entry_rights(m1(a)));
        lemma_walk_from_ignores_accessed_dirty(
            m1,
            m2,
            mode,
            la,
            (level - 1) as nat,
            m1(a) & mask(51, 12),
            r,
        );
    }
}

/// Hardware updates of the accessed and dirty flags never change a translation.
pub proof fn lemma_walk_ignores_accessed_dirty(
    before: PhysMem,
    after: PhysMem,
    mode: PagingMode,
    cr3: u64,
    la: LinearAddr,
)
    requires
        sets_accessed_dirty_only(before, after),
        12 <= mode.maxphyaddr,
    ensures
        walk(before, mode, cr3, la) == walk(after, mode, cr3, la),
{
    assert forall|a: PhysAddr| #[trigger]
        before(a) & !ACCESSED_DIRTY == after(a) & !ACCESSED_DIRTY by {
        assert(after(a) & !ACCESSED_DIRTY == before(a) & !ACCESSED_DIRTY);
    }
    let rights = Rights::unrestricted();
    lemma_walk_from_ignores_accessed_dirty(before, after, mode, la, levels(mode), cr3, rights);
}

} // verus!
