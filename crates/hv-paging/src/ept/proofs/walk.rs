// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! EPT's step from a processor's walk to the format's: what a processor translates an address to
//! through hv's tables is what hv's walk of the address finds, and what it translates an address
//! to, the address's low 48 bits translate to (`lemma_low`).

use vstd::prelude::*;

use hv_hwspec::addr::frame_number;
use hv_hwspec::bits::mask;
use hv_hwspec::ept::{EptTranslation, ept_phys_addr, eptrta};
use hv_hwspec::table::table_index;

use super::lemma_translation;
use crate::ept::Ept;
use crate::ept::cache::translated;
use crate::ept::spec::perms;
use crate::format::{Entry, Format, MAX_PHYS};
use crate::table::proofs::lemma_walk_leaf;
use crate::table::spec::{translates, walk, walk_wf};

verus! {

/// What a processor translates `gpa` to through memory `m` of hv's tables, `t` (`translated`), is
/// what hv's walk of `gpa` finds: the address at `gpa`'s offset in the walk's page, with the
/// page's permissions. That's EPT's step from the processor's walk to the format's, for a walk
/// that reads only well-formed entries, of a guest-physical address below 2^52, as they
/// architecturally are.
pub proof fn lemma_translated_walk(
    m: Map<u64, Seq<u64>>,
    eptp: u64,
    gpa: u64,
    t: EptTranslation,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        translated(m, eptp, gpa, t),
        walk_wf::<Ept>(m, eptrta(eptp), 4, gpa, max_leaf, max_phys),
        max_leaf <= 3,
        max_phys <= MAX_PHYS,
        gpa < 0x10_0000_0000_0000,
    ensures
        gpa < 0x1_0000_0000_0000,
        walk::<Ept>(m, eptrta(eptp), 4, gpa) matches Some(leaf) && translates(
            Some(leaf),
            gpa,
            ept_phys_addr(t, gpa) as int,
            leaf.attrs,
        ) && perms(leaf.attrs) == t.perms,
{
    let leaf = walk::<Ept>(m, eptrta(eptp), 4, gpa)->0;
    assert(mask(51, 48) == (u64::MAX >> 12u64) & (u64::MAX << 48u64));
    assert(gpa < 0x1_0000_0000_0000) by (bit_vector)
        requires
            gpa & ((u64::MAX >> 12u64) & (u64::MAX << 48u64)) == 0,
            gpa < 0x10_0000_0000_0000,
    ;
    lemma_walk_leaf::<Ept>(m, eptrta(eptp), 4, gpa, max_leaf, max_phys);
    lemma_translation(leaf);
    let (a, s) = (leaf.addr, t.size.offset(gpa));
    assert(ept_phys_addr(t, gpa) == a | s);
    if leaf.level == 1 {
        assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
        assert(a | (gpa & ((u64::MAX >> 52u64) & (u64::MAX << 0u64))) == a + gpa % 0x1000)
            by (bit_vector)
            requires
                a % 0x1000 == 0,
                a < 0x10_0000_0000_0000,
        ;
    } else if leaf.level == 2 {
        assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
        assert(a | (gpa & ((u64::MAX >> 43u64) & (u64::MAX << 0u64))) == a + gpa % 0x20_0000)
            by (bit_vector)
            requires
                a % 0x20_0000 == 0,
                a < 0x10_0000_0000_0000,
        ;
    } else {
        assert(mask(29, 0) == (u64::MAX >> 34u64) & (u64::MAX << 0u64));
        assert(a | (gpa & ((u64::MAX >> 34u64) & (u64::MAX << 0u64))) == a + gpa % 0x4000_0000)
            by (bit_vector)
            requires
                a % 0x4000_0000 == 0,
                a < 0x10_0000_0000_0000,
        ;
    }
}

/// The bound below which hardware's walks find frames, 2^MAXPHYADDR, is at most 2^52.
pub proof fn lemma_bound(maxphyaddr: u64, max_phys: u64)
    requires
        maxphyaddr <= 52,
        max_phys <= 1u64 << maxphyaddr,
    ensures
        max_phys <= MAX_PHYS,
{
    assert(1u64 << maxphyaddr <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            maxphyaddr <= 52,
    ;
}

/// The walks of `va` and of its low 48 bits, from `table` at `level`, read the same entries.
proof fn lemma_walk_low(
    m: Map<u64, Seq<u64>>,
    table: u64,
    level: nat,
    va: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        level <= 4,
    ensures
        walk::<Ept>(m, table, level, va & 0xffff_ffff_ffff) == walk::<Ept>(m, table, level, va),
        walk_wf::<Ept>(m, table, level, va & 0xffff_ffff_ffff, max_leaf, max_phys) == walk_wf::<
            Ept,
        >(m, table, level, va, max_leaf, max_phys),
    decreases level,
{
    if level > 0 {
        let x = va & 0xffff_ffff_ffff;
        assert((x >> 12u64) & 0x1ff == (va >> 12u64) & 0x1ff && (x >> 21u64) & 0x1ff == (va
            >> 21u64) & 0x1ff && (x >> 30u64) & 0x1ff == (va >> 30u64) & 0x1ff && (x >> 39u64)
            & 0x1ff == (va >> 39u64) & 0x1ff) by (bit_vector)
            requires
                x == va & 0xffff_ffff_ffff,
        ;
        assert(table_index(x, level) == table_index(va, level));
        let i = table_index(va, level) as int;
        if let Entry::Table { addr } = Ept::interp(m[table][i], level) {
            lemma_walk_low(m, addr, (level - 1) as nat, va, max_leaf, max_phys);
        }
    }
}

/// A translation that a walk of `va` finds, a walk of its low 48 bits finds too, below 2^52 and
/// with the same frame: a 4-level walk reads only those bits, and the offset in a page of up to
/// 1 GiB is among them.
pub proof fn lemma_low(
    m: Map<u64, Seq<u64>>,
    eptp: u64,
    va: u64,
    t: EptTranslation,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        translated(m, eptp, va, t),
        walk_wf::<Ept>(m, eptrta(eptp), 4, va, max_leaf, max_phys),
        max_leaf <= 3,
        max_phys <= MAX_PHYS,
    ensures
        ({
            let x = va & 0xffff_ffff_ffff;
            &&& x < 0x10_0000_0000_0000
            &&& translated(m, eptp, x, t)
            &&& walk_wf::<Ept>(m, eptrta(eptp), 4, x, max_leaf, max_phys)
            &&& frame_number(ept_phys_addr(t, x)) == frame_number(ept_phys_addr(t, va))
        }),
{
    let x = va & 0xffff_ffff_ffff;
    let root = eptrta(eptp);
    lemma_walk_low(m, root, 4, va, max_leaf, max_phys);
    assert(mask(51, 48) == (u64::MAX >> 12u64) & (u64::MAX << 48u64));
    assert(x < 0x10_0000_0000_0000 && x & ((u64::MAX >> 12u64) & (u64::MAX << 48u64)) == 0)
        by (bit_vector)
        requires
            x == va & 0xffff_ffff_ffff,
    ;
    let leaf = walk::<Ept>(m, root, 4, va)->0;
    lemma_walk_leaf::<Ept>(m, root, 4, va, max_leaf, max_phys);
    lemma_translation(leaf);
    if leaf.level == 1 {
        assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
        assert(x & ((u64::MAX >> 52u64) & (u64::MAX << 0u64)) == va & ((u64::MAX >> 52u64) & (
        u64::MAX << 0u64))) by (bit_vector)
            requires
                x == va & 0xffff_ffff_ffff,
        ;
    } else if leaf.level == 2 {
        assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
        assert(x & ((u64::MAX >> 43u64) & (u64::MAX << 0u64)) == va & ((u64::MAX >> 43u64) & (
        u64::MAX << 0u64))) by (bit_vector)
            requires
                x == va & 0xffff_ffff_ffff,
        ;
    } else {
        assert(mask(29, 0) == (u64::MAX >> 34u64) & (u64::MAX << 0u64));
        assert(x & ((u64::MAX >> 34u64) & (u64::MAX << 0u64)) == va & ((u64::MAX >> 34u64) & (
        u64::MAX << 0u64))) by (bit_vector)
            requires
                x == va & 0xffff_ffff_ffff,
        ;
    }
}

} // verus!
