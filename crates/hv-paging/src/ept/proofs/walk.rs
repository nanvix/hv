// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! EPT's step from a processor's walk to the format's: what a processor translates an address to
//! through hv's tables is what hv's walk of the address finds.

use vstd::prelude::*;

use hv_hwspec::bits::mask;
use hv_hwspec::ept::{EptTranslation, ept_phys_addr, eptrta};

use super::lemma_translation;
use crate::ept::Ept;
use crate::ept::cache::translated;
use crate::ept::spec::perms;
use crate::format::MAX_PHYS;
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

} // verus!
