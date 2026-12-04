// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about nested walks: a walk depends only on the entries that it reads, and it writes
//! nothing to tables whose entries already set the accessed and dirty bits that it would set; and
//! the bits of EXITINFO1 that the model describes.

use vstd::prelude::*;

use super::*;
use crate::bits::*;
use crate::table::*;

verus! {

/// The bits of EXITINFO1 that the model describes are 3_0000_001Fh, and `npf_exit_info1` sets
/// none of the others.
pub proof fn lemma_npf_info1_modeled(r: NptResult, kind: AccessKind, final_gpa: bool)
    ensures
        npf_info1_modeled() == 0x3_0000_001fu64,
        npf_exit_info1(r, kind, final_gpa) & !npf_info1_modeled() == 0,
{
    assert(mask(4, 0) == (u64::MAX >> 59u64) & (u64::MAX << 0u64));
    assert(mask(33, 32) == (u64::MAX >> 30u64) & (u64::MAX << 32u64));
    assert((u64::MAX >> 59u64) & (u64::MAX << 0u64) | (u64::MAX >> 30u64) & (u64::MAX << 32u64)
        == 0x3_0000_001fu64) by (bit_vector);
    let nested = nested_kind(kind, final_gpa);
    let p: u64 = if r is NotPresent {
        0
    } else {
        1
    };
    let rw: u64 = if nested is Write {
        2
    } else {
        0
    };
    let rsv: u64 = if r is Reserved {
        8
    } else {
        0
    };
    let id: u64 = if nested is Execute {
        0x10
    } else {
        0
    };
    let walk: u64 = if final_gpa {
        1u64 << 32
    } else {
        1u64 << 33
    };
    assert(npf_exit_info1(r, kind, final_gpa) == p | rw | 4 | rsv | id | walk);
    assert((p | rw | 4u64 | rsv | id | walk) & !0x3_0000_001fu64 == 0) by (bit_vector)
        requires
            p == 0 || p == 1,
            rw == 0 || rw == 2,
            rsv == 0 || rsv == 8,
            id == 0 || id == 0x10,
            walk == 1u64 << 32 || walk == 1u64 << 33,
    ;
}

/// A nested translation depends only on the entries that the walk reads, so writes to other
/// memory, such as a guest's writes to its own pages, never change it.
pub proof fn lemma_npt_walk_from_frame(
    m1: PhysMem,
    m2: PhysMem,
    caps: NptCaps,
    gpa: GuestPhysAddr,
    lvl: nat,
    t: PhysAddr,
    p: Perms,
)
    requires
        forall|addr: PhysAddr, at: nat| #[trigger]
            npt_walk_reads(m1, caps, gpa, lvl, t, addr, at) ==> m1(addr) == m2(addr),
    ensures
        npt_walk_from(m1, caps, gpa, lvl, t, p) == npt_walk_from(m2, caps, gpa, lvl, t, p),
    decreases lvl,
{
    let a = entry_addr(t, gpa, lvl);
    if lvl > 0 {
        assert(npt_walk_reads(m1, caps, gpa, lvl, t, a, lvl));
    }
    let e = m1(a);
    if lvl > 0 && npt_present(e) && !npt_reserved(caps, e, lvl) && !npt_is_leaf(e, lvl) {
        let (below, next) = ((lvl - 1) as nat, e & mask(51, 12));
        assert forall|addr: PhysAddr, at: nat| #[trigger]
            npt_walk_reads(m1, caps, gpa, below, next, addr, at) implies m1(addr) == m2(addr) by {
            assert(npt_walk_reads(m1, caps, gpa, lvl, t, addr, at));
        }
        lemma_npt_walk_from_frame(m1, m2, caps, gpa, below, next, p.and(npt_entry_perms(caps, e)));
    }
}

/// Nested walks write nothing to tables whose present entries already set the accessed bit, and
/// whose entries that map pages also set the dirty bit, as hv's nested tables do.
pub proof fn lemma_npt_preset_unwritten(
    before: PhysMem,
    after: PhysMem,
    caps: NptCaps,
    ncr3: u64,
    gpa: GuestPhysAddr,
)
    requires
        npt_walk_writes(before, after, caps, ncr3, gpa),
        forall|a: PhysAddr, at: nat| #[trigger]
            npt_walk_reads(before, caps, gpa, npt_levels(caps), ncr3, a, at) && npt_present(
                before(a),
            ) ==> before(a) & 0x20 != 0 && (npt_is_leaf(before(a), at) ==> before(a) & 0x40 != 0),
    ensures
        forall|a: PhysAddr| #![trigger after(a)] after(a) == before(a),
{
    assert forall|a: PhysAddr| #![trigger after(a)] after(a) == before(a) by {
        if after(a) != before(a) {
            let at = choose|at: nat| #[trigger]
                npt_walk_reads(before, caps, gpa, npt_levels(caps), ncr3, a, at) && npt_ad_update(
                    before(a),
                    at,
                    after(a),
                );
            let (b, f) = (before(a), after(a));
            let set: u64 = if npt_is_leaf(b, at) {
                0x60
            } else {
                0x20
            };
            assert(npt_present(b));
            assert(b & set == set) by {
                assert(b & 0x20 != 0 && b & 0x40 != 0 ==> b & 0x60u64 == 0x60u64) by (bit_vector);
                assert(b & 0x20 != 0 ==> b & 0x20u64 == 0x20u64) by (bit_vector);
            }
            assert(f & !set == b & !set && b & set & !f == 0 && b & set == set ==> f == b)
                by (bit_vector);
        }
    }
}

} // verus!
