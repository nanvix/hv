// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about EPT translation.

use vstd::prelude::*;

use super::*;

verus! {

/// Whether a walk that reads `entry` at `level` goes on to read an entry below it.
pub open spec fn ept_descends(caps: EptCaps, entry: u64, level: nat) -> bool {
    ept_present(entry) && !ept_misconfigured(caps, entry, level) && !ept_is_leaf(entry, level)
}

/// Whether translating `gpa` from the table at `t`, at level `lvl`, reads the entry at `addr`.
pub open spec fn ept_walk_reads(
    mem: PhysMem,
    caps: EptCaps,
    gpa: GuestPhysAddr,
    lvl: nat,
    t: PhysAddr,
    addr: PhysAddr,
) -> bool
    decreases lvl,
{
    let at = entry_addr(t, gpa, lvl);
    let next = mem(at) & mask(51, 12);
    lvl > 0 && (at == addr || (ept_descends(caps, mem(at), lvl) && ept_walk_reads(
        mem,
        caps,
        gpa,
        (lvl - 1) as nat,
        next,
        addr,
    )))
}

/// A translation depends only on the entries that it reads, so writes to other memory, such as
/// a guest's writes to its own pages, never change it.
pub proof fn lemma_ept_walk_from_frame(
    m1: PhysMem,
    m2: PhysMem,
    caps: EptCaps,
    gpa: GuestPhysAddr,
    lvl: nat,
    t: PhysAddr,
    p: Perms,
)
    requires
        forall|addr: PhysAddr| #[trigger]
            ept_walk_reads(m1, caps, gpa, lvl, t, addr) ==> m1(addr) == m2(addr),
    ensures
        ept_walk_from(m1, caps, gpa, lvl, t, p) == ept_walk_from(m2, caps, gpa, lvl, t, p),
    decreases lvl,
{
    let at = entry_addr(t, gpa, lvl);
    if lvl > 0 {
        assert(ept_walk_reads(m1, caps, gpa, lvl, t, at));
    }
    if lvl > 0 && ept_descends(caps, m1(at), lvl) {
        let (below, next) = ((lvl - 1) as nat, m1(at) & mask(51, 12));
        assert forall|addr: PhysAddr| #[trigger]
            ept_walk_reads(m1, caps, gpa, below, next, addr) implies m1(addr) == m2(addr) by {
            assert(ept_walk_reads(m1, caps, gpa, lvl, t, addr));
        }
        let p = p.and(ept_entry_perms(m1(at)));
        lemma_ept_walk_from_frame(m1, m2, caps, gpa, below, next, p);
    }
}

} // verus!
