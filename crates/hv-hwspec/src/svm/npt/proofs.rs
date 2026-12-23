// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about nested walks: a walk depends only on the entries that it reads, and on the bits of
//! the guest-physical address within its reach, and it writes nothing to tables whose entries
//! already set the accessed and dirty bits that it would set; the bits of EXITINFO1 that the model
//! describes; and a nested walk is x64 paging's walk (`crate::paging`) on AMD's processors for a
//! user access.

use vstd::prelude::*;

use super::*;
use crate::bits::*;
use crate::paging::{
    PagingMode, Rights, WalkResult, entry_rights, levels, reserved_bit_set, walk_from,
};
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

/// At each level of a nested walk, `gpa` and its bits within the walk's reach select the same
/// entry.
pub proof fn lemma_entry_addr_within(caps: NptCaps, gpa: GuestPhysAddr, level: nat, table: PhysAddr)
    requires
        1 <= level <= npt_levels(caps),
    ensures
        entry_addr(table, npt_within(caps, gpa), level) == entry_addr(table, gpa, level),
{
    let r = npt_reach(caps);
    let s = level_shift(level);
    let m = mask((r - 1) as u64, 0);
    assert(m == (u64::MAX >> ((64 - r) as u64)) & (u64::MAX << 0u64));
    assert(((gpa & m) >> s) & 0x1ff == (gpa >> s) & 0x1ff) by (bit_vector)
        requires
            (r == 48 && s <= 39) || (r == 57 && s <= 48),
            m == (u64::MAX >> ((64 - r) as u64)) & (u64::MAX << 0u64),
    ;
}

/// A nested walk from the table at `table`, at `level`, ends alike for `gpa` and for its bits
/// within the walk's reach.
pub proof fn lemma_walk_from_within(
    mem: PhysMem,
    caps: NptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
)
    requires
        level <= npt_levels(caps),
    ensures
        npt_walk_from(mem, caps, npt_within(caps, gpa), level, table, perms) == npt_walk_from(
            mem,
            caps,
            gpa,
            level,
            table,
            perms,
        ),
    decreases level,
{
    if level > 0 {
        lemma_entry_addr_within(caps, gpa, level, table);
        let entry = mem(entry_addr(table, gpa, level));
        let perms = perms.and(npt_entry_perms(caps, entry));
        lemma_walk_from_within(mem, caps, gpa, (level - 1) as nat, entry & mask(51, 12), perms);
    }
}

/// A nested walk from the table at `table`, at `level`, reads the same entries for `gpa` and for
/// its bits within the walk's reach.
pub proof fn lemma_walk_reads_within(
    mem: PhysMem,
    caps: NptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    addr: PhysAddr,
    at: nat,
)
    requires
        level <= npt_levels(caps),
    ensures
        npt_walk_reads(mem, caps, npt_within(caps, gpa), level, table, addr, at) == npt_walk_reads(
            mem,
            caps,
            gpa,
            level,
            table,
            addr,
            at,
        ),
    decreases level,
{
    if level > 0 {
        lemma_entry_addr_within(caps, gpa, level, table);
        let entry = mem(entry_addr(table, gpa, level));
        lemma_walk_reads_within(mem, caps, gpa, (level - 1) as nat, entry & mask(51, 12), addr, at);
    }
}

/// A nested translation gives `gpa` and its bits within the walk's reach the same system-physical
/// address, since no page is larger than 1 GByte.
pub proof fn lemma_npt_phys_within(caps: NptCaps, t: NptTranslation, gpa: GuestPhysAddr)
    ensures
        npt_phys_addr(t, npt_within(caps, gpa)) == npt_phys_addr(t, gpa),
{
    let r = npt_reach(caps);
    let s = t.size.shift();
    let m = mask((r - 1) as u64, 0);
    let o = mask((s - 1) as u64, 0);
    assert(m == (u64::MAX >> ((64 - r) as u64)) & (u64::MAX << 0u64));
    assert(o == (u64::MAX >> ((64 - s) as u64)) & (u64::MAX << 0u64));
    assert(gpa & m & o == gpa & o) by (bit_vector)
        requires
            r == 48 || r == 57,
            12 <= s && s <= 30,
            m == (u64::MAX >> ((64 - r) as u64)) & (u64::MAX << 0u64),
            o == (u64::MAX >> ((64 - s) as u64)) & (u64::MAX << 0u64),
    ;
}

/// A nested walk uses only the bits of a guest-physical address within its reach: for `gpa` and for
/// those bits alone, it reads the same entries, ends alike, and gives the same system-physical
/// address. So whether the processor faults for an address beyond the reach or ignores its other
/// bits, the address reaches nothing that one within the reach doesn't.
pub proof fn lemma_npt_walk_within(mem: PhysMem, caps: NptCaps, ncr3: u64, gpa: GuestPhysAddr)
    ensures
        npt_within(caps, gpa) >> npt_reach(caps) == 0,
        gpa >> npt_reach(caps) == 0 ==> npt_within(caps, gpa) == gpa,
        npt_walk(mem, caps, ncr3, npt_within(caps, gpa)) == npt_walk(mem, caps, ncr3, gpa),
        npt_walk(mem, caps, ncr3, gpa) matches NptResult::Translated(t) ==> npt_phys_addr(
            t,
            npt_within(caps, gpa),
        ) == npt_phys_addr(t, gpa),
        forall|a: PhysAddr, at: nat| #[trigger]
            npt_walk_reads(mem, caps, npt_within(caps, gpa), npt_levels(caps), ncr3, a, at)
                == npt_walk_reads(mem, caps, gpa, npt_levels(caps), ncr3, a, at),
{
    let r = npt_reach(caps);
    let m = mask((r - 1) as u64, 0);
    assert(m == (u64::MAX >> ((64 - r) as u64)) & (u64::MAX << 0u64));
    assert((gpa & m) >> r == 0 && (gpa >> r == 0 ==> gpa & m == gpa)) by (bit_vector)
        requires
            r == 48 || r == 57,
            m == (u64::MAX >> ((64 - r) as u64)) & (u64::MAX << 0u64),
    ;
    lemma_walk_from_within(mem, caps, gpa, npt_levels(caps), ncr3, Perms::all());
    if let NptResult::Translated(t) = npt_walk(mem, caps, ncr3, gpa) {
        lemma_npt_phys_within(caps, t, gpa);
    }
    assert forall|a: PhysAddr, at: nat| #[trigger]
        npt_walk_reads(mem, caps, npt_within(caps, gpa), npt_levels(caps), ncr3, a, at)
            == npt_walk_reads(mem, caps, gpa, npt_levels(caps), ncr3, a, at) by {
        lemma_walk_reads_within(mem, caps, gpa, npt_levels(caps), ncr3, a, at);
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

/// The x64 paging mode whose walk a nested walk follows: the host's, with its 5-level paging,
/// EFER.NXE, physical address width, and 1-GByte pages, on AMD's processors. The controls of
/// supervisor accesses don't matter, since every nested access is a user access.
pub open spec fn npt_paging_mode(caps: NptCaps) -> PagingMode {
    PagingMode {
        la57: caps.la57,
        nxe: caps.nxe,
        wp: false,
        smep: false,
        smap: false,
        maxphyaddr: caps.phys_width,
        page_1g: caps.page_1g,
        amd: true,
    }
}

/// The accesses that x64 paging's rights `r` permit a user access (SDM Vol. 3A §5.6.1): any with
/// U/S, a write also with R/W, and, with EFER.NXE, an instruction fetch also without XD.
pub open spec fn user_perms(nxe: bool, r: Rights) -> Perms {
    Perms {
        read: r.user,
        write: r.user && r.writable,
        execute: r.user && !(nxe && r.execute_disable),
    }
}

/// Whether nested walk outcome `n` is x64 paging's walk outcome `w` for a user access: both fault
/// alike, or both translate to the same page, size, and PAT index, `n` with the permissions that
/// `w`'s rights give a user access.
pub open spec fn npt_follows(nxe: bool, n: NptResult, w: WalkResult) -> bool {
    match (n, w) {
        (NptResult::NotPresent, WalkResult::NotPresent) => true,
        (NptResult::Reserved, WalkResult::ReservedBit) => true,
        (NptResult::Translated(t), WalkResult::Translated(u)) => {
            &&& t.page == u.page
            &&& t.size == u.size
            &&& t.pat_index == u.pat_index
            &&& t.perms == user_perms(nxe, u.rights)
        },
        _ => false,
    }
}

/// A nested walk from the table at `t`, at `lvl`, follows x64 paging's walk from there with the
/// host's mode, AMD's, for a user access: `npt_reserved`'s bits 8:7 of a PML5E or PML4E are bit 7,
/// which the SDM reserves too, and bit 8, which AMD's mode adds (APM Vol. 2 Figures 5-19 and 5-20).
pub proof fn lemma_npt_walk_from_paging(
    mem: PhysMem,
    caps: NptCaps,
    gpa: GuestPhysAddr,
    lvl: nat,
    t: PhysAddr,
    p: Perms,
    r: Rights,
)
    requires
        p == user_perms(caps.nxe, r),
    ensures
        npt_follows(
            caps.nxe,
            npt_walk_from(mem, caps, gpa, lvl, t, p),
            walk_from(mem, npt_paging_mode(caps), gpa, lvl, t, r),
        ),
    decreases lvl,
{
    let a = entry_addr(t, gpa, lvl);
    let e = mem(a);
    let p2 = p.and(npt_entry_perms(caps, e));
    let r2 = r.and(entry_rights(e));
    assert(p2 == user_perms(caps.nxe, r2));
    if lvl > 0 {
        assert(mask(8, 7) == (u64::MAX >> 55u64) & (u64::MAX << 7u64));
        assert((e & ((u64::MAX >> 55u64) & (u64::MAX << 7u64)) != 0) == (e & (1u64 << 7u64) != 0
            || e & (1u64 << 8u64) != 0)) by (bit_vector);
        assert(npt_reserved(caps, e, lvl) == reserved_bit_set(npt_paging_mode(caps), e, lvl));
        if npt_present(e) && !npt_reserved(caps, e, lvl) && !npt_is_leaf(e, lvl) {
            lemma_npt_walk_from_paging(mem, caps, gpa, (lvl - 1) as nat, e & mask(51, 12), p2, r2);
        }
    }
}

/// The nested walk of `gpa` through the tables that N_CR3 `ncr3` locates follows x64 paging's walk
/// from CR3 = `ncr3` with the host's mode, AMD's, for a user access. x64 paging's `walk` also
/// checks that a linear address is canonical, which a guest-physical address needn't be, so this
/// follows its `walk_from`.
pub proof fn lemma_npt_walk_paging(mem: PhysMem, caps: NptCaps, ncr3: u64, gpa: GuestPhysAddr)
    ensures
        npt_follows(
            caps.nxe,
            npt_walk(mem, caps, ncr3, gpa),
            walk_from(
                mem,
                npt_paging_mode(caps),
                gpa,
                levels(npt_paging_mode(caps)),
                ncr3,
                Rights::unrestricted(),
            ),
        ),
{
    assert(Perms::all() == user_perms(caps.nxe, Rights::unrestricted()));
    lemma_npt_walk_from_paging(
        mem,
        caps,
        gpa,
        npt_levels(caps),
        ncr3,
        Perms::all(),
        Rights::unrestricted(),
    );
}

} // verus!
