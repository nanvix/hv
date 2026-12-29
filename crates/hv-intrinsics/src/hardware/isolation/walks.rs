// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `State::aux` keeps of the EPT walks from hv's guests' roots, and of what processors cache
//! of them, for two sets of frames, the tables' (`Labels`) and those that a root may reach
//! (`Labels::lands`): a walk from a root reads only entries in the tables' frames, and translates
//! to an address in a frame that the root may reach (`ept_root_ok`); and so does a walk that
//! resumes from a cached guest-physical mapping, and a cached combined mapping reaches such a
//! frame (`tlb_ok`). As no root may reach a frame of the tables, no guest writes them, and
//! memories that agree on them walk alike.

use vstd::prelude::*;

use super::agree_on;
use hv_hwspec::addr::{
    AccessKind, FrameNumber, GuestPhysAddr, Perms, PhysAddr, PhysMem, frame_number,
};
use hv_hwspec::bits::mask;
use hv_hwspec::ept::proofs::{ept_descends, ept_walk_reads, lemma_ept_walk_from_frame};
use hv_hwspec::ept::{
    EptCaps, EptResult, EptTranslation, ept_entry_perms, ept_is_leaf, ept_levels, ept_phys_addr,
    ept_walk, ept_walk_from, eptrta,
};
use hv_hwspec::table::{entry_addr, level_shift};
use hv_hwspec::tlb::proofs::{lemma_prefix_above, lemma_reaches, lemma_walk_through_cached};
use hv_hwspec::tlb::{
    CombinedCached, GuestPhysCached, TlbContext, TlbState, combined_may_cache, combined_usable,
    ept_may_cache, ept_may_translate, ept_walk_reaches, may_access, resume_from, tlb_evicts,
    tlb_fill, usable_for,
};

verus! {

/// Whether the walk of `gpa` that continues in the table at `table`, at `level`, reads only
/// entries in the frames in `tables`.
pub open spec fn ept_reads_within(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
) -> bool {
    forall|a: PhysAddr| #[trigger]
        ept_walk_reads(mem, caps, gpa, level, table, a) ==> tables.contains(frame_number(a))
}

/// Whether outcome `r` of translating `gpa` is an address in a frame in `lands`.
pub open spec fn ept_lands_in(r: EptResult, gpa: GuestPhysAddr, lands: ISet<FrameNumber>) -> bool {
    r matches EptResult::Translated(t) ==> lands.contains(frame_number(ept_phys_addr(t, gpa)))
}

/// Whether the walk of `gpa` that continues in the table at `table`, at `level`, with permissions
/// `perms`, keeps within the frames in `tables` and `lands`: it reads only entries in `tables`,
/// and translates to an address in `lands`.
pub open spec fn ept_walk_ok(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
) -> bool {
    &&& ept_reads_within(mem, caps, tables, gpa, level, table)
    &&& ept_lands_in(ept_walk_from(mem, caps, gpa, level, table, perms), gpa, lands)
}

/// Whether translating `gpa` from cached mapping `d`, if `d` covers it, keeps within the frames in
/// `tables` and `lands`: the walk that resumes below `d`'s entry reads only entries in `tables`,
/// and the outcome is an address in `lands`.
pub open spec fn gp_resume_ok(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    d: GuestPhysCached,
    gpa: GuestPhysAddr,
) -> bool {
    d.prefix == gpa >> level_shift(d.level) ==> {
        &&& !ept_is_leaf(d.entry, d.level) ==> ept_reads_within(
            mem,
            caps,
            tables,
            gpa,
            (d.level - 1) as nat,
            d.entry & mask(51, 12),
        )
        &&& ept_lands_in(resume_from(mem, caps, d, gpa), gpa, lands)
    }
}

/// Whether translating each address that cached mapping `d` covers keeps within the frames in
/// `tables` and `lands`.
pub open spec fn gp_ok(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    d: GuestPhysCached,
) -> bool {
    &&& 1 <= d.level <= 5
    &&& forall|gpa: GuestPhysAddr| #[trigger] gp_resume_ok(mem, caps, tables, lands, d, gpa)
}

/// Whether the walks from EPTP `eptp` keep within the frames in `tables` and `lands`, with 5
/// levels at most.
#[verifier::opaque]
pub open spec fn ept_root_ok(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    eptp: u64,
) -> bool {
    &&& ept_levels(eptp) <= 5
    &&& forall|gpa: GuestPhysAddr| #[trigger]
        ept_walk_ok(mem, caps, tables, lands, gpa, ept_levels(eptp), eptp, Perms::all())
}

/// Whether what `tlb` caches under the EPTRTA of `eptp` keeps within the frames in `tables` and
/// `lands`: each guest-physical mapping translates as `gp_ok` says, and each combined mapping
/// reaches a frame in `lands`.
#[verifier::opaque]
pub open spec fn tlb_ok(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: TlbState,
    eptp: u64,
) -> bool {
    &&& forall|d: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(d) && d.eptrta == eptrta(eptp) ==> gp_ok(
            mem,
            caps,
            tables,
            lands,
            d,
        )
    &&& forall|e: CombinedCached| #[trigger]
        tlb.combined.contains(e) && e.eptrta == eptrta(eptp) ==> lands.contains(
            frame_number(e.frame),
        )
}

/// A walk that reads only entries in `tables` reads the same entries in memories that agree on
/// them.
pub proof fn lemma_ept_reads_eq(
    m1: PhysMem,
    m2: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
)
    requires
        agree_on(m1, m2, tables),
        ept_reads_within(m1, caps, tables, gpa, level, table),
    ensures
        forall|a: PhysAddr|
            #![trigger ept_walk_reads(m1, caps, gpa, level, table, a)]
            #![trigger ept_walk_reads(m2, caps, gpa, level, table, a)]
            ept_walk_reads(m1, caps, gpa, level, table, a) == ept_walk_reads(
                m2,
                caps,
                gpa,
                level,
                table,
                a,
            ),
    decreases level,
{
    if level > 0 {
        let at = entry_addr(table, gpa, level);
        assert(ept_walk_reads(m1, caps, gpa, level, table, at));
        assert(m1(at) == m2(at));
        let below = (level - 1) as nat;
        let next = m1(at) & mask(51, 12);
        if ept_descends(caps, m1(at), level) {
            assert forall|a: PhysAddr| #[trigger]
                ept_walk_reads(m1, caps, gpa, below, next, a) implies tables.contains(
                frame_number(a),
            ) by {
                assert(ept_walk_reads(m1, caps, gpa, level, table, a));
            }
            lemma_ept_reads_eq(m1, m2, caps, tables, gpa, below, next);
            assert forall|a: PhysAddr|
                #![trigger ept_walk_reads(m1, caps, gpa, level, table, a)]
                #![trigger ept_walk_reads(m2, caps, gpa, level, table, a)]
                ept_walk_reads(m1, caps, gpa, level, table, a) == ept_walk_reads(
                    m2,
                    caps,
                    gpa,
                    level,
                    table,
                    a,
                ) by {
                assert(ept_walk_reads(m1, caps, gpa, below, next, a) == ept_walk_reads(
                    m2,
                    caps,
                    gpa,
                    below,
                    next,
                    a,
                ));
            }
        }
    }
}

/// A walk that keeps within `tables` and `lands` keeps within them, with the same outcome, in
/// memories that agree on `tables`.
pub proof fn lemma_ept_walk_transfer(
    m1: PhysMem,
    m2: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
)
    requires
        agree_on(m1, m2, tables),
        ept_walk_ok(m1, caps, tables, lands, gpa, level, table, perms),
    ensures
        ept_walk_ok(m2, caps, tables, lands, gpa, level, table, perms),
        ept_walk_from(m1, caps, gpa, level, table, perms) == ept_walk_from(
            m2,
            caps,
            gpa,
            level,
            table,
            perms,
        ),
{
    lemma_ept_reads_eq(m1, m2, caps, tables, gpa, level, table);
    lemma_ept_walk_from_frame(m1, m2, caps, gpa, level, table, perms);
}

/// A cached mapping whose translations keep within `tables` and `lands` keeps within them in
/// memories that agree on `tables`.
pub proof fn lemma_gp_ok_transfer(
    m1: PhysMem,
    m2: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    d: GuestPhysCached,
)
    requires
        agree_on(m1, m2, tables),
        gp_ok(m1, caps, tables, lands, d),
    ensures
        gp_ok(m2, caps, tables, lands, d),
{
    assert forall|gpa: GuestPhysAddr| #[trigger] gp_resume_ok(m2, caps, tables, lands, d, gpa) by {
        assert(gp_resume_ok(m1, caps, tables, lands, d, gpa));
        if d.prefix == gpa >> level_shift(d.level) && !ept_is_leaf(d.entry, d.level) {
            let (below, next) = ((d.level - 1) as nat, d.entry & mask(51, 12));
            lemma_ept_walk_transfer(m1, m2, caps, tables, lands, gpa, below, next, d.perms);
        }
    }
}

/// The walks from an EPTP that keep within `tables` and `lands` keep within them, with the same
/// outcomes, in memories that agree on `tables`.
pub proof fn lemma_ept_root_transfer(
    m1: PhysMem,
    m2: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    eptp: u64,
)
    requires
        agree_on(m1, m2, tables),
        ept_root_ok(m1, caps, tables, lands, eptp),
    ensures
        ept_root_ok(m2, caps, tables, lands, eptp),
        forall|gpa: GuestPhysAddr| #[trigger]
            ept_walk(m2, caps, eptp, gpa) == ept_walk(m1, caps, eptp, gpa),
{
    reveal(ept_root_ok);
    let levels = ept_levels(eptp);
    assert forall|gpa: GuestPhysAddr| #[trigger]
        ept_walk_ok(m2, caps, tables, lands, gpa, levels, eptp, Perms::all()) by {
        assert(ept_walk_ok(m1, caps, tables, lands, gpa, levels, eptp, Perms::all()));
        lemma_ept_walk_transfer(m1, m2, caps, tables, lands, gpa, levels, eptp, Perms::all());
    }
    assert forall|gpa: GuestPhysAddr| #[trigger]
        ept_walk(m2, caps, eptp, gpa) == ept_walk(m1, caps, eptp, gpa) by {
        assert(ept_walk_ok(m1, caps, tables, lands, gpa, levels, eptp, Perms::all()));
        lemma_ept_walk_transfer(m1, m2, caps, tables, lands, gpa, levels, eptp, Perms::all());
    }
}

/// What a processor caches under an EPTRTA keeps within `tables` and `lands` in memories that
/// agree on `tables`, if it does in one.
pub proof fn lemma_tlb_ok_transfer(
    m1: PhysMem,
    m2: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: TlbState,
    eptp: u64,
)
    requires
        agree_on(m1, m2, tables),
        tlb_ok(m1, caps, tables, lands, tlb, eptp),
    ensures
        tlb_ok(m2, caps, tables, lands, tlb, eptp),
{
    reveal(tlb_ok);
    assert forall|d: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(d) && d.eptrta == eptrta(eptp) implies gp_ok(
        m2,
        caps,
        tables,
        lands,
        d,
    ) by {
        lemma_gp_ok_transfer(m1, m2, caps, tables, lands, d);
    }
}

/// A walk that reached cached mapping `c` for one address, and that continues below `c`'s entry
/// for another address that `c` covers, reads each entry that a walk from `c`'s entry reads.
pub proof fn lemma_ept_reads_through(
    mem: PhysMem,
    caps: EptCaps,
    seen: GuestPhysAddr,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: GuestPhysCached,
    a: PhysAddr,
)
    requires
        ept_walk_reaches(mem, caps, seen, level, table, perms, c),
        level <= 5,
        c.prefix == gpa >> level_shift(c.level),
        !ept_is_leaf(c.entry, c.level),
        ept_walk_reads(mem, caps, gpa, (c.level - 1) as nat, c.entry & mask(51, 12), a),
    ensures
        ept_walk_reads(mem, caps, gpa, level, table, a),
    decreases level,
{
    lemma_reaches(mem, caps, seen, level, table, perms, c);
    lemma_prefix_above(seen, gpa, c.level, level);
    assert(entry_addr(table, gpa, level) == entry_addr(table, seen, level));
    if level > c.level {
        let entry = mem(entry_addr(table, seen, level));
        let next = entry & mask(51, 12);
        let perms = perms.and(ept_entry_perms(entry));
        lemma_ept_reads_through(mem, caps, seen, gpa, (level - 1) as nat, next, perms, c, a);
    }
}

/// A mapping that a walk from a root that keeps within `tables` and `lands` reaches keeps within
/// them.
proof fn lemma_gp_fill_root(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    eptp: u64,
    seen: GuestPhysAddr,
    c: GuestPhysCached,
)
    requires
        ept_walk_reaches(mem, caps, seen, ept_levels(eptp), eptp, Perms::all(), c),
        ept_root_ok(mem, caps, tables, lands, eptp),
    ensures
        gp_ok(mem, caps, tables, lands, c),
{
    reveal(ept_root_ok);
    let levels = ept_levels(eptp);
    lemma_reaches(mem, caps, seen, levels, eptp, Perms::all(), c);
    assert forall|gpa: GuestPhysAddr| #[trigger] gp_resume_ok(mem, caps, tables, lands, c, gpa) by {
        if c.prefix == gpa >> level_shift(c.level) {
            assert(ept_walk_ok(mem, caps, tables, lands, gpa, levels, eptp, Perms::all()));
            lemma_walk_through_cached(mem, caps, seen, gpa, levels, eptp, Perms::all(), c);
            if !ept_is_leaf(c.entry, c.level) {
                let (below, next) = ((c.level - 1) as nat, c.entry & mask(51, 12));
                assert forall|a: PhysAddr| #[trigger]
                    ept_walk_reads(mem, caps, gpa, below, next, a) implies tables.contains(
                    frame_number(a),
                ) by {
                    lemma_ept_reads_through(mem, caps, seen, gpa, levels, eptp, Perms::all(), c, a);
                }
            }
        }
    }
}

/// A mapping that a walk from a cached mapping `d` that keeps within `tables` and `lands` reaches
/// keeps within them.
proof fn lemma_gp_fill_cached(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    seen: GuestPhysAddr,
    c: GuestPhysCached,
    d: GuestPhysCached,
)
    requires
        gp_ok(mem, caps, tables, lands, d),
        d.prefix == seen >> level_shift(d.level),
        !ept_is_leaf(d.entry, d.level),
        ept_walk_reaches(mem, caps, seen, (d.level - 1) as nat, d.entry & mask(51, 12), d.perms, c),
    ensures
        gp_ok(mem, caps, tables, lands, c),
{
    let (below, next) = ((d.level - 1) as nat, d.entry & mask(51, 12));
    lemma_reaches(mem, caps, seen, below, next, d.perms, c);
    assert forall|gpa: GuestPhysAddr| #[trigger] gp_resume_ok(mem, caps, tables, lands, c, gpa) by {
        if c.prefix == gpa >> level_shift(c.level) {
            lemma_prefix_above(seen, gpa, c.level, d.level);
            assert(gp_resume_ok(mem, caps, tables, lands, d, gpa));
            lemma_walk_through_cached(mem, caps, seen, gpa, below, next, d.perms, c);
            if !ept_is_leaf(c.entry, c.level) {
                let (under, from) = ((c.level - 1) as nat, c.entry & mask(51, 12));
                assert forall|a: PhysAddr| #[trigger]
                    ept_walk_reads(mem, caps, gpa, under, from, a) implies tables.contains(
                    frame_number(a),
                ) by {
                    lemma_ept_reads_through(mem, caps, seen, gpa, below, next, d.perms, c, a);
                }
            }
        }
    }
}

/// A guest-physical mapping that a processor running with `eptp` may cache keeps within `tables`
/// and `lands`, if the walks from `eptp` and what it caches under `eptp`'s EPTRTA do.
pub proof fn lemma_gp_fill(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: TlbState,
    eptp: u64,
    c: GuestPhysCached,
)
    requires
        ept_may_cache(mem, caps, tlb.guest_phys, eptp, c),
        ept_root_ok(mem, caps, tables, lands, eptp),
        tlb_ok(mem, caps, tables, lands, tlb, eptp),
    ensures
        gp_ok(mem, caps, tables, lands, c),
{
    if exists|gpa: GuestPhysAddr|
        (ept_levels(eptp) == 5 || gpa & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
            mem,
            caps,
            gpa,
            ept_levels(eptp),
            eptp,
            Perms::all(),
            c,
        ) {
        let seen = choose|gpa: GuestPhysAddr|
            (ept_levels(eptp) == 5 || gpa & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
                mem,
                caps,
                gpa,
                ept_levels(eptp),
                eptp,
                Perms::all(),
                c,
            );
        lemma_gp_fill_root(mem, caps, tables, lands, eptp, seen, c);
    } else {
        let (seen, d) = choose|gpa: GuestPhysAddr, d: GuestPhysCached|
            #![trigger tlb.guest_phys.contains(d), usable_for(d, eptp, gpa)]
            tlb.guest_phys.contains(d) && usable_for(d, eptp, gpa) && !ept_is_leaf(d.entry, d.level)
                && ept_walk_reaches(
                mem,
                caps,
                gpa,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
                c,
            );
        reveal(tlb_ok);
        lemma_gp_fill_cached(mem, caps, tables, lands, seen, c, d);
    }
}

/// A processor running with `eptp` translates to an address in `lands`, if the walks from `eptp`
/// and what it caches under `eptp`'s EPTRTA keep within `tables` and `lands`.
pub proof fn lemma_ept_translate_in(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: TlbState,
    eptp: u64,
    gpa: GuestPhysAddr,
    r: EptResult,
)
    requires
        ept_may_translate(mem, caps, tlb.guest_phys, eptp, gpa, r),
        ept_root_ok(mem, caps, tables, lands, eptp),
        tlb_ok(mem, caps, tables, lands, tlb, eptp),
    ensures
        ept_lands_in(r, gpa, lands),
{
    reveal(ept_root_ok);
    reveal(tlb_ok);
    if r == ept_walk(mem, caps, eptp, gpa) {
        assert(ept_walk_ok(mem, caps, tables, lands, gpa, ept_levels(eptp), eptp, Perms::all()));
    } else {
        let c = choose|c: GuestPhysCached| #[trigger]
            tlb.guest_phys.contains(c) && usable_for(c, eptp, gpa) && r == resume_from(
                mem,
                caps,
                c,
                gpa,
            );
        assert(gp_resume_ok(mem, caps, tables, lands, c, gpa));
    }
}

/// A fill in context `ctx` keeps what a processor caches under the EPTRTA of `eptp` within
/// `tables` and `lands`, if the walks from `ctx`'s EPTP keep within them, and what it caches does
/// under both.
pub proof fn lemma_tlb_fill_ok(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    ctx: TlbContext,
    pre: TlbState,
    post: TlbState,
    eptp: u64,
)
    requires
        tlb_fill(mem, caps, ctx, pre, post),
        ept_root_ok(mem, caps, tables, lands, ctx.eptp),
        tlb_ok(mem, caps, tables, lands, pre, ctx.eptp),
        tlb_ok(mem, caps, tables, lands, pre, eptp),
    ensures
        tlb_ok(mem, caps, tables, lands, post, eptp),
{
    if exists|c: GuestPhysCached| #[trigger]
        ept_may_cache(mem, caps, pre.guest_phys, ctx.eptp, c) && post == (TlbState {
            guest_phys: pre.guest_phys.insert(c),
            ..pre
        }) {
        let c = choose|c: GuestPhysCached| #[trigger]
            ept_may_cache(mem, caps, pre.guest_phys, ctx.eptp, c) && post == TlbState {
                guest_phys: pre.guest_phys.insert(c),
                ..pre
            };
        lemma_gp_fill(mem, caps, tables, lands, pre, ctx.eptp, c);
        reveal(tlb_ok);
    } else {
        let c = choose|c: CombinedCached| #[trigger]
            combined_may_cache(mem, caps, pre, ctx, c) && post == TlbState {
                combined: pre.combined.insert(c),
                ..pre
            };
        let (gpa, t) = choose|gpa: GuestPhysAddr, t: EptTranslation| #[trigger]
            ept_may_translate(mem, caps, pre.guest_phys, ctx.eptp, gpa, EptResult::Translated(t))
                && frame_number(c.frame) == frame_number(ept_phys_addr(t, gpa)) && c.perms.within(
                t.perms,
            );
        lemma_ept_translate_in(
            mem,
            caps,
            tables,
            lands,
            pre,
            ctx.eptp,
            gpa,
            EptResult::Translated(t),
        );
        reveal(tlb_ok);
    }
}

/// An eviction keeps what a processor caches under an EPTRTA within `tables` and `lands`.
pub proof fn lemma_tlb_evicts_ok(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    pre: TlbState,
    post: TlbState,
    eptp: u64,
)
    requires
        tlb_evicts(pre, post),
        tlb_ok(mem, caps, tables, lands, pre, eptp),
    ensures
        tlb_ok(mem, caps, tables, lands, post, eptp),
{
    reveal(tlb_ok);
}

/// What an access by a processor in context `ctx` reaches is in `lands`, if the walks from
/// `ctx`'s EPTP, and what it caches under its EPTRTA, keep within `tables` and `lands`.
pub proof fn lemma_may_access_in(
    mem: PhysMem,
    caps: EptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: TlbState,
    ctx: TlbContext,
    a: PhysAddr,
    kind: AccessKind,
)
    requires
        may_access(mem, caps, tlb, ctx, a, kind),
        ept_root_ok(mem, caps, tables, lands, ctx.eptp),
        tlb_ok(mem, caps, tables, lands, tlb, ctx.eptp),
    ensures
        lands.contains(frame_number(a)),
{
    if exists|gpa: GuestPhysAddr, t: EptTranslation| #[trigger]
        ept_may_translate(mem, caps, tlb.guest_phys, ctx.eptp, gpa, EptResult::Translated(t))
            && t.perms.allows(kind) && frame_number(ept_phys_addr(t, gpa)) == frame_number(a) {
        let (gpa, t) = choose|gpa: GuestPhysAddr, t: EptTranslation| #[trigger]
            ept_may_translate(mem, caps, tlb.guest_phys, ctx.eptp, gpa, EptResult::Translated(t))
                && t.perms.allows(kind) && frame_number(ept_phys_addr(t, gpa)) == frame_number(a);
        lemma_ept_translate_in(
            mem,
            caps,
            tables,
            lands,
            tlb,
            ctx.eptp,
            gpa,
            EptResult::Translated(t),
        );
    } else {
        reveal(tlb_ok);
        let c = choose|c: CombinedCached| #[trigger]
            tlb.combined.contains(c) && combined_usable(c, ctx) && c.perms.allows(kind)
                && frame_number(c.frame) == frame_number(a);
        assert(c.eptrta == eptrta(ctx.eptp));
    }
}

} // verus!
