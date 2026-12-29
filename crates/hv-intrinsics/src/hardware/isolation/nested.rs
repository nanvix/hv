// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `State::aux` keeps of the nested walks from hv's guests' roots, and of what processors
//! cache of them, for two sets of frames, the tables' (`Labels`) and those that a root may reach
//! (`Labels::lands`): a walk from a root reads only entries in the tables' frames, which set their
//! accessed flags, and their dirty flags if they map a page, and translates to an address in a
//! frame that the root may reach (`npt_root_ok`); and so does a walk that resumes from a nested
//! mapping cached under an ASID, and a guest-linear mapping cached under it reaches such a frame
//! (`svm_tlb_ok`). As no root may reach a frame of the tables, no guest writes them, not even by
//! the walks' updates of those flags, and memories that agree on them walk alike.

use vstd::prelude::*;

use super::agree_on;
use hv_hwspec::addr::{
    AccessKind, FrameNumber, GuestPhysAddr, Perms, PhysAddr, PhysMem, frame_number,
};
use hv_hwspec::bits::mask;
use hv_hwspec::svm::npt::proofs::lemma_npt_walk_from_frame;
use hv_hwspec::svm::npt::{
    NptCaps, NptResult, NptTranslation, npt_ad_update, npt_entry_perms, npt_is_leaf, npt_levels,
    npt_phys_addr, npt_present, npt_reach, npt_reserved, npt_walk, npt_walk_from, npt_walk_reads,
};
use hv_hwspec::svm::tlb::proofs::{lemma_npt_reaches, lemma_npt_walk_through_cached};
use hv_hwspec::svm::tlb::{
    LinearCached, NestedCached, SvmTlbContext, SvmTlbState, linear_may_cache, nested_usable,
    npt_may_cache, npt_may_translate, npt_resume_from, npt_walk_may_read, npt_walk_may_write,
    npt_walk_reaches, svm_may_access, svm_tlb_evicts, svm_tlb_fill,
};
use hv_hwspec::table::{entry_addr, level_shift};
use hv_hwspec::tlb::proofs::lemma_prefix_above;

verus! {

/// Whether entry `e`, which a nested walk reads at `level`, sets its accessed flag, and its dirty
/// flag if it maps a page, if it's present, so that the walk's updates of those flags
/// (`npt_ad_update`) leave it as it is.
pub open spec fn npt_preset(e: u64, level: nat) -> bool {
    npt_present(e) ==> e & 0x20 != 0 && (npt_is_leaf(e, level) ==> e & 0x40 != 0)
}

/// Whether the nested walk of `gpa` that continues in the table at `table`, at `level`, reads only
/// entries in the frames in `tables`, each preset as `npt_preset` says.
pub open spec fn npt_reads_ok(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
) -> bool {
    forall|a: PhysAddr, at: nat| #[trigger]
        npt_walk_reads(mem, caps, gpa, level, table, a, at) ==> tables.contains(frame_number(a))
            && npt_preset(mem(a), at)
}

/// Whether outcome `r` of translating `gpa` is an address in a frame in `lands`.
pub open spec fn npt_lands_in(r: NptResult, gpa: GuestPhysAddr, lands: ISet<FrameNumber>) -> bool {
    r matches NptResult::Translated(t) ==> lands.contains(frame_number(npt_phys_addr(t, gpa)))
}

/// Whether the nested walk of `gpa` that continues in the table at `table`, at `level`, with
/// permissions `perms`, keeps within the frames in `tables` and `lands`: it reads only preset
/// entries in `tables`, and translates to an address in `lands`.
pub open spec fn npt_walk_ok(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
) -> bool {
    &&& npt_reads_ok(mem, caps, tables, gpa, level, table)
    &&& npt_lands_in(npt_walk_from(mem, caps, gpa, level, table, perms), gpa, lands)
}

/// Whether translating `gpa` from nested mapping `d`, if `d` covers it, keeps within the frames in
/// `tables` and `lands`: the walk that resumes below `d`'s entry reads only preset entries in
/// `tables`, and the outcome is an address in `lands`.
pub open spec fn nested_resume_ok(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    d: NestedCached,
    gpa: GuestPhysAddr,
) -> bool {
    d.prefix == gpa >> level_shift(d.level) ==> {
        &&& !npt_is_leaf(d.entry, d.level) ==> npt_reads_ok(
            mem,
            caps,
            tables,
            gpa,
            (d.level - 1) as nat,
            d.entry & mask(51, 12),
        )
        &&& npt_lands_in(npt_resume_from(mem, caps, d, gpa), gpa, lands)
    }
}

/// Whether translating each address that nested mapping `d` covers keeps within the frames in
/// `tables` and `lands`.
pub open spec fn nested_ok(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    d: NestedCached,
) -> bool {
    &&& 1 <= d.level <= 5
    &&& forall|gpa: GuestPhysAddr| #[trigger] nested_resume_ok(mem, caps, tables, lands, d, gpa)
}

/// Whether the nested walks from N_CR3 `ncr3` keep within the frames in `tables` and `lands`.
#[verifier::opaque]
pub open spec fn npt_root_ok(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    ncr3: u64,
) -> bool {
    forall|gpa: GuestPhysAddr| #[trigger]
        npt_walk_ok(mem, caps, tables, lands, gpa, npt_levels(caps), ncr3, Perms::all())
}

/// Whether what `tlb` caches under ASID `asid` keeps within the frames in `tables` and `lands`:
/// each nested mapping translates as `nested_ok` says, and each guest-linear mapping reaches a
/// frame in `lands`.
#[verifier::opaque]
pub open spec fn svm_tlb_ok(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: SvmTlbState,
    asid: u32,
) -> bool {
    &&& forall|d: NestedCached| #[trigger]
        tlb.nested.contains(d) && d.asid == asid ==> nested_ok(mem, caps, tables, lands, d)
    &&& forall|e: LinearCached| #[trigger]
        tlb.linear.contains(e) && e.asid == asid ==> lands.contains(frame_number(e.frame))
}

/// A nested walk that reads only entries in `tables` reads the same entries in memories that
/// agree on them.
pub proof fn lemma_npt_reads_eq(
    m1: PhysMem,
    m2: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
)
    requires
        agree_on(m1, m2, tables),
        npt_reads_ok(m1, caps, tables, gpa, level, table),
    ensures
        forall|a: PhysAddr, at: nat|
            #![trigger npt_walk_reads(m1, caps, gpa, level, table, a, at)]
            #![trigger npt_walk_reads(m2, caps, gpa, level, table, a, at)]
            npt_walk_reads(m1, caps, gpa, level, table, a, at) == npt_walk_reads(
                m2,
                caps,
                gpa,
                level,
                table,
                a,
                at,
            ),
    decreases level,
{
    if level > 0 {
        let here = entry_addr(table, gpa, level);
        assert(npt_walk_reads(m1, caps, gpa, level, table, here, level));
        assert(m1(here) == m2(here));
        let e = m1(here);
        let below = (level - 1) as nat;
        let next = e & mask(51, 12);
        if npt_present(e) && !npt_reserved(caps, e, level) && !npt_is_leaf(e, level) {
            assert forall|a: PhysAddr, at: nat| #[trigger]
                npt_walk_reads(m1, caps, gpa, below, next, a, at) implies tables.contains(
                frame_number(a),
            ) && npt_preset(m1(a), at) by {
                assert(npt_walk_reads(m1, caps, gpa, level, table, a, at));
            }
            lemma_npt_reads_eq(m1, m2, caps, tables, gpa, below, next);
            assert forall|a: PhysAddr, at: nat|
                #![trigger npt_walk_reads(m1, caps, gpa, level, table, a, at)]
                #![trigger npt_walk_reads(m2, caps, gpa, level, table, a, at)]
                npt_walk_reads(m1, caps, gpa, level, table, a, at) == npt_walk_reads(
                    m2,
                    caps,
                    gpa,
                    level,
                    table,
                    a,
                    at,
                ) by {
                assert(npt_walk_reads(m1, caps, gpa, below, next, a, at) == npt_walk_reads(
                    m2,
                    caps,
                    gpa,
                    below,
                    next,
                    a,
                    at,
                ));
            }
        }
    }
}

/// A nested walk that keeps within `tables` and `lands` keeps within them, with the same outcome,
/// in memories that agree on `tables`.
pub proof fn lemma_npt_walk_transfer(
    m1: PhysMem,
    m2: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
)
    requires
        agree_on(m1, m2, tables),
        npt_walk_ok(m1, caps, tables, lands, gpa, level, table, perms),
    ensures
        npt_walk_ok(m2, caps, tables, lands, gpa, level, table, perms),
        npt_walk_from(m1, caps, gpa, level, table, perms) == npt_walk_from(
            m2,
            caps,
            gpa,
            level,
            table,
            perms,
        ),
{
    lemma_npt_reads_eq(m1, m2, caps, tables, gpa, level, table);
    lemma_npt_walk_from_frame(m1, m2, caps, gpa, level, table, perms);
}

/// A nested mapping whose translations keep within `tables` and `lands` keeps within them in
/// memories that agree on `tables`.
pub proof fn lemma_nested_ok_transfer(
    m1: PhysMem,
    m2: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    d: NestedCached,
)
    requires
        agree_on(m1, m2, tables),
        nested_ok(m1, caps, tables, lands, d),
    ensures
        nested_ok(m2, caps, tables, lands, d),
{
    assert forall|gpa: GuestPhysAddr| #[trigger]
        nested_resume_ok(m2, caps, tables, lands, d, gpa) by {
        assert(nested_resume_ok(m1, caps, tables, lands, d, gpa));
        if d.prefix == gpa >> level_shift(d.level) && !npt_is_leaf(d.entry, d.level) {
            let (below, next) = ((d.level - 1) as nat, d.entry & mask(51, 12));
            lemma_npt_walk_transfer(m1, m2, caps, tables, lands, gpa, below, next, d.perms);
        }
    }
}

/// The nested walks from an N_CR3 that keep within `tables` and `lands` keep within them, with
/// the same outcomes, in memories that agree on `tables`.
pub proof fn lemma_npt_root_transfer(
    m1: PhysMem,
    m2: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    ncr3: u64,
)
    requires
        agree_on(m1, m2, tables),
        npt_root_ok(m1, caps, tables, lands, ncr3),
    ensures
        npt_root_ok(m2, caps, tables, lands, ncr3),
        forall|gpa: GuestPhysAddr| #[trigger]
            npt_walk(m2, caps, ncr3, gpa) == npt_walk(m1, caps, ncr3, gpa),
{
    reveal(npt_root_ok);
    let levels = npt_levels(caps);
    assert forall|gpa: GuestPhysAddr| #[trigger]
        npt_walk_ok(m2, caps, tables, lands, gpa, levels, ncr3, Perms::all()) by {
        assert(npt_walk_ok(m1, caps, tables, lands, gpa, levels, ncr3, Perms::all()));
        lemma_npt_walk_transfer(m1, m2, caps, tables, lands, gpa, levels, ncr3, Perms::all());
    }
    assert forall|gpa: GuestPhysAddr| #[trigger]
        npt_walk(m2, caps, ncr3, gpa) == npt_walk(m1, caps, ncr3, gpa) by {
        assert(npt_walk_ok(m1, caps, tables, lands, gpa, levels, ncr3, Perms::all()));
        lemma_npt_walk_transfer(m1, m2, caps, tables, lands, gpa, levels, ncr3, Perms::all());
    }
}

/// What a processor caches for guests under ASID `asid` keeps within `tables` and `lands` in
/// memories that agree on `tables`, if it does in one.
pub proof fn lemma_svm_tlb_ok_transfer(
    m1: PhysMem,
    m2: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: SvmTlbState,
    asid: u32,
)
    requires
        agree_on(m1, m2, tables),
        svm_tlb_ok(m1, caps, tables, lands, tlb, asid),
    ensures
        svm_tlb_ok(m2, caps, tables, lands, tlb, asid),
{
    reveal(svm_tlb_ok);
    assert forall|d: NestedCached| #[trigger]
        tlb.nested.contains(d) && d.asid == asid implies nested_ok(m2, caps, tables, lands, d) by {
        lemma_nested_ok_transfer(m1, m2, caps, tables, lands, d);
    }
}

/// What a processor that caches nothing for guests caches keeps within any frames, under any ASID.
pub proof fn lemma_svm_tlb_empty_ok(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: SvmTlbState,
    asid: u32,
)
    requires
        forall|d: NestedCached| !(#[trigger] tlb.nested.contains(d)),
        forall|e: LinearCached| !(#[trigger] tlb.linear.contains(e)),
    ensures
        svm_tlb_ok(mem, caps, tables, lands, tlb, asid),
{
    reveal(svm_tlb_ok);
}

/// A nested walk that reached nested mapping `c` for one address, and that continues below `c`'s
/// entry for another address that `c` covers, reads each entry that a walk from `c`'s entry reads,
/// at the same level.
pub proof fn lemma_npt_reads_through(
    mem: PhysMem,
    caps: NptCaps,
    seen: GuestPhysAddr,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: NestedCached,
    a: PhysAddr,
    at: nat,
)
    requires
        npt_walk_reaches(mem, caps, seen, level, table, perms, c),
        level <= 5,
        c.prefix == gpa >> level_shift(c.level),
        !npt_is_leaf(c.entry, c.level),
        npt_walk_reads(mem, caps, gpa, (c.level - 1) as nat, c.entry & mask(51, 12), a, at),
    ensures
        npt_walk_reads(mem, caps, gpa, level, table, a, at),
    decreases level,
{
    lemma_npt_reaches(mem, caps, seen, level, table, perms, c);
    lemma_prefix_above(seen, gpa, c.level, level);
    assert(entry_addr(table, gpa, level) == entry_addr(table, seen, level));
    if level > c.level {
        let entry = mem(entry_addr(table, seen, level));
        let next = entry & mask(51, 12);
        let perms = perms.and(npt_entry_perms(caps, entry));
        lemma_npt_reads_through(mem, caps, seen, gpa, (level - 1) as nat, next, perms, c, a, at);
    }
}

/// A nested mapping that a walk from a root that keeps within `tables` and `lands` reaches keeps
/// within them.
proof fn lemma_nested_fill_root(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    ncr3: u64,
    seen: GuestPhysAddr,
    c: NestedCached,
)
    requires
        npt_walk_reaches(mem, caps, seen, npt_levels(caps), ncr3, Perms::all(), c),
        npt_root_ok(mem, caps, tables, lands, ncr3),
    ensures
        nested_ok(mem, caps, tables, lands, c),
{
    reveal(npt_root_ok);
    let levels = npt_levels(caps);
    lemma_npt_reaches(mem, caps, seen, levels, ncr3, Perms::all(), c);
    assert forall|gpa: GuestPhysAddr| #[trigger]
        nested_resume_ok(mem, caps, tables, lands, c, gpa) by {
        if c.prefix == gpa >> level_shift(c.level) {
            assert(npt_walk_ok(mem, caps, tables, lands, gpa, levels, ncr3, Perms::all()));
            lemma_npt_walk_through_cached(mem, caps, seen, gpa, levels, ncr3, Perms::all(), c);
            if !npt_is_leaf(c.entry, c.level) {
                let (below, next) = ((c.level - 1) as nat, c.entry & mask(51, 12));
                assert forall|a: PhysAddr, at: nat| #[trigger]
                    npt_walk_reads(mem, caps, gpa, below, next, a, at) implies tables.contains(
                    frame_number(a),
                ) && npt_preset(mem(a), at) by {
                    lemma_npt_reads_through(
                        mem,
                        caps,
                        seen,
                        gpa,
                        levels,
                        ncr3,
                        Perms::all(),
                        c,
                        a,
                        at,
                    );
                }
            }
        }
    }
}

/// A nested mapping that a walk from a cached nested mapping `d` that keeps within `tables` and
/// `lands` reaches keeps within them.
proof fn lemma_nested_fill_cached(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    seen: GuestPhysAddr,
    c: NestedCached,
    d: NestedCached,
)
    requires
        nested_ok(mem, caps, tables, lands, d),
        d.prefix == seen >> level_shift(d.level),
        !npt_is_leaf(d.entry, d.level),
        npt_walk_reaches(mem, caps, seen, (d.level - 1) as nat, d.entry & mask(51, 12), d.perms, c),
    ensures
        nested_ok(mem, caps, tables, lands, c),
{
    let (below, next) = ((d.level - 1) as nat, d.entry & mask(51, 12));
    lemma_npt_reaches(mem, caps, seen, below, next, d.perms, c);
    assert forall|gpa: GuestPhysAddr| #[trigger]
        nested_resume_ok(mem, caps, tables, lands, c, gpa) by {
        if c.prefix == gpa >> level_shift(c.level) {
            lemma_prefix_above(seen, gpa, c.level, d.level);
            assert(nested_resume_ok(mem, caps, tables, lands, d, gpa));
            lemma_npt_walk_through_cached(mem, caps, seen, gpa, below, next, d.perms, c);
            if !npt_is_leaf(c.entry, c.level) {
                let (under, from) = ((c.level - 1) as nat, c.entry & mask(51, 12));
                assert forall|a: PhysAddr, at: nat| #[trigger]
                    npt_walk_reads(mem, caps, gpa, under, from, a, at) implies tables.contains(
                    frame_number(a),
                ) && npt_preset(mem(a), at) by {
                    lemma_npt_reads_through(mem, caps, seen, gpa, below, next, d.perms, c, a, at);
                }
            }
        }
    }
}

/// A nested mapping that a processor running a guest in context `ctx` may cache keeps within
/// `tables` and `lands`, if the walks from `ctx`'s N_CR3 and what the processor caches do.
pub proof fn lemma_nested_fill(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    c: NestedCached,
)
    requires
        npt_may_cache(mem, caps, tlb.nested, ctx, c),
        npt_root_ok(mem, caps, tables, lands, ctx.ncr3),
        svm_tlb_ok(mem, caps, tables, lands, tlb, ctx.asid),
    ensures
        nested_ok(mem, caps, tables, lands, c),
{
    if exists|gpa: GuestPhysAddr|
        gpa >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
            mem,
            caps,
            gpa,
            npt_levels(caps),
            ctx.ncr3,
            Perms::all(),
            c,
        ) {
        let seen = choose|gpa: GuestPhysAddr|
            gpa >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
                mem,
                caps,
                gpa,
                npt_levels(caps),
                ctx.ncr3,
                Perms::all(),
                c,
            );
        lemma_nested_fill_root(mem, caps, tables, lands, ctx.ncr3, seen, c);
    } else {
        let (seen, d) = choose|gpa: GuestPhysAddr, d: NestedCached|
            #![trigger tlb.nested.contains(d), nested_usable(d, ctx.asid, gpa)]
            tlb.nested.contains(d) && nested_usable(d, ctx.asid, gpa) && !npt_is_leaf(
                d.entry,
                d.level,
            ) && npt_walk_reaches(
                mem,
                caps,
                gpa,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
                c,
            );
        reveal(svm_tlb_ok);
        lemma_nested_fill_cached(mem, caps, tables, lands, seen, c, d);
    }
}

/// A processor running a guest in context `ctx` translates to an address in `lands`, if the walks
/// from `ctx`'s N_CR3 and what it caches keep within `tables` and `lands`.
pub proof fn lemma_npt_translate_in(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    r: NptResult,
)
    requires
        npt_may_translate(mem, caps, tlb.nested, ctx, gpa, r),
        npt_root_ok(mem, caps, tables, lands, ctx.ncr3),
        svm_tlb_ok(mem, caps, tables, lands, tlb, ctx.asid),
    ensures
        npt_lands_in(r, gpa, lands),
{
    reveal(npt_root_ok);
    reveal(svm_tlb_ok);
    if r == npt_walk(mem, caps, ctx.ncr3, gpa) {
        assert(npt_walk_ok(
            mem,
            caps,
            tables,
            lands,
            gpa,
            npt_levels(caps),
            ctx.ncr3,
            Perms::all(),
        ));
    } else {
        let c = choose|c: NestedCached| #[trigger]
            tlb.nested.contains(c) && nested_usable(c, ctx.asid, gpa) && r == npt_resume_from(
                mem,
                caps,
                c,
                gpa,
            );
        assert(nested_resume_ok(mem, caps, tables, lands, c, gpa));
    }
}

/// A fill in context `ctx` keeps what a processor caches for guests under ASID `asid` within
/// `tables` and `lands`, if the walks from `ctx`'s N_CR3, and what it caches under `ctx`'s ASID,
/// keep within `tables` and `lands_ctx`, which is `lands` if `asid` is `ctx`'s, and what it caches
/// under `asid` keeps within `tables` and `lands`.
pub proof fn lemma_svm_tlb_fill_ok(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands_ctx: ISet<FrameNumber>,
    lands: ISet<FrameNumber>,
    ctx: SvmTlbContext,
    pre: SvmTlbState,
    post: SvmTlbState,
    asid: u32,
)
    requires
        svm_tlb_fill(mem, caps, ctx, pre, post),
        npt_root_ok(mem, caps, tables, lands_ctx, ctx.ncr3),
        svm_tlb_ok(mem, caps, tables, lands_ctx, pre, ctx.asid),
        svm_tlb_ok(mem, caps, tables, lands, pre, asid),
        asid == ctx.asid ==> lands == lands_ctx,
    ensures
        svm_tlb_ok(mem, caps, tables, lands, post, asid),
{
    if asid == ctx.asid {
        lemma_svm_tlb_fill_same(mem, caps, tables, lands, ctx, pre, post, asid);
    } else {
        reveal(svm_tlb_ok);
        if exists|c: NestedCached| #[trigger]
            npt_may_cache(mem, caps, pre.nested, ctx, c) && post == (SvmTlbState {
                nested: pre.nested.insert(c),
                ..pre
            }) {
            let c = choose|c: NestedCached| #[trigger]
                npt_may_cache(mem, caps, pre.nested, ctx, c) && post == SvmTlbState {
                    nested: pre.nested.insert(c),
                    ..pre
                };
            assert(c.asid == ctx.asid);
        } else {
            let c = choose|c: LinearCached| #[trigger]
                linear_may_cache(mem, caps, pre, ctx, c) && post == SvmTlbState {
                    linear: pre.linear.insert(c),
                    ..pre
                };
            assert(c.asid == ctx.asid);
        }
    }
}

/// `lemma_svm_tlb_fill_ok`, with the same frames for both ASIDs.
proof fn lemma_svm_tlb_fill_same(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    ctx: SvmTlbContext,
    pre: SvmTlbState,
    post: SvmTlbState,
    asid: u32,
)
    requires
        svm_tlb_fill(mem, caps, ctx, pre, post),
        npt_root_ok(mem, caps, tables, lands, ctx.ncr3),
        svm_tlb_ok(mem, caps, tables, lands, pre, ctx.asid),
        svm_tlb_ok(mem, caps, tables, lands, pre, asid),
    ensures
        svm_tlb_ok(mem, caps, tables, lands, post, asid),
{
    if exists|c: NestedCached| #[trigger]
        npt_may_cache(mem, caps, pre.nested, ctx, c) && post == (SvmTlbState {
            nested: pre.nested.insert(c),
            ..pre
        }) {
        let c = choose|c: NestedCached| #[trigger]
            npt_may_cache(mem, caps, pre.nested, ctx, c) && post == SvmTlbState {
                nested: pre.nested.insert(c),
                ..pre
            };
        lemma_nested_fill(mem, caps, tables, lands, pre, ctx, c);
        reveal(svm_tlb_ok);
    } else {
        let c = choose|c: LinearCached| #[trigger]
            linear_may_cache(mem, caps, pre, ctx, c) && post == SvmTlbState {
                linear: pre.linear.insert(c),
                ..pre
            };
        let (gpa, t) = choose|gpa: GuestPhysAddr, t: NptTranslation| #[trigger]
            npt_may_translate(mem, caps, pre.nested, ctx, gpa, NptResult::Translated(t)) && gpa
                >> npt_reach(caps) == 0 && frame_number(c.frame) == frame_number(
                npt_phys_addr(t, gpa),
            ) && c.perms.within(t.perms);
        lemma_npt_translate_in(mem, caps, tables, lands, pre, ctx, gpa, NptResult::Translated(t));
        reveal(svm_tlb_ok);
    }
}

/// An eviction keeps what a processor caches for guests under ASID `asid` within `tables` and
/// `lands`.
pub proof fn lemma_svm_tlb_evicts_ok(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    pre: SvmTlbState,
    post: SvmTlbState,
    asid: u32,
)
    requires
        svm_tlb_evicts(pre, post),
        svm_tlb_ok(mem, caps, tables, lands, pre, asid),
    ensures
        svm_tlb_ok(mem, caps, tables, lands, post, asid),
{
    reveal(svm_tlb_ok);
}

/// What an access by a processor running a guest in context `ctx` reaches is in `lands`, if the
/// walks from `ctx`'s N_CR3, and what it caches, keep within `tables` and `lands`.
pub proof fn lemma_svm_may_access_in(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    a: PhysAddr,
    kind: AccessKind,
)
    requires
        svm_may_access(mem, caps, tlb, ctx, a, kind),
        npt_root_ok(mem, caps, tables, lands, ctx.ncr3),
        svm_tlb_ok(mem, caps, tables, lands, tlb, ctx.asid),
    ensures
        lands.contains(frame_number(a)),
{
    if exists|gpa: GuestPhysAddr, t: NptTranslation| #[trigger]
        npt_may_translate(mem, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)) && gpa
            >> npt_reach(caps) == 0 && t.perms.allows(kind) && frame_number(npt_phys_addr(t, gpa))
            == frame_number(a) {
        let (gpa, t) = choose|gpa: GuestPhysAddr, t: NptTranslation| #[trigger]
            npt_may_translate(mem, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)) && gpa
                >> npt_reach(caps) == 0 && t.perms.allows(kind) && frame_number(
                npt_phys_addr(t, gpa),
            ) == frame_number(a);
        lemma_npt_translate_in(mem, caps, tables, lands, tlb, ctx, gpa, NptResult::Translated(t));
    } else {
        reveal(svm_tlb_ok);
        let c = choose|c: LinearCached| #[trigger]
            tlb.linear.contains(c) && c.asid == ctx.asid && c.perms.allows(kind) && frame_number(
                c.frame,
            ) == frame_number(a);
        assert(tlb.linear.contains(c));
    }
}

/// A nested walk's update of the accessed and dirty flags of an entry, by a processor running a
/// guest in context `ctx`, leaves the entry as it is, if the walks from `ctx`'s N_CR3, and what
/// the processor caches, keep within `tables` and `lands`.
pub proof fn lemma_npt_walk_may_write_keeps(
    mem: PhysMem,
    caps: NptCaps,
    tables: Set<FrameNumber>,
    lands: ISet<FrameNumber>,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    a: PhysAddr,
    v: u64,
)
    requires
        npt_walk_may_write(mem, caps, tlb.nested, ctx, a, v),
        npt_root_ok(mem, caps, tables, lands, ctx.ncr3),
        svm_tlb_ok(mem, caps, tables, lands, tlb, ctx.asid),
    ensures
        v == mem(a),
{
    let (gpa, at) = choose|gpa: GuestPhysAddr, at: nat| #[trigger]
        npt_walk_may_read(mem, caps, tlb.nested, ctx, gpa, a, at) && gpa >> npt_reach(caps) == 0
            && npt_ad_update(mem(a), at, v);
    if npt_walk_reads(mem, caps, gpa, npt_levels(caps), ctx.ncr3, a, at) {
        reveal(npt_root_ok);
        assert(npt_walk_ok(
            mem,
            caps,
            tables,
            lands,
            gpa,
            npt_levels(caps),
            ctx.ncr3,
            Perms::all(),
        ));
    } else {
        let c = choose|c: NestedCached| #[trigger]
            tlb.nested.contains(c) && nested_usable(c, ctx.asid, gpa) && !npt_is_leaf(
                c.entry,
                c.level,
            ) && npt_walk_reads(
                mem,
                caps,
                gpa,
                (c.level - 1) as nat,
                c.entry & mask(51, 12),
                a,
                at,
            );
        reveal(svm_tlb_ok);
        assert(nested_resume_ok(mem, caps, tables, lands, c, gpa));
    }
    let b = mem(a);
    assert(npt_preset(b, at));
    let set: u64 = if npt_is_leaf(b, at) {
        0x60
    } else {
        0x20
    };
    if npt_present(b) {
        assert(b & set == set) by {
            assert(b & 0x20 != 0 && b & 0x40 != 0 ==> b & 0x60u64 == 0x60u64) by (bit_vector);
            assert(b & 0x20 != 0 ==> b & 0x20u64 == 0x20u64) by (bit_vector);
        }
        assert(v & !set == b & !set && b & set & !v == 0 && b & set == set ==> v == b)
            by (bit_vector);
    }
}

} // verus!
