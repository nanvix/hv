// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about cached translation information under SVM: which ASIDs hold no cached mapping, and
//! that a guest with such an ASID translates only through nested walks of memory, so that a fresh
//! ASID needs no flush (§15.16.1). A nested mapping that a nested walk from N_CR3 reaches in the
//! current memory, one that isn't stale, translates each address that it covers as a walk of memory
//! does (`lemma_npt_fresh_cached_mapping`), as `tlb::proofs` says of EPT's. A walk from N_CR3
//! writes within what `npt_walk_may_write` allows (`lemma_walk_may_write_from_ncr3`). And whatever
//! guest-physical addresses a guest forms, what its accesses reach (`lemma_guest_access_covered`)
//! and what its own walks read and write (`lemma_guest_walk_covered`), `svm_may_access` allows.

use vstd::prelude::*;

use super::*;
use crate::paging::{Access, PagingMode, levels};
use crate::svm::guest_paging::proofs::{lemma_reached_permitted, lemma_walk_reads_permitted};
use crate::svm::guest_paging::{GuestResult, guest_may_access, guest_walk_reads};
use crate::svm::npt::proofs::lemma_npt_walk_within;
use crate::tlb::proofs::lemma_prefix_above;

verus! {

/// Whether `tlb` caches no mapping with ASID `asid`, neither a nested nor a guest-linear one.
pub open spec fn asid_clean(tlb: SvmTlbState, asid: u32) -> bool {
    &&& forall|c: NestedCached| #[trigger] tlb.nested.contains(c) ==> c.asid != asid
    &&& forall|c: LinearCached| #[trigger] tlb.linear.contains(c) ==> c.asid != asid
}

/// A VMRUN with TLB_CONTROL 01h that enters the guest cleans every ASID at its flush.
pub proof fn lemma_vmrun_flush_cleans(pre: SvmTlbState, post: SvmTlbState, asid: u32)
    requires
        vmrun_tlb(pre, post, 1, true),
    ensures
        asid_clean(post, asid),
{
}

/// A processor caches mappings with the ASID of the guest that it runs alone, whatever its N_CR3,
/// so a fill keeps every other ASID clean.
pub proof fn lemma_fill_keeps_clean(
    mem: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    pre: SvmTlbState,
    post: SvmTlbState,
    asid: u32,
)
    requires
        svm_tlb_fill(mem, caps, ctx, pre, post),
        asid_clean(pre, asid),
        asid != ctx.asid,
    ensures
        asid_clean(post, asid),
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

/// Evictions and flushes only remove mappings, so they keep clean ASIDs clean.
pub proof fn lemma_eviction_keeps_clean(pre: SvmTlbState, post: SvmTlbState, asid: u32)
    requires
        svm_tlb_evicts(pre, post),
        asid_clean(pre, asid),
    ensures
        asid_clean(post, asid),
{
    assert(forall|c: NestedCached| #[trigger] post.nested.contains(c) ==> pre.nested.contains(c));
    assert(forall|c: LinearCached| #[trigger] post.linear.contains(c) ==> pre.linear.contains(c));
}

/// A processor that runs a guest with a clean ASID translates a guest-physical address only by
/// walking the tables that its N_CR3 locates, until it caches mappings again, whatever it cached
/// with other ASIDs.
pub proof fn lemma_clean_translates_by_walks(
    mem: PhysMem,
    caps: NptCaps,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    r: NptResult,
)
    requires
        asid_clean(tlb, ctx.asid),
        npt_may_translate(mem, caps, tlb.nested, ctx, gpa, r),
    ensures
        r == npt_walk(mem, caps, ctx.ncr3, gpa),
{
    if r != npt_walk(mem, caps, ctx.ncr3, gpa) {
        let c = choose|c: NestedCached| #[trigger]
            tlb.nested.contains(c) && nested_usable(c, ctx.asid, gpa) && r == npt_resume_from(
                mem,
                caps,
                c,
                gpa,
            );
        assert(tlb.nested.contains(c));
    }
}

/// Whether a nested walk of memory translates `gpa` to the frame that contains `pa`, with
/// permissions that allow an access of `kind`.
pub open spec fn npt_walk_reaches_frame(
    mem: PhysMem,
    caps: NptCaps,
    ncr3: u64,
    gpa: GuestPhysAddr,
    pa: PhysAddr,
    kind: AccessKind,
) -> bool {
    match npt_walk(mem, caps, ncr3, gpa) {
        NptResult::Translated(t) => t.perms.allows(kind) && frame_number(npt_phys_addr(t, gpa))
            == frame_number(pa),
        _ => false,
    }
}

/// An access by a processor that runs a guest with a clean ASID reaches only frames that a nested
/// walk of memory translates some guest-physical address within the walk's reach to, with
/// permissions that allow it: nothing that the processor cached with another ASID, or with this
/// one under another N_CR3 before a flush of every ASID, is usable.
pub proof fn lemma_clean_access(
    mem: PhysMem,
    caps: NptCaps,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    pa: PhysAddr,
    kind: AccessKind,
)
    requires
        asid_clean(tlb, ctx.asid),
        svm_may_access(mem, caps, tlb, ctx, pa, kind),
    ensures
        exists|gpa: GuestPhysAddr|
            gpa >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches_frame(
                mem,
                caps,
                ctx.ncr3,
                gpa,
                pa,
                kind,
            ),
{
    if exists|c: LinearCached| #[trigger]
        tlb.linear.contains(c) && c.asid == ctx.asid && c.perms.allows(kind) && frame_number(
            c.frame,
        ) == frame_number(pa) {
        let c = choose|c: LinearCached| #[trigger]
            tlb.linear.contains(c) && c.asid == ctx.asid && c.perms.allows(kind) && frame_number(
                c.frame,
            ) == frame_number(pa);
        assert(tlb.linear.contains(c));
    } else {
        let (gpa, t) = choose|gpa: GuestPhysAddr, t: NptTranslation| #[trigger]
            npt_may_translate(mem, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)) && gpa
                >> npt_reach(caps) == 0 && t.perms.allows(kind) && frame_number(
                npt_phys_addr(t, gpa),
            ) == frame_number(pa);
        lemma_clean_translates_by_walks(mem, caps, tlb, ctx, gpa, NptResult::Translated(t));
        assert(npt_walk_reaches_frame(mem, caps, ctx.ncr3, gpa, pa, kind));
    }
}

/// Whether a nested walk from the table that N_CR3 `ncr3` locates reaches nested mapping `c`, for
/// some guest-physical address within the walk's reach.
pub open spec fn npt_root_reaches(mem: PhysMem, caps: NptCaps, ncr3: u64, c: NestedCached) -> bool {
    exists|gpa: GuestPhysAddr|
        gpa >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
            mem,
            caps,
            gpa,
            npt_levels(caps),
            ncr3,
            Perms::all(),
            c,
        )
}

/// A nested walk that reaches nested mapping `c` starts at or above `c`'s level, and `c` covers the
/// address that it translates.
pub proof fn lemma_npt_reaches(
    mem: PhysMem,
    caps: NptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: NestedCached,
)
    requires
        npt_walk_reaches(mem, caps, gpa, level, table, perms, c),
    ensures
        1 <= c.level <= level,
        c.prefix == gpa >> level_shift(c.level),
    decreases level,
{
    if level > c.level {
        let entry = mem(entry_addr(table, gpa, level));
        let next = entry & mask(51, 12);
        lemma_npt_reaches(
            mem,
            caps,
            gpa,
            (level - 1) as nat,
            next,
            perms.and(npt_entry_perms(caps, entry)),
            c,
        );
    }
}

/// A nested walk that reached nested mapping `c` for one address continues, for any other address
/// that `c` covers, exactly as resuming from `c` does.
pub proof fn lemma_npt_walk_through_cached(
    mem: PhysMem,
    caps: NptCaps,
    seen: GuestPhysAddr,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: NestedCached,
)
    requires
        npt_walk_reaches(mem, caps, seen, level, table, perms, c),
        level <= 5,
        c.prefix == gpa >> level_shift(c.level),
    ensures
        npt_walk_from(mem, caps, gpa, level, table, perms) == npt_resume_from(mem, caps, c, gpa),
    decreases level,
{
    lemma_npt_reaches(mem, caps, seen, level, table, perms, c);
    lemma_prefix_above(seen, gpa, c.level, level);
    assert(entry_addr(table, gpa, level) == entry_addr(table, seen, level));
    if level > c.level {
        let entry = mem(entry_addr(table, seen, level));
        let next = entry & mask(51, 12);
        let perms = perms.and(npt_entry_perms(caps, entry));
        lemma_npt_walk_through_cached(mem, caps, seen, gpa, (level - 1) as nat, next, perms, c);
    }
}

/// A nested mapping that a nested walk from N_CR3 `ncr3` reaches in the current memory, one that
/// isn't stale, translates every address within the walk's reach that it covers as a nested walk
/// of memory does. `svm::tlb` checks a nested mapping against the reach where it's used
/// (`npt_may_translate`), so both addresses are within it.
pub proof fn lemma_npt_fresh_cached_mapping(
    mem: PhysMem,
    caps: NptCaps,
    ncr3: u64,
    seen: GuestPhysAddr,
    gpa: GuestPhysAddr,
    c: NestedCached,
)
    requires
        seen >> npt_reach(caps) == 0,
        gpa >> npt_reach(caps) == 0,
        npt_walk_reaches(mem, caps, seen, npt_levels(caps), ncr3, Perms::all(), c),
        c.prefix == gpa >> level_shift(c.level),
    ensures
        npt_resume_from(mem, caps, c, gpa) == npt_walk(mem, caps, ncr3, gpa),
{
    lemma_npt_walk_through_cached(mem, caps, seen, gpa, npt_levels(caps), ncr3, Perms::all(), c);
}

/// A walk from N_CR3 writes as `svm::npt` says, whatever the processor caches: each entry that
/// `npt_walk_writes` lets a walk of `gpa` change, within the walk's reach or beyond it,
/// `npt_walk_may_write` lets it write.
pub proof fn lemma_walk_may_write_from_ncr3(
    before: PhysMem,
    after: PhysMem,
    caps: NptCaps,
    cache: Set<NestedCached>,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    a: PhysAddr,
)
    requires
        ctx.asid != 0,
        npt_walk_writes(before, after, caps, ctx.ncr3, gpa),
        after(a) != before(a),
    ensures
        npt_walk_may_write(before, caps, cache, ctx, a, after(a)),
{
    let at = choose|at: nat| #[trigger]
        npt_walk_reads(before, caps, gpa, npt_levels(caps), ctx.ncr3, a, at) && npt_ad_update(
            before(a),
            at,
            after(a),
        );
    lemma_npt_walk_within(before, caps, ctx.ncr3, gpa);
    let within = npt_within(caps, gpa);
    assert(npt_walk_reads(before, caps, within, npt_levels(caps), ctx.ncr3, a, at));
    assert(npt_walk_may_read(before, caps, cache, ctx, within, a, at));
}

/// What a guest's access reaches through the tables in memory, `svm_may_access` allows, whatever
/// guest-physical address `g` it ends with: beyond the nested walk's reach too, where `g` reaches
/// what its bits within the reach do.
pub proof fn lemma_guest_access_covered(
    mem: PhysMem,
    caps: NptCaps,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    paging: Option<PagingMode>,
    gcr3: u64,
    la: LinearAddr,
    a: Access,
    g: u64,
)
    requires
        ctx.asid != 0,
        guest_may_access(mem, caps, ctx.ncr3, paging, gcr3, la, a, GuestResult::Reached(g)),
    ensures
        npt_walk(mem, caps, ctx.ncr3, g) matches NptResult::Translated(t) && svm_may_access(
            mem,
            caps,
            tlb,
            ctx,
            npt_phys_addr(t, g),
            a.kind,
        ),
{
    lemma_reached_permitted(mem, caps, ctx.ncr3, paging, gcr3, la, a, g);
    lemma_npt_walk_within(mem, caps, ctx.ncr3, g);
    if let NptResult::Translated(t) = npt_walk(mem, caps, ctx.ncr3, g) {
        let within = npt_within(caps, g);
        assert(npt_may_translate(mem, caps, tlb.nested, ctx, within, NptResult::Translated(t)));
    }
}

/// Every guest entry that a guest's walk through the tables in memory reads, and whose accessed and
/// dirty bits it may set (`svm::guest_paging::guest_walk_writes`), lies where `svm_may_access`
/// allows a write, whatever guest-physical addresses the walk forms.
pub proof fn lemma_guest_walk_covered(
    mem: PhysMem,
    caps: NptCaps,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    mode: PagingMode,
    gcr3: u64,
    la: LinearAddr,
    addr: PhysAddr,
    at: nat,
)
    requires
        ctx.asid != 0,
        guest_walk_reads(mem, caps, ctx.ncr3, mode, la, levels(mode), gcr3, addr, at),
    ensures
        svm_may_access(mem, caps, tlb, ctx, addr, AccessKind::Write),
{
    lemma_walk_reads_permitted(mem, caps, ctx.ncr3, mode, la, levels(mode), gcr3, addr, at);
    let (gpa, t) = choose|gpa: u64, t: NptTranslation|
        #![trigger npt_phys_addr(t, gpa)]
        npt_walk(mem, caps, ctx.ncr3, gpa) == NptResult::Translated(t) && t.perms.write && addr
            == npt_phys_addr(t, gpa);
    lemma_npt_walk_within(mem, caps, ctx.ncr3, gpa);
    let within = npt_within(caps, gpa);
    assert(npt_may_translate(mem, caps, tlb.nested, ctx, within, NptResult::Translated(t)));
}

} // verus!
