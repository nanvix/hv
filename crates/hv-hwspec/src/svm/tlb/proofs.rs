// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about cached translation information under SVM: which ASIDs hold no cached mapping, and
//! that a guest with such an ASID translates only through nested walks of memory, so that a fresh
//! ASID needs no flush (§15.16.1).

use vstd::prelude::*;

use super::*;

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

} // verus!
