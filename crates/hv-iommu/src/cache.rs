// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the caches of a unit that translates with hv's tables may hold, as hv-hwspec's `iotlb`
//! module models them (§6.2), and what DMA through them reaches.
//!
//! The invariant, `cache_ok`, holds at every point while hv runs:
//! - The context-cache holds only context entries that are in memory: hv never changes its
//!   context tables.
//! - Each paging-structure-cache entry is tagged with the root's domain-id, and a walk of memory
//!   reaches it: hv changes no entry that references a table.
//! - Each IOTLB entry is also tagged with the root's domain-id. It was filled from a memory whose
//!   DMA reached only allowed frames.
//!
//! Between two drains, the allowed frames are those that the identity domain maps, plus those
//! hidden since the last drain (docs/PLAN.md §4.5). A drain leaves no IOTLB entry, so from then
//! on the mapped frames alone are allowed. `cache_ok` thus holds:
//! - from hv's takeover on (`lemma_contexts_invalidated`, `lemma_global`);
//! - through fills (`lemma_fill`), evictions (`lemma_evict`), and drains (`lemma_drain`);
//! - through hides and reveals (`Iommu::lemma_cache_kept`), and through each of their writes
//!   (`Iommu::lemma_write`).
//!
//! Hides and reveals change the domain's tables one write at a time. Each memory that the tables
//! pass through holds the tables of a domain like the one before or after the change, which maps
//! only frames that one of those two maps, and it keeps the tables that the memory before the
//! write held (`Domain::written`). So after every write, a unit's walks reach only allowed
//! frames, and they still reach the paging-structure entries that its caches hold.
//!
//! Through such caches, a request reaches only allowed frames (`lemma_access`).
//!
//! `Iommu::dma_ok` states the invariant for each of hv's units, over the memory of every table
//! that they walk (`Iommu::memory`): through such caches, DMA reaches only the frames that the
//! domain maps and those hidden since the last drain (`Iommu::lemma_dma_reach`), and writes that
//! miss those tables keep the invariant (`Iommu::lemma_dma_framed`). So do fills, evictions,
//! drains, hides, and reveals (`Iommu::lemma_dma_fill`, `Iommu::lemma_dma_evict`,
//! `Iommu::lemma_dma_drain`, and `Iommu::lemma_dma_kept`), and calls that keep each unit's
//! capabilities and the root table, such as `Iommu::next_fault` (`Iommu::lemma_dma_same`). It
//! holds from a unit's takeover on, once the unit completes its global IOTLB invalidation
//! (`Iommu::lemma_dma_global`), for which the takeover's global context-cache invalidation and
//! the fills after it ready the unit's caches (`Iommu::lemma_ready_begins`,
//! `Iommu::lemma_ready_step`). hv-partition's `Iommu` port names these steps as `iommu::port`
//! does.

use crate::context::ROOT_DID;
use hv_hwspec::addr::{DmaAddr, PhysAddr, PhysMem, frame_number};
use hv_hwspec::iotlb::proofs::{
    domains_consistent, lemma_no_cache_access, lemma_vtd_fill_keeps_fresh, lemma_vtd_fresh_access,
    no_cache, vtd_fresh,
};
use hv_hwspec::iotlb::*;
use hv_hwspec::vtd::*;
use vstd::prelude::*;

verus! {

/// Whether every request to a unit with capabilities `caps` and the root table at `rta`, which
/// reads its tables from physical memory `pm` and caches nothing, accesses only frames in
/// `allowed`, requests with PASID included, which legacy mode blocks.
pub open spec fn confined(pm: PhysMem, caps: VtdCaps, rta: PhysAddr, allowed: Set<nat>) -> bool {
    forall|req: DmaRequest, pa: PhysAddr| #[trigger]
        accesses_frame(dma_outcome(pm, caps, rta, req), pa) ==> allowed.contains(
            frame_number(pa) as nat,
        )
}

/// Whether physical memory `pm` holds tables like hv's for such a unit: every valid context entry
/// has the root's domain-id, those entries translate alike, and DMA through them reaches only
/// frames in `allowed`.
pub open spec fn tables_ok(pm: PhysMem, caps: VtdCaps, rta: PhysAddr, allowed: Set<nat>) -> bool {
    &&& forall|s: u16| #[trigger]
        context_entry(pm, caps, rta, s) is Some ==> context_did(context_entry(pm, caps, rta, s)->0)
            == ROOT_DID
    &&& domains_consistent(pm, caps, rta)
    &&& confined(pm, caps, rta, allowed)
}

/// Whether the context-cache `cache.context` holds only context entries that are in physical
/// memory `pm`.
pub open spec fn contexts_ok(pm: PhysMem, caps: VtdCaps, rta: PhysAddr, cache: VtdCache) -> bool {
    forall|c: ContextCached| #[trigger]
        cache.context.contains(c) ==> context_may_cache(pm, caps, rta, c)
}

/// Whether the unit may hold IOTLB entry `e` for hv. The entry has to be tagged with the root's
/// domain-id. It has to have been cached, with nothing else cached, from a memory whose context
/// entries translate alike and whose DMA reaches only frames in `allowed`.
pub open spec fn iotlb_ok(caps: VtdCaps, rta: PhysAddr, e: IotlbCached, allowed: Set<nat>) -> bool {
    &&& e.did == ROOT_DID
    &&& exists|pm: PhysMem| #[trigger]
        iotlb_may_cache(pm, caps, rta, no_cache(), e) && domains_consistent(pm, caps, rta)
            && confined(pm, caps, rta, allowed)
}

/// Whether the caches `cache` of the unit, which reads physical memory `pm`, hold only what hv
/// allows:
/// - context entries that are in memory;
/// - paging-structure entries tagged with the root's domain-id that walks of memory reach;
/// - IOTLB entries that `iotlb_ok` allows for the frames in `allowed`.
pub open spec fn cache_ok(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    allowed: Set<nat>,
) -> bool {
    &&& contexts_ok(pm, caps, rta, cache)
    &&& forall|c: SsCached| #[trigger]
        cache.ss.contains(c) ==> c.did == ROOT_DID && ss_may_cache(
            pm,
            caps,
            rta,
            Set::empty(),
            Set::empty(),
            c,
        )
    &&& forall|e: IotlbCached| #[trigger]
        cache.iotlb.contains(e) ==> iotlb_ok(caps, rta, e, allowed)
}

/// `cache` without its IOTLB entries: what the unit walks memory with.
spec fn walks(cache: VtdCache) -> VtdCache {
    VtdCache { iotlb: Set::empty(), ..cache }
}

/// Fills and evictions keep the context-cache holding only entries in memory.
pub proof fn lemma_contexts_kept(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
)
    requires
        contexts_ok(pm, caps, rta, pre),
        vtd_fill(pm, caps, rta, pre, post) || vtd_evicts(pre, post),
    ensures
        contexts_ok(pm, caps, rta, post),
{
    if exists|c: ContextCached| #[trigger]
        context_may_cache(pm, caps, rta, c) && post == (VtdCache {
            context: pre.context.insert(c),
            ..pre
        }) {
        let c = choose|c: ContextCached| #[trigger]
            context_may_cache(pm, caps, rta, c) && post == (VtdCache {
                context: pre.context.insert(c),
                ..pre
            });
        assert forall|x: ContextCached| #[trigger]
            post.context.contains(x) implies context_may_cache(pm, caps, rta, x) by {
            if x != c {
                assert(pre.context.contains(x));
            }
        }
    } else {
        assert(forall|x: ContextCached| #[trigger]
            post.context.contains(x) ==> pre.context.contains(x));
    }
}

/// Once a global context-cache invalidation completes, the context-cache holds nothing: hv's
/// takeover, after it points the unit at its root table.
pub proof fn lemma_contexts_invalidated(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
)
    requires
        context_invalidate(pre, post, ContextInvalidation::Global),
    ensures
        contexts_ok(pm, caps, rta, post),
{
}

/// Once a global IOTLB invalidation completes, the caches hold only what hv allows, if the
/// context-cache holds only entries in memory: the end of hv's takeover.
pub proof fn lemma_global(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
    allowed: Set<nat>,
)
    requires
        contexts_ok(pm, caps, rta, pre),
        iotlb_invalidate(caps, pre, post, IotlbInvalidation::Global),
    ensures
        cache_ok(pm, caps, rta, post, allowed),
{
    assert(forall|c: ContextCached| #[trigger]
        post.context.contains(c) ==> pre.context.contains(c));
}

/// Once a domain-selective IOTLB invalidation for the root's domain-id completes, the caches
/// hold no IOTLB or paging-structure-cache entry, so they hold only what hv allows for any
/// frames: hv's drain.
pub proof fn lemma_drain(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
    allowed: Set<nat>,
    after: Set<nat>,
)
    requires
        cache_ok(pm, caps, rta, pre, allowed),
        iotlb_invalidate(caps, pre, post, IotlbInvalidation::Domain { did: ROOT_DID }),
    ensures
        cache_ok(pm, caps, rta, post, after),
{
    assert(forall|c: ContextCached| #[trigger]
        post.context.contains(c) ==> pre.context.contains(c));
    assert(forall|c: SsCached| #[trigger] post.ss.contains(c) ==> pre.ss.contains(c));
    assert(forall|e: IotlbCached| #[trigger] post.iotlb.contains(e) ==> pre.iotlb.contains(e));
}

/// Evictions keep the caches holding only what hv allows.
pub proof fn lemma_evict(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
    allowed: Set<nat>,
)
    requires
        cache_ok(pm, caps, rta, pre, allowed),
        vtd_evicts(pre, post),
    ensures
        cache_ok(pm, caps, rta, post, allowed),
{
    lemma_contexts_kept(pm, caps, rta, pre, post);
    assert(forall|c: SsCached| #[trigger] post.ss.contains(c) ==> pre.ss.contains(c));
    assert(forall|e: IotlbCached| #[trigger] post.iotlb.contains(e) ==> pre.iotlb.contains(e));
}

/// The caches hold only what hv allows for any frames that include `allowed`.
pub proof fn lemma_widen(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    allowed: Set<nat>,
    wider: Set<nat>,
)
    requires
        cache_ok(pm, caps, rta, cache, allowed),
        allowed <= wider,
    ensures
        cache_ok(pm, caps, rta, cache, wider),
{
    assert forall|e: IotlbCached| #[trigger] cache.iotlb.contains(e) implies iotlb_ok(
        caps,
        rta,
        e,
        wider,
    ) by {
        let m = choose|m: PhysMem| #[trigger]
            iotlb_may_cache(m, caps, rta, no_cache(), e) && domains_consistent(m, caps, rta)
                && confined(m, caps, rta, allowed);
        assert(confined(m, caps, rta, wider));
    }
}

/// A context entry that the unit may use for requests from `s` is the one in memory, which has
/// the root's domain-id.
pub(crate) proof fn lemma_in_memory(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    allowed: Set<nat>,
    s: u16,
    ctx: ContextEntry,
)
    requires
        contexts_ok(pm, caps, rta, cache),
        tables_ok(pm, caps, rta, allowed),
        context_may_use(pm, caps, rta, cache.context, s, ctx),
    ensures
        context_entry(pm, caps, rta, s) == Some(ctx),
        context_did(ctx) == ROOT_DID,
{
    if cache.context.contains(ContextCached { source_id: s, ctx }) {
        assert(context_may_cache(pm, caps, rta, ContextCached { source_id: s, ctx }));
    }
}

/// A fill keeps the caches holding only what hv allows, when memory holds tables like hv's.
pub proof fn lemma_fill(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
    allowed: Set<nat>,
)
    requires
        cache_ok(pm, caps, rta, pre, allowed),
        tables_ok(pm, caps, rta, allowed),
        vtd_fill(pm, caps, rta, pre, post),
    ensures
        cache_ok(pm, caps, rta, post, allowed),
{
    lemma_contexts_kept(pm, caps, rta, pre, post);
    let w = walks(pre);
    assert(vtd_fresh(pm, caps, rta, w, ROOT_DID));
    if exists|e: IotlbCached| #[trigger]
        iotlb_may_cache(pm, caps, rta, pre, e) && post == (VtdCache {
            iotlb: pre.iotlb.insert(e),
            ..pre
        }) {
        let e = choose|e: IotlbCached| #[trigger]
            iotlb_may_cache(pm, caps, rta, pre, e) && post == (VtdCache {
                iotlb: pre.iotlb.insert(e),
                ..pre
            });
        let (ctx, addr, t) = choose|ctx: ContextEntry, addr: DmaAddr, t: SsTranslation| #[trigger]
            ss_may_translate(pm, caps, pre.ss, ctx, addr, Some(t)) && {
                &&& context_may_use(pm, caps, rta, pre.context, e.source_id, ctx)
                &&& e.did == context_did(ctx) && !in_interrupt_range(addr)
                &&& e.prefix == addr >> e.t.size.shift() && fractures(t, addr, e.t)
            };
        lemma_in_memory(pm, caps, rta, pre, allowed, e.source_id, ctx);
        assert(ss_may_translate(pm, caps, w.ss, ctx, addr, Some(t)));
        let filled = VtdCache { iotlb: w.iotlb.insert(e), ..w };
        assert(iotlb_may_cache(pm, caps, rta, w, e));
        lemma_vtd_fill_keeps_fresh(pm, caps, rta, w, filled, ROOT_DID);
        assert(filled.iotlb.contains(e));
        assert forall|x: IotlbCached| #[trigger] post.iotlb.contains(x) implies iotlb_ok(
            caps,
            rta,
            x,
            allowed,
        ) by {
            if x != e {
                assert(pre.iotlb.contains(x));
            }
        }
    } else if exists|c: SsCached| #[trigger]
        ss_may_cache(pm, caps, rta, pre.context, pre.ss, c) && post == (VtdCache {
            ss: pre.ss.insert(c),
            ..pre
        }) {
        let c = choose|c: SsCached| #[trigger]
            ss_may_cache(pm, caps, rta, pre.context, pre.ss, c) && post == (VtdCache {
                ss: pre.ss.insert(c),
                ..pre
            });
        let (s, ctx, addr) = choose|s: u16, ctx: ContextEntry, addr: DmaAddr| #[trigger]
            context_may_use(pm, caps, rta, pre.context, s, ctx) && #[trigger] ss_walk_from_reaches(
                pm,
                caps,
                pre.ss,
                ctx,
                addr,
                c,
            );
        lemma_in_memory(pm, caps, rta, pre, allowed, s, ctx);
        let filled = VtdCache { ss: w.ss.insert(c), ..w };
        assert(ss_may_cache(pm, caps, rta, w.context, w.ss, c));
        lemma_vtd_fill_keeps_fresh(pm, caps, rta, w, filled, ROOT_DID);
        assert(filled.ss.contains(c));
        assert forall|x: SsCached| #[trigger] post.ss.contains(x) implies x.did == ROOT_DID
            && ss_may_cache(pm, caps, rta, Set::empty(), Set::empty(), x) by {
            if x != c {
                assert(pre.ss.contains(x));
            }
        }
    }
}

/// Through caches that hold only what hv allows, a request accesses only frames in `allowed`,
/// when memory holds tables like hv's. It needs a host address width of 12 to 63 bits and a
/// maximum guest address width of at least 30 bits, which hv checks when it takes a unit over.
pub proof fn lemma_access(
    pm: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    allowed: Set<nat>,
    req: DmaRequest,
    did: u64,
    pa: PhysAddr,
)
    requires
        cache_ok(pm, caps, rta, cache, allowed),
        tables_ok(pm, caps, rta, allowed),
        12 <= caps.haw < 64,
        30 <= caps.mgaw,
        dma_may_access(pm, caps, rta, cache, req, did, pa),
    ensures
        allowed.contains(frame_number(pa) as nat),
{
    if exists|e: IotlbCached| #[trigger]
        cache.iotlb.contains(e) && {
            &&& !req.translated && iotlb_usable_for(e, req.source_id, req.addr)
            &&& did == e.did && accesses_frame(outcome_through(req, e.t), pa)
        } {
        let e = choose|e: IotlbCached| #[trigger]
            cache.iotlb.contains(e) && {
                &&& !req.translated && iotlb_usable_for(e, req.source_id, req.addr)
                &&& did == e.did && accesses_frame(outcome_through(req, e.t), pa)
            };
        assert(iotlb_ok(caps, rta, e, allowed));
        let m = choose|m: PhysMem| #[trigger]
            iotlb_may_cache(m, caps, rta, no_cache(), e) && domains_consistent(m, caps, rta)
                && confined(m, caps, rta, allowed);
        let one = VtdCache { iotlb: Set::empty().insert(e), ..no_cache() };
        assert(one.iotlb.contains(e));
        assert forall|x: IotlbCached| #[trigger]
            one.iotlb.contains(x) && x.did == did implies iotlb_may_cache(
            m,
            caps,
            rta,
            no_cache(),
            x,
        ) by {
            assert(x == e);
        }
        assert(vtd_fresh(m, caps, rta, one, did));
        assert(dma_may_access(m, caps, rta, one, req, did, pa));
        lemma_vtd_fresh_access(m, caps, rta, one, req, did, pa);
        lemma_no_cache_access(m, caps, rta, req, did, pa);
    } else {
        let w = walks(cache);
        let (ctx, t) = choose|ctx: ContextEntry, t: Option<SsTranslation>| #[trigger]
            ss_may_translate(pm, caps, cache.ss, ctx, req.addr, t) && {
                &&& context_may_use(pm, caps, rta, cache.context, req.source_id, ctx)
                &&& did == context_did(ctx)
                &&& accesses_frame(dma_outcome_with(caps, ctx, req, t), pa)
            };
        assert(ss_may_translate(pm, caps, w.ss, ctx, req.addr, t));
        assert(vtd_fresh(pm, caps, rta, w, did));
        assert(dma_may_access(pm, caps, rta, w, req, did, pa));
        lemma_vtd_fresh_access(pm, caps, rta, w, req, did, pa);
        lemma_no_cache_access(pm, caps, rta, req, did, pa);
    }
}

} // verus!
