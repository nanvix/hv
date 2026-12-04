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
//! on the mapped frames alone are allowed. `cache_ok` holds from hv's takeover on
//! (`lemma_contexts_invalidated`, `lemma_global`), and evictions (`lemma_evict`) and drains
//! (`lemma_drain`) keep it.

use crate::context::ROOT_DID;
use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
use hv_hwspec::iotlb::proofs::{domains_consistent, no_cache};
use hv_hwspec::iotlb::*;
use hv_hwspec::vtd::*;
use vstd::prelude::*;

verus! {

/// Whether every request to a unit with capabilities `caps` and the root table at `rta`, which
/// reads its tables from physical memory `pm` and caches nothing, accesses only frames in
/// `allowed`.
pub open spec fn confined(pm: PhysMem, caps: VtdCaps, rta: PhysAddr, allowed: Set<nat>) -> bool {
    forall|req: DmaRequest, pa: PhysAddr| #[trigger]
        accesses_frame(dma_outcome(pm, caps, rta, req), pa) ==> allowed.contains(
            frame_number(pa) as nat,
        )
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

} // verus!
