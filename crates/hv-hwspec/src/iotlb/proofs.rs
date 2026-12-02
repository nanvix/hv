// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the translation caches of a remapping hardware unit.

use vstd::prelude::*;

use super::*;

verus! {

/// No cached entries, so that the hardware translates from memory alone.
pub open spec fn no_cache() -> VtdCache {
    VtdCache { context: Set::empty(), iotlb: Set::empty(), ss: Set::empty() }
}

/// Resuming the walk for `addr` below a paging-structure-cache entry that the walk in memory
/// reaches gives the walk's translation.
pub proof fn lemma_resume_matches_walk(
    mem: PhysMem,
    caps: VtdCaps,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: SsCached,
)
    requires
        ss_walk_reaches(mem, caps, addr, level, table, perms, c),
    ensures
        ss_walk_from(mem, caps, addr, (c.level - 1) as nat, c.entry & mask(51, 12), c.perms)
            == ss_walk_from(mem, caps, addr, level, table, perms),
    decreases level,
{
    if level > c.level {
        let entry = mem(entry_addr(table, addr, level));
        lemma_resume_matches_walk(
            mem,
            caps,
            addr,
            (level - 1) as nat,
            entry & mask(51, 12),
            perms.and(ss_entry_perms(entry)),
            c,
        );
    }
}

/// Without cached context or IOTLB entries for the source-id of `req`, or paging-structure-cache
/// entries for domain-id `did`, a request may access only the frames that it may access with no
/// cached entries.
pub proof fn lemma_access_from_memory(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    req: DmaRequest,
    did: u64,
    pa: PhysAddr,
)
    requires
        dma_may_access(mem, caps, rta, cache, req, did, pa),
        forall|c: ContextCached| #[trigger]
            cache.context.contains(c) ==> c.source_id != req.source_id,
        forall|e: IotlbCached| #[trigger] cache.iotlb.contains(e) ==> e.source_id != req.source_id,
        forall|c: SsCached| #[trigger] cache.ss.contains(c) ==> c.did != did,
    ensures
        dma_may_access(mem, caps, rta, no_cache(), req, did, pa),
{
    let (ctx, t) = choose|ctx: ContextEntry, t: Option<SsTranslation>| #[trigger]
        ss_may_translate(mem, caps, cache.ss, ctx, req.addr, t) && {
            &&& context_may_use(mem, caps, rta, cache.context, req.source_id, ctx)
            &&& did == context_did(ctx)
            &&& accesses_frame(dma_outcome_with(caps, ctx, req, t), pa)
        };
    assert(!cache.context.contains(ContextCached { source_id: req.source_id, ctx }));
    assert(ss_may_translate(mem, caps, no_cache().ss, ctx, req.addr, t));
}

/// After a domain-selective context-cache invalidation and then a domain-selective IOTLB
/// invalidation for domain-id `d` complete, a request from a source-id whose cached context
/// and IOTLB entries all had domain-id `d` may access with the tags of `d` only the frames that
/// it may access with no cached entries.
pub proof fn lemma_domain_invalidation_leaves_memory(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    mid: VtdCache,
    post: VtdCache,
    d: u64,
    req: DmaRequest,
    pa: PhysAddr,
)
    requires
        context_invalidate(pre, mid, ContextInvalidation::Domain { did: d }),
        iotlb_invalidate(caps, mid, post, IotlbInvalidation::Domain { did: d }),
        forall|c: ContextCached| #[trigger]
            pre.context.contains(c) && c.source_id == req.source_id ==> context_did(c.ctx) == d,
        forall|e: IotlbCached| #[trigger]
            pre.iotlb.contains(e) && e.source_id == req.source_id ==> e.did == d,
        dma_may_access(mem, caps, rta, post, req, d, pa),
    ensures
        dma_may_access(mem, caps, rta, no_cache(), req, d, pa),
{
    assert forall|c: ContextCached| #[trigger] post.context.contains(c) implies c.source_id
        != req.source_id by {
        assert(mid.context.contains(c));
    }
    assert forall|e: IotlbCached| #[trigger] post.iotlb.contains(e) implies e.source_id
        != req.source_id by {
        assert(mid.iotlb.contains(e));
    }
    lemma_access_from_memory(mem, caps, rta, post, req, d, pa);
}

} // verus!
