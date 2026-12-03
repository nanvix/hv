// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the translation caches of a remapping hardware unit.

use vstd::prelude::*;

use super::*;
use crate::tlb::proofs::lemma_prefix_above;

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

/// With no cached entries, a request accesses what `dma_outcome` says, with the tags of its
/// context entry in memory.
pub proof fn lemma_no_cache_access(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    req: DmaRequest,
    did: u64,
    pa: PhysAddr,
)
    requires
        dma_may_access(mem, caps, rta, no_cache(), req, did, pa),
    ensures
        context_entry(mem, caps, rta, req.source_id) is Some,
        context_did(context_entry(mem, caps, rta, req.source_id)->0) == did,
        accesses_frame(dma_outcome(mem, caps, rta, req), pa),
{
    let (ctx, t) = choose|ctx: ContextEntry, t: Option<SsTranslation>| #[trigger]
        ss_may_translate(mem, caps, no_cache().ss, ctx, req.addr, t) && {
            &&& context_may_use(mem, caps, rta, no_cache().context, req.source_id, ctx)
            &&& did == context_did(ctx)
            &&& accesses_frame(dma_outcome_with(caps, ctx, req, t), pa)
        };
    assert(!no_cache().context.contains(ContextCached { source_id: req.source_id, ctx }));
    if t != ss_translate(mem, caps, ctx, req.addr) {
        let c = choose|c: SsCached| #[trigger]
            no_cache().ss.contains(c) && ss_usable_for(c, context_did(ctx), req.addr) && t
                == ss_walk_from(
                mem,
                caps,
                req.addr,
                (c.level - 1) as nat,
                c.entry & mask(51, 12),
                c.perms,
            );
        assert(no_cache().ss.contains(c));
    }
}

/// After a global IOTLB invalidation, or a domain-selective one for domain-id `d`, completes, a
/// request from a source-id whose cached context entries all match memory, and whose cached
/// IOTLB entries all had domain-id `d`, may access with the tags of `d` only the frames that it
/// may access with no cached entries. hv's deposits rely on it: they change only second-stage
/// tables, so the context-cache needs no invalidation (docs/PLAN.md §4.5).
pub proof fn lemma_iotlb_invalidation_leaves_memory(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
    inv: IotlbInvalidation,
    d: u64,
    req: DmaRequest,
    pa: PhysAddr,
)
    requires
        iotlb_invalidate(caps, pre, post, inv),
        inv is Global || inv == (IotlbInvalidation::Domain { did: d }),
        forall|c: ContextCached| #[trigger]
            pre.context.contains(c) && c.source_id == req.source_id ==> context_entry(
                mem,
                caps,
                rta,
                req.source_id,
            ) == Some(c.ctx),
        forall|e: IotlbCached| #[trigger]
            pre.iotlb.contains(e) && e.source_id == req.source_id ==> e.did == d,
        dma_may_access(mem, caps, rta, post, req, d, pa),
    ensures
        dma_may_access(mem, caps, rta, no_cache(), req, d, pa),
{
    if exists|e: IotlbCached| #[trigger]
        post.iotlb.contains(e) && {
            &&& !req.translated && iotlb_usable_for(e, req.source_id, req.addr)
            &&& d == e.did && accesses_frame(outcome_through(req, e.t), pa)
        } {
        let e = choose|e: IotlbCached| #[trigger]
            post.iotlb.contains(e) && {
                &&& !req.translated && iotlb_usable_for(e, req.source_id, req.addr)
                &&& d == e.did && accesses_frame(outcome_through(req, e.t), pa)
            };
        assert(pre.iotlb.contains(e));
    } else {
        let (ctx, t) = choose|ctx: ContextEntry, t: Option<SsTranslation>| #[trigger]
            ss_may_translate(mem, caps, post.ss, ctx, req.addr, t) && {
                &&& context_may_use(mem, caps, rta, post.context, req.source_id, ctx)
                &&& d == context_did(ctx)
                &&& accesses_frame(dma_outcome_with(caps, ctx, req, t), pa)
            };
        if post.context.contains(ContextCached { source_id: req.source_id, ctx }) {
            assert(pre.context.contains(ContextCached { source_id: req.source_id, ctx }));
        }
        if t != ss_translate(mem, caps, ctx, req.addr) {
            let c = choose|c: SsCached| #[trigger]
                post.ss.contains(c) && ss_usable_for(c, context_did(ctx), req.addr) && t
                    == ss_walk_from(
                    mem,
                    caps,
                    req.addr,
                    (c.level - 1) as nat,
                    c.entry & mask(51, 12),
                    c.perms,
                );
            assert(post.ss.contains(c));
        }
        assert(ss_may_translate(mem, caps, no_cache().ss, ctx, req.addr, t));
        assert(context_may_use(mem, caps, rta, no_cache().context, req.source_id, ctx));
    }
}

/// Once a global IOTLB invalidation, or a domain-selective one for domain-id `d`, completes,
/// with drain hints that drain every kind of request, no untranslated request that the hardware
/// allowed with the tags of `d` is still pending.
pub proof fn lemma_drain_leaves_no_pending(
    caps: VtdCaps,
    pre: Set<PendingDma>,
    post: Set<PendingDma>,
    inv: IotlbInvalidation,
    h: DrainHints,
    d: u64,
)
    requires
        iotlb_drain(caps, pre, post, inv, h),
        drains_all(caps, h),
        inv is Global || inv == (IotlbInvalidation::Domain { did: d }),
    ensures
        forall|p: PendingDma| #[trigger] post.contains(p) ==> p.req.translated || p.did != d,
{
}

/// Whether context entries `a` and `b` translate alike: the same translation type, address
/// width, and second-stage pointer.
pub open spec fn same_second_stage(a: ContextEntry, b: ContextEntry) -> bool {
    &&& context_tt(a) == context_tt(b) && context_aw(a) == context_aw(b)
    &&& a.lo & mask(51, 12) == b.lo & mask(51, 12)
}

/// Whether the valid context entries in memory that share a domain-id translate alike. Software
/// must keep them so, since the paging-structure caches are tagged with the domain-id alone
/// (§6.2.1).
pub open spec fn domains_consistent(mem: PhysMem, caps: VtdCaps, rta: PhysAddr) -> bool {
    forall|s1: u16, s2: u16|
        #![trigger context_entry(mem, caps, rta, s1), context_entry(mem, caps, rta, s2)]
        context_entry(mem, caps, rta, s1) is Some && context_entry(mem, caps, rta, s2) is Some
            && context_did(context_entry(mem, caps, rta, s1)->0) == context_did(
            context_entry(mem, caps, rta, s2)->0,
        ) ==> same_second_stage(
            context_entry(mem, caps, rta, s1)->0,
            context_entry(mem, caps, rta, s2)->0,
        )
}

/// Whether every cached entry that a request with the tags of domain-id `did` may use agrees
/// with the structures in memory: each context-cache entry is the valid context entry in memory
/// for its source-id, and each IOTLB and paging-structure-cache entry tagged with `did` may be
/// cached with no other entry cached. Entries with other domain-ids are unconstrained. It's the
/// counterpart of `tlb::proofs::tlb_fresh`.
pub open spec fn vtd_fresh(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    did: u64,
) -> bool {
    &&& forall|c: ContextCached| #[trigger]
        cache.context.contains(c) ==> context_may_cache(mem, caps, rta, c)
    &&& forall|e: IotlbCached| #[trigger]
        cache.iotlb.contains(e) && e.did == did ==> iotlb_may_cache(mem, caps, rta, no_cache(), e)
    &&& forall|c: SsCached| #[trigger]
        cache.ss.contains(c) && c.did == did ==> ss_may_cache(
            mem,
            caps,
            rta,
            Set::empty(),
            Set::empty(),
            c,
        )
}

/// With no cached entries, the caches are fresh.
pub proof fn lemma_no_cache_fresh(mem: PhysMem, caps: VtdCaps, rta: PhysAddr, did: u64)
    ensures
        vtd_fresh(mem, caps, rta, no_cache(), did),
{
}

/// Evictions and invalidations only remove entries, so they keep the caches fresh.
pub proof fn lemma_vtd_eviction_keeps_fresh(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
    did: u64,
)
    requires
        vtd_evicts(pre, post),
        vtd_fresh(mem, caps, rta, pre, did),
    ensures
        vtd_fresh(mem, caps, rta, post, did),
{
    assert(forall|c: ContextCached| #[trigger]
        post.context.contains(c) ==> pre.context.contains(c));
    assert(forall|e: IotlbCached| #[trigger] post.iotlb.contains(e) ==> pre.iotlb.contains(e));
    assert(forall|c: SsCached| #[trigger] post.ss.contains(c) ==> pre.ss.contains(c));
}

/// Once a global IOTLB invalidation, or a domain-selective one for domain-id `did`, completes,
/// the caches are fresh for `did` if every cached context entry is the valid context entry in
/// memory: no IOTLB or paging-structure-cache entry tagged with `did` is left. hv's deposits
/// rely on it: they change only second-stage tables, which leaves the context-cache fresh.
pub proof fn lemma_iotlb_invalidation_freshens(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
    inv: IotlbInvalidation,
    did: u64,
)
    requires
        iotlb_invalidate(caps, pre, post, inv),
        inv is Global || inv == (IotlbInvalidation::Domain { did }),
        forall|c: ContextCached| #[trigger]
            pre.context.contains(c) ==> context_may_cache(mem, caps, rta, c),
    ensures
        vtd_fresh(mem, caps, rta, post, did),
{
    assert(forall|c: ContextCached| #[trigger]
        post.context.contains(c) ==> pre.context.contains(c));
}

/// A context entry in memory has an address width of 1 to 3, so its walks have 3 to 5 levels.
proof fn lemma_context_aw(mem: PhysMem, caps: VtdCaps, rta: PhysAddr, source_id: u16)
    requires
        context_entry(mem, caps, rta, source_id) is Some,
    ensures
        1 <= context_aw(context_entry(mem, caps, rta, source_id)->0) <= 3,
{
}

/// A walk that reaches paging-structure-cache entry `c` starts at or above `c`'s level, and `c`
/// covers the address that it translates.
pub proof fn lemma_ss_reaches(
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
        1 <= c.level <= level,
        c.prefix == addr >> level_shift(c.level),
    decreases level,
{
    if level != c.level {
        let entry = mem(entry_addr(table, addr, level));
        lemma_ss_reaches(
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

/// A walk that reaches `d` for address `seen` reaches it for every other address that `d`
/// covers.
pub proof fn lemma_ss_reaches_other(
    mem: PhysMem,
    caps: VtdCaps,
    seen: DmaAddr,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    d: SsCached,
)
    requires
        ss_walk_reaches(mem, caps, seen, level, table, perms, d),
        level <= 5,
        d.prefix == addr >> level_shift(d.level),
    ensures
        ss_walk_reaches(mem, caps, addr, level, table, perms, d),
    decreases level,
{
    lemma_ss_reaches(mem, caps, seen, level, table, perms, d);
    lemma_prefix_above(seen, addr, d.level, level);
    assert(entry_addr(table, addr, level) == entry_addr(table, seen, level));
    if level > d.level {
        let entry = mem(entry_addr(table, seen, level));
        lemma_ss_reaches_other(
            mem,
            caps,
            seen,
            addr,
            (level - 1) as nat,
            entry & mask(51, 12),
            perms.and(ss_entry_perms(entry)),
            d,
        );
    }
}

/// A walk that reaches `d` and then continues below `d` to `c` reaches `c`.
pub proof fn lemma_ss_reaches_through(
    mem: PhysMem,
    caps: VtdCaps,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    d: SsCached,
    c: SsCached,
)
    requires
        ss_walk_reaches(mem, caps, addr, level, table, perms, d),
        ss_walk_reaches(mem, caps, addr, (d.level - 1) as nat, d.entry & mask(51, 12), d.perms, c),
    ensures
        ss_walk_reaches(mem, caps, addr, level, table, perms, c),
    decreases level,
{
    lemma_ss_reaches(mem, caps, addr, level, table, perms, d);
    lemma_ss_reaches(mem, caps, addr, (d.level - 1) as nat, d.entry & mask(51, 12), d.perms, c);
    if level > d.level {
        let entry = mem(entry_addr(table, addr, level));
        lemma_ss_reaches_through(
            mem,
            caps,
            addr,
            (level - 1) as nat,
            entry & mask(51, 12),
            perms.and(ss_entry_perms(entry)),
            d,
            c,
        );
    }
}

/// Walks from tables that agree in the bits that locate them reach the same entries.
pub proof fn lemma_ss_reaches_same_table(
    mem: PhysMem,
    caps: VtdCaps,
    addr: DmaAddr,
    level: nat,
    t1: PhysAddr,
    t2: PhysAddr,
    perms: Perms,
    c: SsCached,
)
    requires
        t1 & mask(51, 12) == t2 & mask(51, 12),
        ss_walk_reaches(mem, caps, addr, level, t1, perms, c),
    ensures
        ss_walk_reaches(mem, caps, addr, level, t2, perms, c),
{
    assert(entry_addr(t1, addr, level) == entry_addr(t2, addr, level));
}

/// A walk with no cached entries reaches `c` from the second-stage root.
proof fn lemma_root_reaches(
    mem: PhysMem,
    caps: VtdCaps,
    ctx: ContextEntry,
    addr: DmaAddr,
    c: SsCached,
)
    requires
        ss_walk_from_reaches(mem, caps, Set::empty(), ctx, addr, c),
    ensures
        ss_walk_reaches(mem, caps, addr, (context_aw(ctx) + 2) as nat, ctx.lo, Perms::all(), c),
{
    if !ss_walk_reaches(mem, caps, addr, (context_aw(ctx) + 2) as nat, ctx.lo, Perms::all(), c) {
        let d = choose|d: SsCached| #[trigger]
            Set::<SsCached>::empty().contains(d) && ss_usable_for(d, c.did, addr)
                && ss_walk_reaches(
                mem,
                caps,
                addr,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
                c,
            );
        assert(Set::<SsCached>::empty().contains(d));
    }
}

/// With fresh caches, a context entry that the hardware may use for `source_id` is the one in
/// memory.
proof fn lemma_fresh_context(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    did: u64,
    source_id: u16,
    ctx: ContextEntry,
)
    requires
        vtd_fresh(mem, caps, rta, cache, did),
        context_may_use(mem, caps, rta, cache.context, source_id, ctx),
    ensures
        context_entry(mem, caps, rta, source_id) == Some(ctx),
{
    if cache.context.contains(ContextCached { source_id, ctx }) {
        assert(context_may_cache(mem, caps, rta, ContextCached { source_id, ctx }));
    }
}

/// With fresh caches and consistent domains, a fresh paging-structure-cache entry for the
/// domain-id of context entry `ctx` in memory, which covers `addr`, is one that the walk for
/// `addr` from `ctx`'s second-stage root reaches.
proof fn lemma_fresh_ss_entry(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    source_id: u16,
    ctx: ContextEntry,
    addr: DmaAddr,
    d: SsCached,
)
    requires
        domains_consistent(mem, caps, rta),
        context_entry(mem, caps, rta, source_id) == Some(ctx),
        ss_may_cache(mem, caps, rta, Set::empty(), Set::empty(), d),
        ss_usable_for(d, context_did(ctx), addr),
    ensures
        ss_walk_reaches(mem, caps, addr, (context_aw(ctx) + 2) as nat, ctx.lo, Perms::all(), d),
{
    let (s2, ctx2, seen) = choose|s2: u16, ctx2: ContextEntry, seen: DmaAddr| #[trigger]
        context_may_use(mem, caps, rta, Set::empty(), s2, ctx2) && #[trigger] ss_walk_from_reaches(
            mem,
            caps,
            Set::empty(),
            ctx2,
            seen,
            d,
        );
    assert(!Set::<ContextCached>::empty().contains(ContextCached { source_id: s2, ctx: ctx2 }));
    lemma_root_reaches(mem, caps, ctx2, seen, d);
    assert(same_second_stage(ctx2, ctx));
    lemma_context_aw(mem, caps, rta, source_id);
    let levels = (context_aw(ctx) + 2) as nat;
    lemma_ss_reaches_other(mem, caps, seen, addr, levels, ctx2.lo, Perms::all(), d);
    lemma_ss_reaches_same_table(mem, caps, addr, levels, ctx2.lo, ctx.lo, Perms::all(), d);
}

/// With fresh caches and consistent domains, a translation that the hardware may compute for a
/// request with context entry `ctx` in memory, resuming below a cached entry or not, is the
/// translation in memory.
pub proof fn lemma_fresh_translation(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    did: u64,
    source_id: u16,
    ctx: ContextEntry,
    addr: DmaAddr,
    t: Option<SsTranslation>,
)
    requires
        domains_consistent(mem, caps, rta),
        vtd_fresh(mem, caps, rta, cache, did),
        context_entry(mem, caps, rta, source_id) == Some(ctx),
        context_did(ctx) == did,
        ss_may_translate(mem, caps, cache.ss, ctx, addr, t),
    ensures
        t == ss_translate(mem, caps, ctx, addr),
{
    if t != ss_translate(mem, caps, ctx, addr) {
        let d = choose|d: SsCached| #[trigger]
            cache.ss.contains(d) && ss_usable_for(d, context_did(ctx), addr) && t == ss_walk_from(
                mem,
                caps,
                addr,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
            );
        assert(ss_may_cache(mem, caps, rta, Set::empty(), Set::empty(), d));
        lemma_fresh_ss_entry(mem, caps, rta, source_id, ctx, addr, d);
        lemma_resume_matches_walk(
            mem,
            caps,
            addr,
            (context_aw(ctx) + 2) as nat,
            ctx.lo,
            Perms::all(),
            d,
        );
    }
}

/// With fresh caches and consistent domains, an IOTLB entry for `did` that the hardware may
/// cache may be cached with no other entry cached.
proof fn lemma_fresh_iotlb_fill(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    did: u64,
    e: IotlbCached,
)
    requires
        domains_consistent(mem, caps, rta),
        vtd_fresh(mem, caps, rta, cache, did),
        iotlb_may_cache(mem, caps, rta, cache, e),
        e.did == did,
    ensures
        iotlb_may_cache(mem, caps, rta, no_cache(), e),
{
    let (ctx, addr, t) = choose|ctx: ContextEntry, addr: DmaAddr, t: SsTranslation| #[trigger]
        ss_may_translate(mem, caps, cache.ss, ctx, addr, Some(t)) && {
            &&& context_may_use(mem, caps, rta, cache.context, e.source_id, ctx)
            &&& e.did == context_did(ctx) && !in_interrupt_range(addr)
            &&& e.prefix == addr >> e.t.size.shift() && fractures(t, addr, e.t)
        };
    lemma_fresh_context(mem, caps, rta, cache, did, e.source_id, ctx);
    lemma_fresh_translation(mem, caps, rta, cache, did, e.source_id, ctx, addr, Some(t));
    assert(ss_may_translate(mem, caps, no_cache().ss, ctx, addr, Some(t)));
    assert(context_may_use(mem, caps, rta, no_cache().context, e.source_id, ctx));
}

/// With fresh caches and consistent domains, a paging-structure-cache entry for `did` that the
/// hardware may cache may be cached with no other entry cached.
proof fn lemma_fresh_ss_fill(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    did: u64,
    c: SsCached,
)
    requires
        domains_consistent(mem, caps, rta),
        vtd_fresh(mem, caps, rta, cache, did),
        ss_may_cache(mem, caps, rta, cache.context, cache.ss, c),
        c.did == did,
    ensures
        ss_may_cache(mem, caps, rta, Set::empty(), Set::empty(), c),
{
    let (s, ctx, addr) = choose|s: u16, ctx: ContextEntry, addr: DmaAddr| #[trigger]
        context_may_use(mem, caps, rta, cache.context, s, ctx) && #[trigger] ss_walk_from_reaches(
            mem,
            caps,
            cache.ss,
            ctx,
            addr,
            c,
        );
    lemma_fresh_context(mem, caps, rta, cache, did, s, ctx);
    let levels = (context_aw(ctx) + 2) as nat;
    if !ss_walk_reaches(mem, caps, addr, levels, ctx.lo, Perms::all(), c) {
        let d = choose|d: SsCached| #[trigger]
            cache.ss.contains(d) && ss_usable_for(d, c.did, addr) && ss_walk_reaches(
                mem,
                caps,
                addr,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
                c,
            );
        assert(ss_may_cache(mem, caps, rta, Set::empty(), Set::empty(), d));
        lemma_fresh_ss_entry(mem, caps, rta, s, ctx, addr, d);
        lemma_ss_reaches_through(mem, caps, addr, levels, ctx.lo, Perms::all(), d, c);
    }
    assert(ss_walk_from_reaches(mem, caps, Set::empty(), ctx, addr, c));
    assert(context_may_use(mem, caps, rta, Set::empty(), s, ctx));
}

/// With consistent domains, a fill keeps fresh caches fresh: the hardware caches only entries
/// that walks of memory, or walks resumed below fresh cached entries, reach.
pub proof fn lemma_vtd_fill_keeps_fresh(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
    did: u64,
)
    requires
        domains_consistent(mem, caps, rta),
        vtd_fresh(mem, caps, rta, pre, did),
        vtd_fill(mem, caps, rta, pre, post),
    ensures
        vtd_fresh(mem, caps, rta, post, did),
{
    if exists|c: ContextCached| #[trigger]
        context_may_cache(mem, caps, rta, c) && post == (VtdCache {
            context: pre.context.insert(c),
            ..pre
        }) {
        let c = choose|c: ContextCached| #[trigger]
            context_may_cache(mem, caps, rta, c) && post == VtdCache {
                context: pre.context.insert(c),
                ..pre
            };
        assert forall|x: ContextCached| #[trigger]
            post.context.contains(x) implies context_may_cache(mem, caps, rta, x) by {
            if x != c {
                assert(pre.context.contains(x));
            }
        }
    } else if exists|e: IotlbCached| #[trigger]
        iotlb_may_cache(mem, caps, rta, pre, e) && post == (VtdCache {
            iotlb: pre.iotlb.insert(e),
            ..pre
        }) {
        let e = choose|e: IotlbCached| #[trigger]
            iotlb_may_cache(mem, caps, rta, pre, e) && post == VtdCache {
                iotlb: pre.iotlb.insert(e),
                ..pre
            };
        if e.did == did {
            lemma_fresh_iotlb_fill(mem, caps, rta, pre, did, e);
        }
        assert forall|x: IotlbCached| #[trigger]
            post.iotlb.contains(x) && x.did == did implies iotlb_may_cache(
            mem,
            caps,
            rta,
            no_cache(),
            x,
        ) by {
            if x != e {
                assert(pre.iotlb.contains(x));
            }
        }
    } else {
        let c = choose|c: SsCached| #[trigger]
            ss_may_cache(mem, caps, rta, pre.context, pre.ss, c) && post == VtdCache {
                ss: pre.ss.insert(c),
                ..pre
            };
        if c.did == did {
            lemma_fresh_ss_fill(mem, caps, rta, pre, did, c);
        }
        assert forall|x: SsCached| #[trigger]
            post.ss.contains(x) && x.did == did implies ss_may_cache(
            mem,
            caps,
            rta,
            Set::empty(),
            Set::empty(),
            x,
        ) by {
            if x != c {
                assert(pre.ss.contains(x));
            }
        }
    }
}

} // verus!
