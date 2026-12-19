// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: what keeps an AMD IOMMU's caches holding only what hv allows (`cache_ok`), and what a
//! request reaches through them. A translation that the IOMMU finds as a cached one answers to the
//! memory that the cached one came from; anything else, to memory as it is, through the caches
//! without their translations, which are fresh for `DOMAIN` (hwspec's `amdvi_fresh`).

use super::{cache_ok, confined, same_dtes, tables_ok, translation_ok};
use crate::amdvi::dte::DOMAIN;
use hv_hwspec::addr::{DmaAddr, Perms, PhysAddr, PhysMem, frame_number};
use hv_hwspec::amdvi::cache::proofs::{
    amdvi_fresh, lemma_all_invalidation_empties, lemma_amdvi_fill_keeps_fresh,
    lemma_amdvi_fresh_access, lemma_fresh_cached_fill, lemma_fresh_pde_fill, lemma_no_cache_access,
    lemma_whole_domain, no_cache, whole_domain,
};
use hv_hwspec::amdvi::cache::*;
use hv_hwspec::amdvi::*;
use vstd::prelude::*;

verus! {

/// `cache` without its translations: what the IOMMU walks memory with.
spec fn walk_cache(cache: AmdViCache) -> AmdViCache {
    AmdViCache { translations: Set::empty(), ..cache }
}

/// Caches that hold only what hv allows are fresh for `DOMAIN` without their translations.
proof fn lemma_walk_fresh(pm: PhysMem, regs: AmdViRegs, cache: AmdViCache, allowed: Set<nat>)
    requires
        cache_ok(pm, regs, cache, allowed),
    ensures
        amdvi_fresh(pm, regs, walk_cache(cache), DOMAIN as u64),
{
    assert(forall|e: TranslationCached| !#[trigger] walk_cache(cache).translations.contains(e));
}

/// A walk that the model leaves open is open without the cached translations too: a cached
/// translation is never an open walk.
proof fn lemma_open_walk(pm: PhysMem, regs: AmdViRegs, pre: AmdViCache, d: Dte, a: DmaAddr)
    requires
        may_walk_open(pm, regs, pre, d, a),
    ensures
        may_walk_open(pm, regs, walk_cache(pre), d, a),
{
    if exists|p: Perms| #[trigger] may_walk_tables(pm, regs, pre, d, a, IoWalk::Open, p) {
        let p = choose|p: Perms| #[trigger] may_walk_tables(pm, regs, pre, d, a, IoWalk::Open, p);
        assert(walk_cache(pre).pdes == pre.pdes);
        assert(may_walk_tables(pm, regs, walk_cache(pre), d, a, IoWalk::Open, p));
    }
}

/// A page directory entry that the IOMMU may cache, it may cache without the cached translations,
/// below which no walk resumes.
proof fn lemma_pde_walks(pm: PhysMem, regs: AmdViRegs, pre: AmdViCache, c: PdeCached)
    requires
        pde_may_cache(pm, regs, pre, c),
    ensures
        pde_may_cache(pm, regs, walk_cache(pre), c),
{
    let w = walk_cache(pre);
    assert(w.pdes == pre.pdes);
    if exists|i: u16, d: Dte, a: DmaAddr| #[trigger]
        dte_may_use(pm, regs, pre, i, d) && #[trigger] pde_reaches(pm, regs, pre, d, a, c) {
        let (i, d, a) = choose|i: u16, d: Dte, a: DmaAddr| #[trigger]
            dte_may_use(pm, regs, pre, i, d) && #[trigger] pde_reaches(pm, regs, pre, d, a, c);
        assert(dte_may_use(pm, regs, w, i, d) && pde_reaches(pm, regs, w, d, a, c));
    } else if exists|i: u16, d: Dte, a: DmaAddr| #[trigger]
        dte_may_use(pm, regs, pre, i, d) && #[trigger] pde_faults(pm, regs, pre, d, a, c) {
        let (i, d, a) = choose|i: u16, d: Dte, a: DmaAddr| #[trigger]
            dte_may_use(pm, regs, pre, i, d) && #[trigger] pde_faults(pm, regs, pre, d, a, c);
        assert(dte_may_use(pm, regs, w, i, d) && pde_faults(pm, regs, w, d, a, c));
    } else {
        let (i, d, a) = choose|i: u16, d: Dte, a: DmaAddr| #[trigger]
            dte_may_use(pm, regs, pre, i, d) && #[trigger] may_walk_open(pm, regs, pre, d, a)
                && pde_usable_for(c, dte_domain(d), a);
        lemma_open_walk(pm, regs, pre, d, a);
        assert(dte_may_use(pm, regs, w, i, d));
    }
}

/// A translation under `DOMAIN` that the IOMMU may cache without the cached translations is one
/// that hv allows, from memory as it is: the caches are fresh without them, and stay fresh through
/// its fill.
proof fn lemma_walk_fill(
    pm: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    allowed: Set<nat>,
    e: TranslationCached,
)
    requires
        cache_ok(pm, regs, pre, allowed),
        tables_ok(pm, regs, allowed),
        translation_may_cache(pm, regs, walk_cache(pre), e),
        e.domain == DOMAIN as u64,
    ensures
        translation_ok(pm, regs, e, allowed),
{
    let w = walk_cache(pre);
    let filled = AmdViCache { translations: w.translations.insert(e), ..w };
    lemma_walk_fresh(pm, regs, pre, allowed);
    assert(amdvi_fill(pm, regs, w, filled));
    lemma_amdvi_fill_keeps_fresh(pm, regs, w, filled, DOMAIN as u64);
    assert(filled.translations.contains(e) && same_dtes(pm, pm, regs));
}

/// A part `e`, under `DOMAIN`, of translation `t`, which the IOMMU finds for `a` through entry `d`
/// that it may use for device `i`, is one that hv allows: a part of a cached translation, from the
/// memory that the cached one came from, which holds `d` too (hwspec's `lemma_fresh_cached_fill`),
/// and a part of any other, from memory as it is.
proof fn lemma_fill_found(
    pm: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    allowed: Set<nat>,
    e: TranslationCached,
    i: u16,
    d: Dte,
    a: DmaAddr,
    t: IoTranslation,
)
    requires
        cache_ok(pm, regs, pre, allowed),
        tables_ok(pm, regs, allowed),
        dte_may_use(pm, regs, pre, i, d),
        may_walk_tables(pm, regs, pre, d, a, IoWalk::Translated(t), e.entry_perms),
        e.domain == DOMAIN as u64 && e.domain == dte_domain(d),
        e.prefix == a >> e.t.size.shift() && fractures(t, a, e.t),
    ensures
        translation_ok(pm, regs, e, allowed),
{
    assert(dte(pm, regs, i) == Some(d));
    if exists|x: TranslationCached| #[trigger]
        pre.translations.contains(x) && translation_usable_for(x, dte_domain(d), a) && {
            &&& e.entry_perms == x.entry_perms || e.entry_perms == dte_perms(d)
            &&& IoWalk::Translated(t) == IoWalk::Translated(x.t)
        } {
        let x = choose|x: TranslationCached| #[trigger]
            pre.translations.contains(x) && translation_usable_for(x, dte_domain(d), a) && {
                &&& e.entry_perms == x.entry_perms || e.entry_perms == dte_perms(d)
                &&& IoWalk::Translated(t) == IoWalk::Translated(x.t)
            };
        assert(translation_ok(pm, regs, x, allowed));
        let m = choose|m: PhysMem| #[trigger]
            translation_may_cache(m, regs, no_cache(), x) && same_dtes(m, pm, regs) && tables_ok(
                m,
                regs,
                allowed,
            );
        assert(dte(m, regs, i) == dte(pm, regs, i));
        lemma_fresh_cached_fill(m, regs, DOMAIN as u64, i, d, a, x, e);
    } else {
        let w = walk_cache(pre);
        assert(w.pdes == pre.pdes && dte_may_use(pm, regs, w, i, d));
        assert(may_walk_tables(pm, regs, w, d, a, IoWalk::Translated(t), e.entry_perms));
        lemma_walk_fill(pm, regs, pre, allowed, e);
    }
}

/// A translation under `DOMAIN` that the IOMMU may cache is one that hv allows: a part of what a
/// walk finds (`lemma_fill_found`), and one that a walk faults at or leaves open, from memory as
/// it is.
proof fn lemma_fill_translation(
    pm: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    allowed: Set<nat>,
    e: TranslationCached,
)
    requires
        cache_ok(pm, regs, pre, allowed),
        tables_ok(pm, regs, allowed),
        translation_may_cache(pm, regs, pre, e),
        e.domain == DOMAIN as u64,
    ensures
        translation_ok(pm, regs, e, allowed),
{
    let w = walk_cache(pre);
    assert(w.pdes == pre.pdes);
    if exists|i: u16, d: Dte, a: DmaAddr, t: IoTranslation| #[trigger]
        dte_may_use(pm, regs, pre, i, d) && #[trigger] may_walk_tables(
            pm,
            regs,
            pre,
            d,
            a,
            IoWalk::Translated(t),
            e.entry_perms,
        ) && {
            &&& e.domain == dte_domain(d) && e.prefix == a >> e.t.size.shift()
            &&& fractures(t, a, e.t)
        } {
        let (i, d, a, t) = choose|i: u16, d: Dte, a: DmaAddr, t: IoTranslation| #[trigger]
            dte_may_use(pm, regs, pre, i, d) && #[trigger] may_walk_tables(
                pm,
                regs,
                pre,
                d,
                a,
                IoWalk::Translated(t),
                e.entry_perms,
            ) && {
                &&& e.domain == dte_domain(d) && e.prefix == a >> e.t.size.shift()
                &&& fractures(t, a, e.t)
            };
        lemma_fill_found(pm, regs, pre, allowed, e, i, d, a, t);
    } else if exists|i: u16, d: Dte, a: DmaAddr, c: PdeCached| #[trigger]
        dte_may_use(pm, regs, pre, i, d) && #[trigger] pde_faults(pm, regs, pre, d, a, c) && {
            &&& e.domain == dte_domain(d) && e.entry_perms == c.entry_perms
            &&& e.prefix == a >> e.t.size.shift() && e.t.perms == c.perms
            &&& c.level <= 3 ==> fractures(faulting_translation(c), a, e.t)
        } {
        let (i, d, a, c) = choose|i: u16, d: Dte, a: DmaAddr, c: PdeCached| #[trigger]
            dte_may_use(pm, regs, pre, i, d) && #[trigger] pde_faults(pm, regs, pre, d, a, c) && {
                &&& e.domain == dte_domain(d) && e.entry_perms == c.entry_perms
                &&& e.prefix == a >> e.t.size.shift() && e.t.perms == c.perms
                &&& c.level <= 3 ==> fractures(faulting_translation(c), a, e.t)
            };
        assert(dte_may_use(pm, regs, w, i, d) && pde_faults(pm, regs, w, d, a, c));
        lemma_walk_fill(pm, regs, pre, allowed, e);
    } else {
        let (i, d, a) = choose|i: u16, d: Dte, a: DmaAddr| #[trigger]
            dte_may_use(pm, regs, pre, i, d) && #[trigger] may_walk_open(pm, regs, pre, d, a)
                && e.domain == dte_domain(d) && e.prefix == a >> e.t.size.shift();
        lemma_open_walk(pm, regs, pre, d, a);
        assert(dte_may_use(pm, regs, w, i, d));
        lemma_walk_fill(pm, regs, pre, allowed, e);
    }
}

/// Once INVALIDATE_IOMMU_ALL completes, the caches hold nothing (§2.4.8), so they hold only what
/// hv allows, for any frames: the end of an IOMMU's bring-up, whose first commands are
/// INVALIDATE_IOMMU_ALL and a COMPLETION_WAIT.
pub proof fn lemma_global(
    pm: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    post: AmdViCache,
    allowed: Set<nat>,
)
    requires
        amdvi_invalidate(pre, post, AmdViInvalidation::All),
    ensures
        cache_ok(pm, regs, post, allowed),
{
    lemma_all_invalidation_empties(pre, post);
}

/// Once the drain's INVALIDATE_IOMMU_PAGES for the whole of `DOMAIN` completes (`whole_domain`),
/// the caches hold no page directory entry or translation under `DOMAIN` (hwspec's
/// `lemma_whole_domain`), so they hold only what hv allows, for any frames: hv's drain.
pub proof fn lemma_drain(
    pm: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    post: AmdViCache,
    allowed: Set<nat>,
    after: Set<nat>,
)
    requires
        cache_ok(pm, regs, pre, allowed),
        amdvi_invalidate(pre, post, whole_domain(DOMAIN as u64)),
    ensures
        cache_ok(pm, regs, post, after),
{
    assert(forall|c: DteCached| #[trigger] post.dtes.contains(c) ==> pre.dtes.contains(c));
    assert forall|c: PdeCached| #[trigger] post.pdes.contains(c) implies c.domain
        != DOMAIN as u64 by {
        lemma_whole_domain(DOMAIN as u64, c, arbitrary(), arbitrary());
    }
    assert forall|e: TranslationCached| #[trigger] post.translations.contains(e) implies e.domain
        != DOMAIN as u64 by {
        lemma_whole_domain(DOMAIN as u64, arbitrary(), e, arbitrary());
    }
}

/// Evictions keep the caches holding only what hv allows.
pub proof fn lemma_evict(
    pm: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    post: AmdViCache,
    allowed: Set<nat>,
)
    requires
        cache_ok(pm, regs, pre, allowed),
        amdvi_evicts(pre, post),
    ensures
        cache_ok(pm, regs, post, allowed),
{
    assert(forall|c: DteCached| #[trigger] post.dtes.contains(c) ==> pre.dtes.contains(c));
    assert(forall|c: PdeCached| #[trigger] post.pdes.contains(c) ==> pre.pdes.contains(c));
    assert(forall|e: TranslationCached| #[trigger]
        post.translations.contains(e) ==> pre.translations.contains(e));
}

/// The caches hold only what hv allows for any frames that include `allowed`.
pub proof fn lemma_widen(
    pm: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    allowed: Set<nat>,
    wider: Set<nat>,
)
    requires
        cache_ok(pm, regs, cache, allowed),
        allowed <= wider,
    ensures
        cache_ok(pm, regs, cache, wider),
{
    assert forall|e: TranslationCached| #[trigger]
        cache.translations.contains(e) && e.domain == DOMAIN as u64 implies translation_ok(
        pm,
        regs,
        e,
        wider,
    ) by {
        let m = choose|m: PhysMem| #[trigger]
            translation_may_cache(m, regs, no_cache(), e) && same_dtes(m, pm, regs) && tables_ok(
                m,
                regs,
                allowed,
            );
        assert(confined(m, regs, wider));
    }
}

/// A fill keeps the caches holding only what hv allows, when memory holds tables like hv's.
pub proof fn lemma_fill(
    pm: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    post: AmdViCache,
    allowed: Set<nat>,
)
    requires
        cache_ok(pm, regs, pre, allowed),
        tables_ok(pm, regs, allowed),
        amdvi_fill(pm, regs, pre, post),
    ensures
        cache_ok(pm, regs, post, allowed),
{
    if exists|c: DteCached| #[trigger]
        dte_may_cache(pm, regs, c) && post == (AmdViCache { dtes: pre.dtes.insert(c), ..pre }) {
        let c = choose|c: DteCached| #[trigger]
            dte_may_cache(pm, regs, c) && post == AmdViCache { dtes: pre.dtes.insert(c), ..pre };
        assert(forall|x: DteCached| #[trigger]
            post.dtes.contains(x) ==> x == c || pre.dtes.contains(x));
    } else if exists|c: PdeCached| #[trigger]
        pde_may_cache(pm, regs, pre, c) && post == (AmdViCache {
            pdes: pre.pdes.insert(c),
            ..pre
        }) {
        let c = choose|c: PdeCached| #[trigger]
            pde_may_cache(pm, regs, pre, c) && post == AmdViCache {
                pdes: pre.pdes.insert(c),
                ..pre
            };
        if c.domain == DOMAIN as u64 {
            lemma_pde_walks(pm, regs, pre, c);
            lemma_walk_fresh(pm, regs, pre, allowed);
            lemma_fresh_pde_fill(pm, regs, walk_cache(pre), DOMAIN as u64, c);
        }
        assert(forall|x: PdeCached| #[trigger]
            post.pdes.contains(x) ==> x == c || pre.pdes.contains(x));
    } else {
        let e = choose|e: TranslationCached| #[trigger]
            translation_may_cache(pm, regs, pre, e) && post == AmdViCache {
                translations: pre.translations.insert(e),
                ..pre
            };
        if e.domain == DOMAIN as u64 {
            lemma_fill_translation(pm, regs, pre, allowed, e);
        }
        assert(forall|x: TranslationCached| #[trigger]
            post.translations.contains(x) ==> x == e || pre.translations.contains(x));
    }
}

/// Through cached translation `e` under `DOMAIN`, which hv allows, a request from a device whose
/// entry in memory is `d` reaches only frames in `allowed`: what `e` alone gives it, it gave in
/// the memory that `e` came from, which held `d` too.
proof fn lemma_hit(
    pm: PhysMem,
    regs: AmdViRegs,
    allowed: Set<nat>,
    e: TranslationCached,
    req: AmdDmaRequest,
    d: Dte,
    w: IoWalk,
    pa: PhysAddr,
)
    requires
        translation_ok(pm, regs, e, allowed),
        dte(pm, regs, req.device_id) == Some(d),
        walks(regs, d) && dte_domain(d) == DOMAIN as u64,
        translation_usable_for(e, DOMAIN as u64, req.addr),
        w == with_perms(e.t, e.entry_perms) || w == with_perms(e.t, dte_perms(d)),
        may_access_frame(outcome_with(regs, d, req, w), pa),
    ensures
        allowed.contains(frame_number(pa) as nat),
{
    let m = choose|m: PhysMem| #[trigger]
        translation_may_cache(m, regs, no_cache(), e) && same_dtes(m, pm, regs) && tables_ok(
            m,
            regs,
            allowed,
        );
    let one = AmdViCache { translations: Set::empty().insert(e), ..no_cache() };
    assert(dte(m, regs, req.device_id) == dte(pm, regs, req.device_id));
    assert(one.translations.contains(e));
    assert(forall|x: TranslationCached| #[trigger] one.translations.contains(x) ==> x == e);
    assert(amdvi_fresh(m, regs, one, DOMAIN as u64));
    assert(dte_may_use(m, regs, one, req.device_id, d) && may_walk(m, regs, one, d, req.addr, w));
    lemma_amdvi_fresh_access(m, regs, one, req, DOMAIN as u64, pa);
    lemma_no_cache_access(m, regs, req, DOMAIN as u64, pa);
}

/// Through caches that hold only what hv allows, a request reaches only frames in `allowed`, when
/// memory holds tables like hv's: through a cached translation, what it reached in the memory that
/// the translation came from (`lemma_hit`), and otherwise what memory gives it.
pub proof fn lemma_access(
    pm: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    allowed: Set<nat>,
    req: AmdDmaRequest,
    domain: u64,
    pa: PhysAddr,
)
    requires
        cache_ok(pm, regs, cache, allowed),
        tables_ok(pm, regs, allowed),
        dma_may_access(pm, regs, cache, req, domain, pa),
    ensures
        allowed.contains(frame_number(pa) as nat),
{
    let (d, w) = choose|d: Dte, w: IoWalk| #[trigger]
        dte_may_use(pm, regs, cache, req.device_id, d) && #[trigger] may_walk(
            pm,
            regs,
            cache,
            d,
            req.addr,
            w,
        ) && domain == dte_domain(d) && may_access_frame(outcome_with(regs, d, req, w), pa);
    assert(dte(pm, regs, req.device_id) == Some(d));
    if w == io_walk(pm, regs, d, req.addr) {
        assert(outcome(pm, regs, req) == outcome_with(regs, d, req, w));
    } else if exists|e: TranslationCached| #[trigger]
        cache.translations.contains(e) && translation_usable_for(e, dte_domain(d), req.addr) && (w
            == with_perms(e.t, e.entry_perms) || w == with_perms(e.t, dte_perms(d))) {
        let e = choose|e: TranslationCached| #[trigger]
            cache.translations.contains(e) && translation_usable_for(e, dte_domain(d), req.addr)
                && (w == with_perms(e.t, e.entry_perms) || w == with_perms(e.t, dte_perms(d)));
        lemma_hit(pm, regs, allowed, e, req, d, w, pa);
    } else {
        let wc = walk_cache(cache);
        lemma_walk_fresh(pm, regs, cache, allowed);
        assert(wc.pdes == cache.pdes && dte_may_use(pm, regs, wc, req.device_id, d));
        assert(may_walk(pm, regs, wc, d, req.addr, w));
        lemma_amdvi_fresh_access(pm, regs, wc, req, DOMAIN as u64, pa);
        lemma_no_cache_access(pm, regs, req, DOMAIN as u64, pa);
    }
}

} // verus!
