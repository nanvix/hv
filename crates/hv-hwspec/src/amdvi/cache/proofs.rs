// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the caches of an AMD IOMMU: with nothing cached, a request accesses what the tables
//! in memory give it; a walk resumed below a page directory entry that the walk of the same
//! address reaches gives what that walk gives; INVALIDATE_IOMMU_ALL empties the caches; and the
//! INVALIDATE_IOMMU_PAGES that the specification advises for a whole domain covers all of it.

use vstd::prelude::*;

use super::*;
use crate::addr::*;
use crate::amdvi::*;
use crate::bits::*;
use crate::table::*;

verus! {

/// Caches that hold nothing.
pub open spec fn no_cache() -> AmdViCache {
    AmdViCache { dtes: Set::empty(), pdes: Set::empty(), translations: Set::empty() }
}

/// With nothing cached, a request may access the frame that contains `pa`, under DomainID
/// `domain`, exactly when its device has an entry in the device table, with that DomainID, and
/// `outcome` may access the frame.
pub proof fn lemma_no_cache_access(
    mem: PhysMem,
    regs: AmdViRegs,
    req: AmdDmaRequest,
    domain: u64,
    pa: PhysAddr,
)
    ensures
        dma_may_access(mem, regs, no_cache(), req, domain, pa) == (dte(
            mem,
            regs,
            req.device_id,
        ) matches Some(d) && domain == dte_domain(d) && may_access_frame(
            outcome(mem, regs, req),
            pa,
        )),
{
    let cache = no_cache();
    if dma_may_access(mem, regs, cache, req, domain, pa) {
        let (d, w) = choose|d: Dte, w: IoWalk| #[trigger]
            dte_may_use(mem, regs, cache, req.device_id, d) && #[trigger] may_walk(
                mem,
                regs,
                cache,
                d,
                req.addr,
                w,
            ) && domain == dte_domain(d) && may_access_frame(outcome_with(regs, d, req, w), pa);
        assert(!cache.dtes.contains(DteCached { device_id: req.device_id, dte: d }));
        assert(w == io_walk(mem, regs, d, req.addr));
    }
    if let Some(d) = dte(mem, regs, req.device_id) {
        let w = io_walk(mem, regs, d, req.addr);
        assert(dte_may_use(mem, regs, cache, req.device_id, d));
        assert(may_walk(mem, regs, cache, d, req.addr, w));
    }
}

/// A walk resumed below page directory entry `c`, which the walk of `addr` from the table at
/// `table`, at `level`, with permissions `perms`, reaches, gives what that walk gives.
pub proof fn lemma_resume_matches_walk(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: PdeCached,
)
    requires
        walk_reaches(mem, regs, addr, level, table, perms, c),
    ensures
        io_walk_from(mem, regs, addr, level, table, perms) == pde_resume(
            mem,
            regs,
            addr,
            c,
            Perms::all(),
        ),
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    let p = perms.and(io_entry_perms(entry));
    if level == c.level {
        assert(c.perms.and(Perms::all()) == c.perms);
    } else {
        lemma_resume_matches_walk(mem, regs, addr, next, entry & mask(51, 12), p, c);
    }
}

/// Once INVALIDATE_IOMMU_ALL completes, the caches hold nothing (§2.4.8).
pub proof fn lemma_all_invalidation_empties(pre: AmdViCache, post: AmdViCache)
    requires
        amdvi_invalidate(pre, post, AmdViInvalidation::All),
    ensures
        post == no_cache(),
{
    assert(post.dtes =~= Set::empty());
    assert(post.pdes =~= Set::empty());
    assert(post.translations =~= Set::empty());
}

/// The lowest zero bit of 7FFF_FFFF_FFFF_F000h at or above bit `i`, for `i` from 12 to 63, is bit
/// 63.
pub proof fn lemma_lowest_zero_top(i: nat)
    requires
        12 <= i <= 63,
    ensures
        lowest_zero_from(0x7fff_ffff_ffff_f000, i) == Some(63nat),
    decreases 63 - i,
{
    let v: u64 = 0x7fff_ffff_ffff_f000;
    let j = i as u64;
    if i < 63 {
        assert(v & (1u64 << j) != 0) by (bit_vector)
            requires
                v == 0x7fff_ffff_ffff_f000u64,
                12 <= j < 63,
        ;
        lemma_lowest_zero_top(i + 1);
    } else {
        assert(v & (1u64 << 63u64) == 0) by (bit_vector)
            requires
                v == 0x7fff_ffff_ffff_f000u64,
        ;
    }
}

/// INVALIDATE_IOMMU_PAGES with S and PDE set and address bits 62:12 set, as the specification
/// advises for a whole domain (§2.4.3), covers every cached translation of the domain and every
/// page directory entry that a walk can reach for it, and drains every request in flight under it
/// that isn't pretranslated.
pub proof fn lemma_whole_domain(domain: u64, c: PdeCached, e: TranslationCached, p: AmdPendingDma)
    requires
        1 <= c.level <= 5,
    ensures
        ({
            let inv = AmdViInvalidation::Pages {
                domain,
                addr: 0x7fff_ffff_ffff_f000,
                s: true,
                pde: true,
            };
            &&& pde_inv_covers(inv, c) == (c.domain == domain)
            &&& translation_inv_covers(inv, e) == (e.domain == domain)
            &&& inv_drains(inv, p) == (p.domain == domain && !p.req.pretranslated)
        }),
{
    lemma_lowest_zero_top(12);
    assert(pages_shift(0x7fff_ffff_ffff_f000, true) == Some(64nat));
}

} // verus!
