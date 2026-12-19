// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the caches of an AMD IOMMU: with nothing cached, a request accesses what the tables
//! in memory give it; a walk resumed below a page directory entry that the walk of the same address
//! reaches gives what that walk gives; INVALIDATE_IOMMU_ALL empties the caches; the
//! INVALIDATE_IOMMU_PAGES that the specification advises for a whole domain covers all of it; and,
//! as `iotlb::proofs` does for VT-d, when the caches are fresh for a domain (`amdvi_fresh`), which
//! evictions keep, those invalidations restore, and fills keep under well-formed tables
//! (`domain_tables_ok`), what they drain, and what fresh caches give a request. For the walks
//! behind freshness: well-formed tables whose entries that aren't present are inert make every
//! fault harmless and no walk open, a walk's starting permissions only AND into its translation,
//! and a walk resumed below an entry that it reaches, for any address that the entry covers, gives
//! that walk's result.

use vstd::prelude::*;

use super::*;
use crate::addr::*;
use crate::amdvi::*;
use crate::bits::*;
use crate::iotlb::proofs::lemma_shift_more;
use crate::table::*;
use crate::tlb::proofs::lemma_prefix_above;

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
/// advises for a whole domain (§2.4.3), covers every cached translation and page directory entry
/// of the domain, and drains every request in flight under it that isn't pretranslated.
pub proof fn lemma_whole_domain(domain: u64, c: PdeCached, e: TranslationCached, p: AmdPendingDma)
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

/// Whether device table entries `a` and `b` translate alike: the same TV, Mode, root pointer, IR,
/// and IW.
pub open spec fn same_translation(a: Dte, b: Dte) -> bool {
    &&& dte_tv(a) == dte_tv(b) && dte_mode(a) == dte_mode(b)
    &&& a.lo & mask(51, 12) == b.lo & mask(51, 12) && dte_perms(a) == dte_perms(b)
}

/// Whether the valid device table entries in memory that share a DomainID translate alike.
/// Software must keep them so, since the IOMMU tags cached translations and page directory entries
/// with the DomainID alone (§2.4.3).
pub open spec fn amdvi_domains_consistent(mem: PhysMem, regs: AmdViRegs) -> bool {
    forall|i: u16, j: u16|
        #![trigger dte(mem, regs, i), dte(mem, regs, j)]
        dte(mem, regs, i) is Some && dte(mem, regs, j) is Some && dte_v(dte(mem, regs, i)->0)
            && dte_v(dte(mem, regs, j)->0) && dte_domain(dte(mem, regs, i)->0) == dte_domain(
            dte(mem, regs, j)->0,
        ) ==> same_translation(dte(mem, regs, i)->0, dte(mem, regs, j)->0)
}

/// Whether cached page directory entry `c` is harmless: its Next Level is 0, so a walk resumed
/// below it faults, and the permissions accumulated with it grant neither reads nor writes. A leaf
/// that hv's driver turns from not present to present may stay cached so, as the faulting entry
/// that it was (§2.1.3), until its invalidation completes.
pub open spec fn pde_harmless(c: PdeCached) -> bool {
    bits(c.entry, 11, 9) == 0 && !c.perms.read && !c.perms.write
}

/// Whether every cached entry that a request under DomainID `did` may use agrees with the tables
/// in memory: each cached device table entry is the one in memory for its DeviceID, each
/// translation cached under `did` may be cached with nothing else cached, and so may each page
/// directory entry cached under `did`, unless it's harmless (`pde_harmless`). Entries under other
/// DomainIDs are unconstrained. It's the counterpart of `iotlb::proofs::vtd_fresh`.
pub open spec fn amdvi_fresh(mem: PhysMem, regs: AmdViRegs, cache: AmdViCache, did: u64) -> bool {
    &&& forall|c: DteCached| #[trigger] cache.dtes.contains(c) ==> dte_may_cache(mem, regs, c)
    &&& forall|c: PdeCached| #[trigger]
        cache.pdes.contains(c) && c.domain == did ==> pde_may_cache(mem, regs, no_cache(), c)
            || pde_harmless(c)
    &&& forall|e: TranslationCached| #[trigger]
        cache.translations.contains(e) && e.domain == did ==> translation_may_cache(
            mem,
            regs,
            no_cache(),
            e,
        )
}

/// With nothing cached, the caches are fresh.
pub proof fn lemma_no_cache_fresh(mem: PhysMem, regs: AmdViRegs, did: u64)
    ensures
        amdvi_fresh(mem, regs, no_cache(), did),
{
}

/// Evictions only remove entries, so they keep the caches fresh.
pub proof fn lemma_amdvi_eviction_keeps_fresh(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    post: AmdViCache,
    did: u64,
)
    requires
        amdvi_evicts(pre, post),
        amdvi_fresh(mem, regs, pre, did),
    ensures
        amdvi_fresh(mem, regs, post, did),
{
    assert(forall|c: DteCached| #[trigger] post.dtes.contains(c) ==> pre.dtes.contains(c));
    assert(forall|c: PdeCached| #[trigger] post.pdes.contains(c) ==> pre.pdes.contains(c));
    assert(forall|e: TranslationCached| #[trigger]
        post.translations.contains(e) ==> pre.translations.contains(e));
}

/// The INVALIDATE_IOMMU_PAGES that the specification advises for the whole of DomainID `did`: S
/// and PDE set, and address bits 62:12 set (§2.4.3).
pub open spec fn whole_domain(did: u64) -> AmdViInvalidation {
    AmdViInvalidation::Pages { domain: did, addr: 0x7fff_ffff_ffff_f000, s: true, pde: true }
}

/// Once INVALIDATE_IOMMU_ALL, or `whole_domain(did)`, completes, the caches are fresh for `did` if
/// every cached device table entry is the one in memory: no translation or page directory entry
/// is left under `did`.
pub proof fn lemma_amdvi_invalidation_freshens(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    post: AmdViCache,
    inv: AmdViInvalidation,
    did: u64,
)
    requires
        amdvi_invalidate(pre, post, inv),
        inv is All || inv == whole_domain(did),
        forall|c: DteCached| #[trigger] pre.dtes.contains(c) ==> dte_may_cache(mem, regs, c),
    ensures
        amdvi_fresh(mem, regs, post, did),
{
    lemma_lowest_zero_top(12);
    assert(pages_shift(0x7fff_ffff_ffff_f000, true) == Some(64nat));
    assert(forall|c: DteCached| #[trigger] post.dtes.contains(c) ==> pre.dtes.contains(c));
}

/// Once INVALIDATE_DEVTAB_ENTRY for `device_id` completes, nothing is cached for the device, so
/// every cached device table entry is the one in memory if every other device's was (§2.4.2).
pub proof fn lemma_devtab_invalidation_freshens(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    post: AmdViCache,
    device_id: u16,
)
    requires
        amdvi_invalidate(pre, post, AmdViInvalidation::DevTab { device_id }),
        forall|c: DteCached| #[trigger]
            pre.dtes.contains(c) && c.device_id != device_id ==> dte_may_cache(mem, regs, c),
    ensures
        forall|c: DteCached| #[trigger]
            post.dtes.contains(c) ==> c.device_id != device_id && dte_may_cache(mem, regs, c),
{
    assert(forall|c: DteCached| #[trigger] post.dtes.contains(c) ==> pre.dtes.contains(c));
}

/// Once INVALIDATE_IOMMU_ALL, or `whole_domain(did)`, completes, no request under `did` is in
/// flight but pretranslated ones (§2.4.11.2).
pub proof fn lemma_amdvi_drain_leaves_no_pending(
    pre: Set<AmdPendingDma>,
    post: Set<AmdPendingDma>,
    inv: AmdViInvalidation,
    did: u64,
)
    requires
        amdvi_drain(pre, post, inv),
        inv is All || inv == whole_domain(did),
    ensures
        forall|p: AmdPendingDma| #[trigger]
            post.contains(p) ==> p.req.pretranslated || p.domain != did,
{
    lemma_lowest_zero_top(12);
    assert(pages_shift(0x7fff_ffff_ffff_f000, true) == Some(64nat));
}

/// Once INVALIDATE_DEVTAB_ENTRY for `device_id` completes, no request from the device is in flight
/// but pretranslated ones (§2.4.11.2).
pub proof fn lemma_devtab_drain_leaves_no_pending(
    pre: Set<AmdPendingDma>,
    post: Set<AmdPendingDma>,
    device_id: u16,
)
    requires
        amdvi_drain(pre, post, AmdViInvalidation::DevTab { device_id }),
    ensures
        forall|p: AmdPendingDma| #[trigger]
            post.contains(p) ==> p.req.pretranslated || p.req.device_id != device_id,
{
}

/// With every cached device table entry the one in memory and the exclusion range off, a
/// pretranslated request from a device whose entry in memory is valid and sets neither I nor a bit
/// outside the model reaches no memory: the IOMMU blocks it, or, in the interrupt range or the MSI
/// window that it takes as interrupts, takes it as an interrupt. One with a PASID TLP prefix needs
/// guest translation off (GTEn clear) too. I clear alone isn't enough: with the exclusion range
/// on, `outcome_with` leaves the request open.
pub proof fn lemma_pretranslated_blocked(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    req: AmdDmaRequest,
    domain: u64,
    pa: PhysAddr,
)
    requires
        req.pretranslated,
        !req.pasid || !regs.gt_en,
        forall|c: DteCached| #[trigger] cache.dtes.contains(c) ==> dte_may_cache(mem, regs, c),
        dte(mem, regs, req.device_id) is Some,
        ({
            let d = dte(mem, regs, req.device_id)->0;
            dte_v(d) && !dte_unmodeled(d) && !dte_iotlb(d) && !bit(regs.excl_base, 0)
        }),
    ensures
        !dma_may_access(mem, regs, cache, req, domain, pa),
{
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
        if cache.dtes.contains(DteCached { device_id: req.device_id, dte: d }) {
            assert(dte_may_cache(mem, regs, DteCached { device_id: req.device_id, dte: d }));
        }
        assert(dte(mem, regs, req.device_id) == Some(d));
    }
}

/// Whether the walk of `addr` that continues in the table at `table`, at `level` (1 to 5), reads
/// only well-formed entries: each present entry is a directory entry naming the level just below,
/// without reserved bits, or a page entry at level 3 or below, without reserved bits or bits 58:57,
/// aligned to its page. Such a walk skips no level and is never open.
pub open spec fn walk_well_formed(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
) -> bool
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    let size = PageSize::from_level(level);
    &&& 1 <= level <= 5
    &&& bit(entry, 0) ==> {
        ||| next >= 1 && next == level - 1 && entry & mask(60, 52) == 0 && walk_well_formed(
            mem,
            regs,
            addr,
            next,
            entry & mask(51, 12),
        )
        ||| {
            &&& next == 0 && level <= 3 && entry & mask(58, 57) == 0 && entry & mask(56, 52) == 0
            &&& level > 1 ==> entry & mask((size.shift() - 1) as u64, 12) == 0
        }
    }
}

/// Whether the walk of `addr` that continues in the table at `table`, at `level`, reads only
/// entries that aren't present with IR, IW, and Next Level clear, besides the directory entries
/// that it follows and the page entries that it ends at.
pub open spec fn walk_inert(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
) -> bool
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    if !bit(entry, 0) {
        !bit(entry, 61) && !bit(entry, 62) && next == 0
    } else if 1 <= next < level {
        walk_inert(mem, regs, addr, next, entry & mask(51, 12))
    } else {
        true
    }
}

/// Whether entry `d`'s tables are well formed: its Mode is 1 to 5 and within HATS, and every walk
/// from its root reads only well-formed entries (`walk_well_formed`). hv's AMD-Vi driver keeps its
/// tables so.
pub open spec fn tables_well_formed(mem: PhysMem, regs: AmdViRegs, d: Dte) -> bool {
    &&& 1 <= dte_mode(d) <= 5 && dte_mode(d) <= regs.hats_levels
    &&& forall|addr: DmaAddr| #[trigger]
        walk_well_formed(mem, regs, addr, dte_mode(d) as nat, d.lo & mask(51, 12))
}

/// Whether every entry that isn't present, on a walk from entry `d`'s root, has IR, IW, and Next
/// Level clear (`walk_inert`), as hv's AMD-Vi driver keeps them, writing zero.
pub open spec fn nonpresent_inert(mem: PhysMem, regs: AmdViRegs, d: Dte) -> bool {
    forall|addr: DmaAddr| #[trigger]
        walk_inert(mem, regs, addr, dte_mode(d) as nat, d.lo & mask(51, 12))
}

/// Whether every entry at which a walk from entry `d`'s root faults is harmless if the IOMMU
/// caches it (#1638's faulting fills): its Next Level is 0, so a walk resumed below it faults, and
/// the permissions accumulated with it grant neither reads nor writes.
pub open spec fn faults_harmless(mem: PhysMem, regs: AmdViRegs, d: Dte) -> bool {
    forall|addr: DmaAddr, c: PdeCached| #[trigger]
        walk_faults_at(mem, regs, addr, dte_mode(d) as nat, d.lo & mask(51, 12), Perms::all(), c)
            ==> bits(c.entry, 11, 9) == 0 && !c.perms.read && !c.perms.write
}

/// A walk through well-formed, inert entries faults only at an entry that isn't present, which is
/// harmless.
proof fn lemma_walk_faults_harmless(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: PdeCached,
)
    requires
        walk_faults_at(mem, regs, addr, level, table, perms, c),
        walk_well_formed(mem, regs, addr, level, table),
        walk_inert(mem, regs, addr, level, table),
        level as u64 <= regs.hats_levels,
    ensures
        bits(c.entry, 11, 9) == 0 && !c.perms.read && !c.perms.write,
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    if level != c.level {
        lemma_walk_faults_harmless(
            mem,
            regs,
            addr,
            next,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
            c,
        );
    }
}

/// Well-formed tables and inert entries that aren't present make every fault harmless, which
/// lets hv's driver keep the first two as invariants of its tables.
pub proof fn lemma_well_formed_faults_harmless(mem: PhysMem, regs: AmdViRegs, d: Dte)
    requires
        tables_well_formed(mem, regs, d),
        nonpresent_inert(mem, regs, d),
    ensures
        faults_harmless(mem, regs, d),
{
    assert forall|addr: DmaAddr, c: PdeCached| #[trigger]
        walk_faults_at(
            mem,
            regs,
            addr,
            dte_mode(d) as nat,
            d.lo & mask(51, 12),
            Perms::all(),
            c,
        ) implies bits(c.entry, 11, 9) == 0 && !c.perms.read && !c.perms.write by {
        assert(walk_well_formed(mem, regs, addr, dte_mode(d) as nat, d.lo & mask(51, 12)));
        assert(walk_inert(mem, regs, addr, dte_mode(d) as nat, d.lo & mask(51, 12)));
        lemma_walk_faults_harmless(
            mem,
            regs,
            addr,
            dte_mode(d) as nat,
            d.lo & mask(51, 12),
            Perms::all(),
            c,
        );
    }
}

/// A walk through well-formed entries is never open.
pub proof fn lemma_well_formed_not_open(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
)
    requires
        walk_well_formed(mem, regs, addr, level, table),
        level as u64 <= regs.hats_levels,
    ensures
        !(io_walk_from(mem, regs, addr, level, table, perms) is Open),
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    if bit(entry, 0) && next != 0 {
        lemma_well_formed_not_open(
            mem,
            regs,
            addr,
            next,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
        );
    }
}

/// Walk result `w` with `q` ANDed into a translation's permissions.
pub open spec fn and_walk(w: IoWalk, q: Perms) -> IoWalk {
    match w {
        IoWalk::Translated(t) => with_perms(t, q),
        _ => w,
    }
}

/// A walk that starts with permissions `p` and `q` ANDed gives what the walk that starts with `p`
/// gives, with `q` ANDed into a translation's permissions.
pub proof fn lemma_walk_perms(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    p: Perms,
    q: Perms,
)
    ensures
        io_walk_from(mem, regs, addr, level, table, p.and(q)) == and_walk(
            io_walk_from(mem, regs, addr, level, table, p),
            q,
        ),
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    let e = io_entry_perms(entry);
    assert(p.and(q).and(e) == p.and(e).and(q));
    if level != 0 && level <= 5 && bit(entry, 0) && next != 7 && next != 0 && next < level {
        lemma_walk_perms(mem, regs, addr, next, entry & mask(51, 12), p.and(e), q);
    }
}

/// A walk resumed below page directory entry `c`, which the walk of `addr` from the table at
/// `table`, at `level`, with permissions `perms`, reaches, with permissions `q`, gives what that
/// walk gives when it starts with `perms` and `q` ANDed.
pub proof fn lemma_resume_with_perms(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: PdeCached,
    q: Perms,
)
    requires
        walk_reaches(mem, regs, addr, level, table, perms, c),
    ensures
        io_walk_from(mem, regs, addr, level, table, perms.and(q)) == pde_resume(
            mem,
            regs,
            addr,
            c,
            q,
        ),
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    let e = io_entry_perms(entry);
    assert(perms.and(q).and(e) == perms.and(e).and(q));
    if level != c.level {
        lemma_resume_with_perms(mem, regs, addr, next, entry & mask(51, 12), perms.and(e), c, q);
    }
}

/// A walk that reaches page directory entry `c` starts at or above `c`'s level, and `c` covers
/// the address that it walks.
pub proof fn lemma_reaches_level(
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
        1 <= c.level <= level <= 5,
        c.prefix == addr >> level_shift(c.level),
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    if level != c.level {
        lemma_reaches_level(
            mem,
            regs,
            addr,
            bits(entry, 11, 9) as nat,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
            c,
        );
    }
}

/// A walk that reaches `c` for address `seen` reaches it for every other address that `c`
/// covers, if the address bits of the levels that `c` itself skips are zero for it: the entries
/// that the walk reads, and the address bits of the levels that it skips above `c`, lie above
/// `c`'s level.
pub proof fn lemma_reaches_other(
    mem: PhysMem,
    regs: AmdViRegs,
    seen: DmaAddr,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: PdeCached,
)
    requires
        walk_reaches(mem, regs, seen, level, table, perms, c),
        c.prefix == addr >> level_shift(c.level),
        skipped_zero(addr, (bits(c.entry, 11, 9) + 1) as nat, (c.level - 1) as nat),
    ensures
        walk_reaches(mem, regs, addr, level, table, perms, c),
    decreases level,
{
    lemma_reaches_level(mem, regs, seen, level, table, perms, c);
    lemma_prefix_above(seen, addr, c.level, level);
    assert(entry_addr(table, addr, level) == entry_addr(table, seen, level));
    let entry = mem(entry_addr(table, seen, level));
    let next = bits(entry, 11, 9) as nat;
    if level != c.level {
        let below = perms.and(io_entry_perms(entry));
        lemma_reaches_level(mem, regs, seen, next, entry & mask(51, 12), below, c);
        lemma_prefix_above(seen, addr, c.level, next + 1);
        lemma_reaches_other(mem, regs, seen, addr, next, entry & mask(51, 12), below, c);
    }
}

/// A walk from `level` that gives a translation ends at a page entry at or below `level`, whose
/// page size is that level's.
pub proof fn lemma_walk_size(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
)
    requires
        io_walk_from(mem, regs, addr, level, table, perms) is Translated,
    ensures
        ({
            let size = io_walk_from(mem, regs, addr, level, table, perms)->Translated_0.size;
            ||| size == PageSize::Size4K && 1 <= level <= 5
            ||| size == PageSize::Size2M && 2 <= level <= 5
            ||| size == PageSize::Size1G && 3 <= level <= 5
        }),
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    if 1 <= level <= 5 && bit(entry, 0) && next != 7 && next != 0 && next < level {
        lemma_walk_size(
            mem,
            regs,
            addr,
            next,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
        );
    }
}

/// The walk of `addr` through well-formed entries gives the translation that the walk of `seen`
/// gives, if the two addresses agree in the bits above that translation's page offset: the two
/// walks read the same entries.
pub proof fn lemma_walk_same_leaf(
    mem: PhysMem,
    regs: AmdViRegs,
    seen: DmaAddr,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
)
    requires
        io_walk_from(mem, regs, seen, level, table, perms) is Translated,
        walk_well_formed(mem, regs, seen, level, table),
        seen >> io_walk_from(mem, regs, seen, level, table, perms)->Translated_0.size.shift()
            == addr >> io_walk_from(
            mem,
            regs,
            seen,
            level,
            table,
            perms,
        )->Translated_0.size.shift(),
    ensures
        io_walk_from(mem, regs, addr, level, table, perms) == io_walk_from(
            mem,
            regs,
            seen,
            level,
            table,
            perms,
        ),
    decreases level,
{
    let t = io_walk_from(mem, regs, seen, level, table, perms)->Translated_0;
    lemma_walk_size(mem, regs, seen, level, table, perms);
    let lo: nat = if t.size == PageSize::Size4K {
        1
    } else if t.size == PageSize::Size2M {
        2
    } else {
        3
    };
    assert(t.size.shift() == level_shift(lo));
    lemma_prefix_above(seen, addr, lo, level);
    assert(entry_addr(table, addr, level) == entry_addr(table, seen, level));
    let entry = mem(entry_addr(table, seen, level));
    let next = bits(entry, 11, 9) as nat;
    if next != 0 && next != 7 && next < level {
        lemma_walk_same_leaf(
            mem,
            regs,
            seen,
            addr,
            next,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
        );
    }
}

/// A walk through well-formed entries reaches only page directory entries that name the level
/// just below their own, so that a walk resumed below one skips no level.
pub proof fn lemma_reaches_well_formed(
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
        walk_well_formed(mem, regs, addr, level, table),
    ensures
        bits(c.entry, 11, 9) == c.level - 1,
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    if level != c.level {
        lemma_reaches_well_formed(
            mem,
            regs,
            addr,
            bits(entry, 11, 9) as nat,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
            c,
        );
    }
}

/// A part of translation `t` that stands for it at `seen` stands for it at every address that
/// agrees with `seen` in the bits above the part's page offset.
pub proof fn lemma_fractures_other(
    t: IoTranslation,
    seen: DmaAddr,
    addr: DmaAddr,
    small: IoTranslation,
)
    requires
        fractures(t, seen, small),
        seen >> small.size.shift() == addr >> small.size.shift(),
    ensures
        fractures(t, addr, small),
{
    let (p, s) = (t.page, small.size.shift());
    let m = mask((t.size.shift() - 1) as u64, 0);
    assert((u64::MAX >> 0u64) & (u64::MAX << s) == u64::MAX << s) by (bit_vector);
    assert((p | (seen & m)) & (u64::MAX << s) == (p | (addr & m)) & (u64::MAX << s)) by (bit_vector)
        requires
            seen >> s == addr >> s,
    ;
}

/// Whether the valid device table entries in memory with DomainID `did` set no bit outside the
/// model, as hv's AMD-Vi driver keeps them.
pub open spec fn domain_modeled(mem: PhysMem, regs: AmdViRegs, did: u64) -> bool {
    forall|i: u16|
        #![trigger dte(mem, regs, i)]
        dte(mem, regs, i) is Some && dte_v(dte(mem, regs, i)->0) && dte_domain(dte(mem, regs, i)->0)
            == did ==> !dte_unmodeled(dte(mem, regs, i)->0)
}

/// Whether walk result `w`, which the IOMMU may find for `addr` through entry `d`, agrees with the
/// walk of the tables in memory: it's what that walk gives; a fault; a translation that grants
/// neither reads nor writes; or a part of the memory walk's translation that maps `addr` alike
/// (`fractures`).
pub open spec fn walk_agrees(
    mem: PhysMem,
    regs: AmdViRegs,
    d: Dte,
    addr: DmaAddr,
    w: IoWalk,
) -> bool {
    let m = io_walk(mem, regs, d, addr);
    ||| w == m
    ||| w is Fault
    ||| w is Translated && !w->Translated_0.perms.read && !w->Translated_0.perms.write
    ||| m is Translated && w is Translated && fractures(m->Translated_0, addr, w->Translated_0)
}

/// A valid entry in memory that shares valid entry `d`'s DomainID translates as `d` does.
proof fn lemma_consistent_entry(mem: PhysMem, regs: AmdViRegs, device_id: u16, d: Dte, i: u16)
    requires
        amdvi_domains_consistent(mem, regs),
        dte(mem, regs, device_id) == Some(d),
        dte_v(d),
        dte(mem, regs, i) is Some,
        dte_v(dte(mem, regs, i)->0),
        dte_domain(dte(mem, regs, i)->0) == dte_domain(d),
    ensures
        same_translation(d, dte(mem, regs, i)->0),
{
    assert(dte(mem, regs, device_id) is Some && dte(mem, regs, i) is Some);
}

/// With nothing cached, the IOMMU uses a device's entry in memory.
proof fn lemma_no_cache_dte(mem: PhysMem, regs: AmdViRegs, i: u16, d2: Dte)
    requires
        dte_may_use(mem, regs, no_cache(), i, d2),
    ensures
        dte(mem, regs, i) == Some(d2),
{
    assert(!no_cache().dtes.contains(DteCached { device_id: i, dte: d2 }));
}

/// Under the premises of `lemma_amdvi_fresh_translation`, no walk through an entry in memory with
/// `d`'s DomainID is one that the model leaves open, with nothing cached.
proof fn lemma_domain_not_open(
    mem: PhysMem,
    regs: AmdViRegs,
    device_id: u16,
    d: Dte,
    i: u16,
    d2: Dte,
    seen: DmaAddr,
)
    requires
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, dte_domain(d)),
        dte(mem, regs, device_id) == Some(d),
        walks(regs, d),
        tables_well_formed(mem, regs, d),
        dte(mem, regs, i) == Some(d2),
        dte_domain(d2) == dte_domain(d),
    ensures
        !may_walk_open(mem, regs, no_cache(), d2, seen),
{
    if dte_v(d2) {
        lemma_consistent_entry(mem, regs, device_id, d, i);
        let (mode, root) = (dte_mode(d) as nat, d.lo & mask(51, 12));
        assert(walk_well_formed(mem, regs, seen, mode, root));
        lemma_well_formed_not_open(mem, regs, seen, mode, root, dte_perms(d2));
        lemma_well_formed_not_open(mem, regs, seen, mode, root, Perms::all());
        assert forall|p: Perms|
            !#[trigger] may_walk_tables(mem, regs, no_cache(), d2, seen, IoWalk::Open, p) by {
            assert(forall|c: PdeCached| !#[trigger] no_cache().pdes.contains(c));
            assert(forall|e: TranslationCached| !#[trigger] no_cache().translations.contains(e));
        }
    }
}

/// The case of `lemma_amdvi_fresh_translation` in which the IOMMU resumes the walk below cached
/// page directory entry `c`.
proof fn lemma_fresh_pde(
    mem: PhysMem,
    regs: AmdViRegs,
    device_id: u16,
    d: Dte,
    addr: DmaAddr,
    c: PdeCached,
    w: IoWalk,
)
    requires
        pde_may_cache(mem, regs, no_cache(), c),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, dte_domain(d)),
        dte(mem, regs, device_id) == Some(d),
        walks(regs, d),
        tables_well_formed(mem, regs, d),
        nonpresent_inert(mem, regs, d),
        pde_usable_for(c, dte_domain(d), addr),
        w == pde_resume(mem, regs, addr, c, c.entry_perms) || w == pde_resume(
            mem,
            regs,
            addr,
            c,
            dte_perms(d),
        ),
    ensures
        walk_agrees(mem, regs, d, addr, w),
{
    let (mode, root, q) = (dte_mode(d) as nat, d.lo & mask(51, 12), dte_perms(d));
    assert(forall|p: PdeCached| !#[trigger] no_cache().pdes.contains(p));
    if exists|i: u16, d2: Dte, seen: DmaAddr| #[trigger]
        dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_reaches(
            mem,
            regs,
            no_cache(),
            d2,
            seen,
            c,
        ) {
        let (i, d2, seen) = choose|i: u16, d2: Dte, seen: DmaAddr| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_reaches(
                mem,
                regs,
                no_cache(),
                d2,
                seen,
                c,
            );
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_consistent_entry(mem, regs, device_id, d, i);
        assert(walk_reaches(mem, regs, seen, mode, root, Perms::all(), c));
        assert(walk_well_formed(mem, regs, seen, mode, root));
        lemma_reaches_well_formed(mem, regs, seen, mode, root, Perms::all(), c);
        lemma_reaches_level(mem, regs, seen, mode, root, Perms::all(), c);
        lemma_reaches_other(mem, regs, seen, addr, mode, root, Perms::all(), c);
        lemma_prefix_above(seen, addr, c.level, mode);
        lemma_shift_more(seen, addr, level_shift(mode), (12 + 9 * mode) as u64);
        lemma_resume_with_perms(mem, regs, addr, mode, root, Perms::all(), c, q);
        assert(Perms::all().and(q) == q);
    } else if exists|i: u16, d2: Dte, seen: DmaAddr| #[trigger]
        dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_faults(
            mem,
            regs,
            no_cache(),
            d2,
            seen,
            c,
        ) {
        let (i, d2, seen) = choose|i: u16, d2: Dte, seen: DmaAddr| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_faults(
                mem,
                regs,
                no_cache(),
                d2,
                seen,
                c,
            );
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_consistent_entry(mem, regs, device_id, d, i);
        assert(walk_faults_at(mem, regs, seen, mode, root, Perms::all(), c));
        lemma_well_formed_faults_harmless(mem, regs, d);
        assert(bits(c.entry, 11, 9) == 0);
    } else {
        let (i, d2, seen) = choose|i: u16, d2: Dte, seen: DmaAddr| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] may_walk_open(
                mem,
                regs,
                no_cache(),
                d2,
                seen,
            ) && pde_usable_for(c, dte_domain(d2), seen);
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_domain_not_open(mem, regs, device_id, d, i, d2, seen);
    }
}

/// The case of `lemma_amdvi_fresh_translation` in which the IOMMU uses cached translation `e`.
proof fn lemma_fresh_cached_translation(
    mem: PhysMem,
    regs: AmdViRegs,
    device_id: u16,
    d: Dte,
    addr: DmaAddr,
    e: TranslationCached,
    w: IoWalk,
)
    requires
        translation_may_cache(mem, regs, no_cache(), e),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, dte_domain(d)),
        dte(mem, regs, device_id) == Some(d),
        walks(regs, d),
        tables_well_formed(mem, regs, d),
        nonpresent_inert(mem, regs, d),
        translation_usable_for(e, dte_domain(d), addr),
        w == with_perms(e.t, e.entry_perms) || w == with_perms(e.t, dte_perms(d)),
    ensures
        walk_agrees(mem, regs, d, addr, w),
{
    let (mode, root, q) = (dte_mode(d) as nat, d.lo & mask(51, 12), dte_perms(d));
    assert(forall|p: PdeCached| !#[trigger] no_cache().pdes.contains(p));
    assert(forall|x: TranslationCached| !#[trigger] no_cache().translations.contains(x));
    if exists|i: u16, d2: Dte, seen: DmaAddr, t: IoTranslation| #[trigger]
        dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] may_walk_tables(
            mem,
            regs,
            no_cache(),
            d2,
            seen,
            IoWalk::Translated(t),
            e.entry_perms,
        ) && {
            &&& e.domain == dte_domain(d2) && e.prefix == seen >> e.t.size.shift()
            &&& fractures(t, seen, e.t)
        } {
        let (i, d2, seen, t) = choose|i: u16, d2: Dte, seen: DmaAddr, t: IoTranslation| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] may_walk_tables(
                mem,
                regs,
                no_cache(),
                d2,
                seen,
                IoWalk::Translated(t),
                e.entry_perms,
            ) && {
                &&& e.domain == dte_domain(d2) && e.prefix == seen >> e.t.size.shift()
                &&& fractures(t, seen, e.t)
            };
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_consistent_entry(mem, regs, device_id, d, i);
        assert(io_walk_from(mem, regs, seen, mode, root, Perms::all()) == IoWalk::Translated(t));
        lemma_walk_size(mem, regs, seen, mode, root, Perms::all());
        lemma_shift_more(seen, addr, e.t.size.shift(), t.size.shift());
        assert(walk_well_formed(mem, regs, seen, mode, root));
        lemma_walk_same_leaf(mem, regs, seen, addr, mode, root, Perms::all());
        lemma_walk_perms(mem, regs, addr, mode, root, Perms::all(), q);
        assert(Perms::all().and(q) == q);
        let lo: nat = if t.size == PageSize::Size4K {
            1
        } else if t.size == PageSize::Size2M {
            2
        } else {
            3
        };
        lemma_prefix_above(seen, addr, lo, mode);
        lemma_shift_more(seen, addr, level_shift(mode), (12 + 9 * mode) as u64);
        lemma_fractures_other(t, seen, addr, e.t);
        assert(e.entry_perms == q);
    } else if exists|i: u16, d2: Dte, seen: DmaAddr, c: PdeCached| #[trigger]
        dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_faults(
            mem,
            regs,
            no_cache(),
            d2,
            seen,
            c,
        ) && {
            &&& e.domain == dte_domain(d2) && e.entry_perms == c.entry_perms
            &&& e.prefix == seen >> e.t.size.shift() && e.t.perms == c.perms
            &&& c.level <= 3 ==> fractures(faulting_translation(c), seen, e.t)
        } {
        let (i, d2, seen, c) = choose|i: u16, d2: Dte, seen: DmaAddr, c: PdeCached| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_faults(
                mem,
                regs,
                no_cache(),
                d2,
                seen,
                c,
            ) && {
                &&& e.domain == dte_domain(d2) && e.entry_perms == c.entry_perms
                &&& e.prefix == seen >> e.t.size.shift() && e.t.perms == c.perms
                &&& c.level <= 3 ==> fractures(faulting_translation(c), seen, e.t)
            };
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_consistent_entry(mem, regs, device_id, d, i);
        assert(walk_faults_at(mem, regs, seen, mode, root, Perms::all(), c));
        lemma_well_formed_faults_harmless(mem, regs, d);
    } else {
        let (i, d2, seen) = choose|i: u16, d2: Dte, seen: DmaAddr| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] may_walk_open(
                mem,
                regs,
                no_cache(),
                d2,
                seen,
            ) && e.domain == dte_domain(d2) && e.prefix == seen >> e.t.size.shift();
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_domain_not_open(mem, regs, device_id, d, i, d2, seen);
    }
}

/// With the caches fresh for valid entry `d`'s DomainID, the entries in memory with that DomainID
/// agreeing and within the model, and `d`'s tables well formed with inert entries that aren't
/// present, whatever the IOMMU may find for an address through `d`, `d` being the entry in memory
/// for a device, agrees with the walk of the tables in memory (`walk_agrees`).
pub proof fn lemma_amdvi_fresh_translation(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    device_id: u16,
    d: Dte,
    addr: DmaAddr,
    w: IoWalk,
)
    requires
        amdvi_fresh(mem, regs, cache, dte_domain(d)),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, dte_domain(d)),
        dte(mem, regs, device_id) == Some(d),
        walks(regs, d),
        tables_well_formed(mem, regs, d),
        nonpresent_inert(mem, regs, d),
        may_walk(mem, regs, cache, d, addr, w),
    ensures
        walk_agrees(mem, regs, d, addr, w),
{
    let did = dte_domain(d);
    if w == io_walk(mem, regs, d, addr) {
    } else if exists|c: PdeCached| #[trigger]
        cache.pdes.contains(c) && pde_usable_for(c, did, addr) && (w == pde_resume(
            mem,
            regs,
            addr,
            c,
            c.entry_perms,
        ) || w == pde_resume(mem, regs, addr, c, dte_perms(d))) {
        let c = choose|c: PdeCached| #[trigger]
            cache.pdes.contains(c) && pde_usable_for(c, did, addr) && (w == pde_resume(
                mem,
                regs,
                addr,
                c,
                c.entry_perms,
            ) || w == pde_resume(mem, regs, addr, c, dte_perms(d)));
        if !pde_harmless(c) {
            lemma_fresh_pde(mem, regs, device_id, d, addr, c, w);
        }
    } else {
        let e = choose|e: TranslationCached| #[trigger]
            cache.translations.contains(e) && translation_usable_for(e, did, addr) && (w
                == with_perms(e.t, e.entry_perms) || w == with_perms(e.t, dte_perms(d)));
        lemma_fresh_cached_translation(mem, regs, device_id, d, addr, e, w);
    }
}

/// A walk from `level` that gives a translation gives a page aligned to its size: a page entry's
/// address bits below the page size are cleared or must be zero.
pub proof fn lemma_walk_aligned(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
)
    requires
        io_walk_from(mem, regs, addr, level, table, perms) is Translated,
    ensures
        ({
            let t = io_walk_from(mem, regs, addr, level, table, perms)->Translated_0;
            t.page & mask((t.size.shift() - 1) as u64, 0) == 0
        }),
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    if 1 <= level <= 5 && bit(entry, 0) && next != 7 && next != 0 && next < level {
        lemma_walk_aligned(
            mem,
            regs,
            addr,
            next,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
        );
    } else if level == 1 {
        assert(mask(51, 12) == (u64::MAX >> 12u64) & (u64::MAX << 12u64));
        assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
        assert((entry & ((u64::MAX >> 12u64) & (u64::MAX << 12u64))) & ((u64::MAX >> 52u64) & (
        u64::MAX << 0u64)) == 0) by (bit_vector);
    } else if level == 2 {
        assert(mask(51, 21) == (u64::MAX >> 12u64) & (u64::MAX << 21u64));
        assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
        assert((entry & ((u64::MAX >> 12u64) & (u64::MAX << 21u64))) & ((u64::MAX >> 43u64) & (
        u64::MAX << 0u64)) == 0) by (bit_vector);
    } else {
        assert(mask(51, 30) == (u64::MAX >> 12u64) & (u64::MAX << 30u64));
        assert(mask(29, 0) == (u64::MAX >> 34u64) & (u64::MAX << 0u64));
        assert((entry & ((u64::MAX >> 12u64) & (u64::MAX << 30u64))) & ((u64::MAX >> 34u64) & (
        u64::MAX << 0u64)) == 0) by (bit_vector);
    }
}

/// A part `small` of translation `t`, which stands for it at `addr`, gives `addr` the address
/// that `t` gives, `t`'s page being aligned to its size.
pub proof fn lemma_fracture_addr(t: IoTranslation, addr: DmaAddr, small: IoTranslation)
    requires
        fractures(t, addr, small),
        t.page & mask((t.size.shift() - 1) as u64, 0) == 0,
    ensures
        small.page | small.size.offset(addr) == t.page | t.size.offset(addr),
{
    let (s, k, page) = (small.size.shift(), t.size.shift(), t.page);
    let (rs, rk) = ((64 - s) as u64, (64 - k) as u64);
    assert(12 <= s <= k <= 30);
    assert(mask(63, s) == (u64::MAX >> 0u64) & (u64::MAX << s));
    assert(mask((s - 1) as u64, 0) == (u64::MAX >> rs) & (u64::MAX << 0u64));
    assert(mask((k - 1) as u64, 0) == (u64::MAX >> rk) & (u64::MAX << 0u64));
    assert(((page | (addr & ((u64::MAX >> rk) & (u64::MAX << 0u64)))) & ((u64::MAX >> 0u64) & (
    u64::MAX << s))) | (addr & ((u64::MAX >> rs) & (u64::MAX << 0u64))) == page | (addr & ((u64::MAX
        >> rk) & (u64::MAX << 0u64)))) by (bit_vector)
        requires
            12 <= s <= k <= 30,
            rs == 64 - s,
            rk == 64 - k,
            page & ((u64::MAX >> rk) & (u64::MAX << 0u64)) == 0,
    ;
}

/// A request may access, through walk result `w` that agrees with the walk in memory
/// (`walk_agrees`), only what it may access through that walk: a fault, or a translation that
/// grants neither reads nor writes, blocks it, and a part of the memory walk's translation gives
/// the request's address what the whole does.
proof fn lemma_agrees_access(
    mem: PhysMem,
    regs: AmdViRegs,
    d: Dte,
    req: AmdDmaRequest,
    w: IoWalk,
    pa: PhysAddr,
)
    requires
        walks(regs, d),
        walk_agrees(mem, regs, d, req.addr, w),
        may_access_frame(outcome_with(regs, d, req, w), pa),
    ensures
        may_access_frame(outcome_with(regs, d, req, io_walk(mem, regs, d, req.addr)), pa),
{
    let m = io_walk(mem, regs, d, req.addr);
    if w != m && m is Translated && w is Translated && fractures(
        m->Translated_0,
        req.addr,
        w->Translated_0,
    ) {
        lemma_walk_aligned(
            mem,
            regs,
            req.addr,
            dte_mode(d) as nat,
            d.lo & mask(51, 12),
            dte_perms(d),
        );
        lemma_fracture_addr(m->Translated_0, req.addr, w->Translated_0);
    }
}

/// With the caches fresh for DomainID `did`, the valid entries in memory with that DomainID
/// agreeing and within the model, and the tables of the device's entry in memory, where it walks,
/// well formed with inert entries that aren't present, a request may access under `did` only the
/// frames that it may access with nothing cached, which `lemma_no_cache_access` names: no stale
/// entry that the caches may still hold for another DomainID is usable. It's the counterpart of
/// `iotlb::proofs::lemma_vtd_fresh_access`.
pub proof fn lemma_amdvi_fresh_access(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    req: AmdDmaRequest,
    did: u64,
    pa: PhysAddr,
)
    requires
        amdvi_fresh(mem, regs, cache, did),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, did),
        dte(mem, regs, req.device_id) matches Some(d) ==> {
            walks(regs, d) ==> tables_well_formed(mem, regs, d) && nonpresent_inert(mem, regs, d)
        },
        dma_may_access(mem, regs, cache, req, did, pa),
    ensures
        dma_may_access(mem, regs, no_cache(), req, did, pa),
{
    let (d, w) = choose|d: Dte, w: IoWalk| #[trigger]
        dte_may_use(mem, regs, cache, req.device_id, d) && #[trigger] may_walk(
            mem,
            regs,
            cache,
            d,
            req.addr,
            w,
        ) && did == dte_domain(d) && may_access_frame(outcome_with(regs, d, req, w), pa);
    let c = DteCached { device_id: req.device_id, dte: d };
    if cache.dtes.contains(c) {
        assert(dte_may_cache(mem, regs, c));
    }
    let m = io_walk(mem, regs, d, req.addr);
    if w != m {
        lemma_amdvi_fresh_translation(mem, regs, cache, req.device_id, d, req.addr, w);
        lemma_agrees_access(mem, regs, d, req, w, pa);
    }
    assert(dte_may_use(mem, regs, no_cache(), req.device_id, d));
    assert(may_walk(mem, regs, no_cache(), d, req.addr, m));
}

/// A walk that faults at page directory entry `c` starts at or above `c`'s level, which is 1 to
/// 5, and `c` covers the address that it walks.
pub proof fn lemma_faults_level(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: PdeCached,
)
    requires
        walk_faults_at(mem, regs, addr, level, table, perms, c),
    ensures
        1 <= c.level <= level <= 5,
        c.prefix == addr >> level_shift(c.level),
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    if level != c.level {
        lemma_faults_level(
            mem,
            regs,
            addr,
            bits(entry, 11, 9) as nat,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
            c,
        );
    }
}

/// A walk that reaches page directory entry `p`, and goes on below it to reach `c`, reaches `c`.
pub proof fn lemma_reaches_through(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    p: PdeCached,
    c: PdeCached,
)
    requires
        walk_reaches(mem, regs, addr, level, table, perms, p),
        walk_reaches(
            mem,
            regs,
            addr,
            bits(p.entry, 11, 9) as nat,
            p.entry & mask(51, 12),
            p.perms,
            c,
        ),
    ensures
        walk_reaches(mem, regs, addr, level, table, perms, c),
    decreases level,
{
    lemma_reaches_level(mem, regs, addr, level, table, perms, p);
    lemma_reaches_level(
        mem,
        regs,
        addr,
        bits(p.entry, 11, 9) as nat,
        p.entry & mask(51, 12),
        p.perms,
        c,
    );
    let entry = mem(entry_addr(table, addr, level));
    if level != p.level {
        lemma_reaches_through(
            mem,
            regs,
            addr,
            bits(entry, 11, 9) as nat,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
            p,
            c,
        );
    }
}

/// A walk that reaches page directory entry `p`, and goes on below it to fault at `c`, faults at
/// `c`.
pub proof fn lemma_faults_through(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    p: PdeCached,
    c: PdeCached,
)
    requires
        walk_reaches(mem, regs, addr, level, table, perms, p),
        walk_faults_at(
            mem,
            regs,
            addr,
            bits(p.entry, 11, 9) as nat,
            p.entry & mask(51, 12),
            p.perms,
            c,
        ),
    ensures
        walk_faults_at(mem, regs, addr, level, table, perms, c),
    decreases level,
{
    lemma_reaches_level(mem, regs, addr, level, table, perms, p);
    lemma_faults_level(
        mem,
        regs,
        addr,
        bits(p.entry, 11, 9) as nat,
        p.entry & mask(51, 12),
        p.perms,
        c,
    );
    let entry = mem(entry_addr(table, addr, level));
    if level != p.level {
        lemma_faults_through(
            mem,
            regs,
            addr,
            bits(entry, 11, 9) as nat,
            entry & mask(51, 12),
            perms.and(io_entry_perms(entry)),
            p,
            c,
        );
    }
}

/// A walk that faults at page directory entry `c` for address `seen` faults at it for every
/// other address that `c` covers, if `c`'s Next Level is 0: the entries that the walk reads above
/// `c`, and the levels that it skips, lie above `c`'s level, and whether `c` itself faults then
/// doesn't depend on the address.
pub proof fn lemma_faults_other(
    mem: PhysMem,
    regs: AmdViRegs,
    seen: DmaAddr,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: PdeCached,
)
    requires
        walk_faults_at(mem, regs, seen, level, table, perms, c),
        c.prefix == addr >> level_shift(c.level),
        bits(c.entry, 11, 9) == 0,
    ensures
        walk_faults_at(mem, regs, addr, level, table, perms, c),
    decreases level,
{
    lemma_faults_level(mem, regs, seen, level, table, perms, c);
    lemma_prefix_above(seen, addr, c.level, level);
    assert(entry_addr(table, addr, level) == entry_addr(table, seen, level));
    let entry = mem(entry_addr(table, seen, level));
    let next = bits(entry, 11, 9) as nat;
    if level != c.level {
        let below = perms.and(io_entry_perms(entry));
        lemma_faults_level(mem, regs, seen, next, entry & mask(51, 12), below, c);
        lemma_prefix_above(seen, addr, c.level, next + 1);
        lemma_faults_other(mem, regs, seen, addr, next, entry & mask(51, 12), below, c);
    }
}

/// A part of a part of translation `t`, all standing for it at `addr`, is a part of `t`, `t`'s
/// page being aligned to its size.
pub proof fn lemma_fractures_trans(
    t: IoTranslation,
    addr: DmaAddr,
    m: IoTranslation,
    s: IoTranslation,
)
    requires
        fractures(t, addr, m),
        fractures(m, addr, s),
        t.page & mask((t.size.shift() - 1) as u64, 0) == 0,
    ensures
        fractures(t, addr, s),
{
    lemma_fracture_addr(t, addr, m);
}

/// The translation that a faulting entry at a level of 1 to 3 gives (`faulting_translation`) has
/// a page aligned to its size.
pub proof fn lemma_faulting_aligned(c: PdeCached)
    requires
        1 <= c.level <= 3,
    ensures
        ({
            let t = faulting_translation(c);
            t.page & mask((t.size.shift() - 1) as u64, 0) == 0
        }),
{
    let entry = c.entry;
    if c.level == 1 {
        assert(mask(51, 12) == (u64::MAX >> 12u64) & (u64::MAX << 12u64));
        assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
        assert((entry & ((u64::MAX >> 12u64) & (u64::MAX << 12u64))) & ((u64::MAX >> 52u64) & (
        u64::MAX << 0u64)) == 0) by (bit_vector);
    } else if c.level == 2 {
        assert(mask(51, 21) == (u64::MAX >> 12u64) & (u64::MAX << 21u64));
        assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
        assert((entry & ((u64::MAX >> 12u64) & (u64::MAX << 21u64))) & ((u64::MAX >> 43u64) & (
        u64::MAX << 0u64)) == 0) by (bit_vector);
    } else {
        assert(mask(51, 30) == (u64::MAX >> 12u64) & (u64::MAX << 30u64));
        assert(mask(29, 0) == (u64::MAX >> 34u64) & (u64::MAX << 0u64));
        assert((entry & ((u64::MAX >> 12u64) & (u64::MAX << 30u64))) & ((u64::MAX >> 34u64) & (
        u64::MAX << 0u64)) == 0) by (bit_vector);
    }
}

/// Whether every valid entry in memory with DomainID `did` that translates through page tables
/// walks well-formed tables whose entries that aren't present are inert, as hv's AMD-Vi driver
/// keeps them.
pub open spec fn domain_tables_ok(mem: PhysMem, regs: AmdViRegs, did: u64) -> bool {
    forall|i: u16|
        #![trigger dte(mem, regs, i)]
        dte(mem, regs, i) is Some && dte_v(dte(mem, regs, i)->0) && dte_domain(dte(mem, regs, i)->0)
            == did && dte_tv(dte(mem, regs, i)->0) && dte_mode(dte(mem, regs, i)->0) != 0 ==> {
            &&& walks(regs, dte(mem, regs, i)->0)
            &&& tables_well_formed(mem, regs, dte(mem, regs, i)->0)
            &&& nonpresent_inert(mem, regs, dte(mem, regs, i)->0)
        }
}

/// A page directory entry that fresh caches may hold under the DomainID of valid entry `d` in
/// memory, one that may be cached with nothing else cached or a harmless one, is either harmless
/// (`pde_harmless`) or one that the walk of some address `seen` from `d`'s root reaches, with
/// `d`'s permissions as its device table entry permissions. An entry at which such a walk faults
/// is harmless, `d`'s tables being well formed and inert.
proof fn lemma_fresh_pde_source(
    mem: PhysMem,
    regs: AmdViRegs,
    device_id: u16,
    d: Dte,
    p: PdeCached,
) -> (seen: DmaAddr)
    requires
        pde_may_cache(mem, regs, no_cache(), p) || pde_harmless(p),
        p.domain == dte_domain(d),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, dte_domain(d)),
        dte(mem, regs, device_id) == Some(d),
        walks(regs, d),
        tables_well_formed(mem, regs, d),
        nonpresent_inert(mem, regs, d),
    ensures
        pde_harmless(p) || {
            &&& p.entry_perms == dte_perms(d)
            &&& seen >> (12 + 9 * dte_mode(d)) as u64 == 0
            &&& p.prefix == seen >> level_shift(p.level)
            &&& walk_reaches(
                mem,
                regs,
                seen,
                dte_mode(d) as nat,
                d.lo & mask(51, 12),
                Perms::all(),
                p,
            )
        },
{
    let (mode, root) = (dte_mode(d) as nat, d.lo & mask(51, 12));
    assert(forall|q: PdeCached| !#[trigger] no_cache().pdes.contains(q));
    if pde_harmless(p) {
        0
    } else if exists|i: u16, d2: Dte, a: DmaAddr| #[trigger]
        dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_reaches(
            mem,
            regs,
            no_cache(),
            d2,
            a,
            p,
        ) {
        let (i, d2, a) = choose|i: u16, d2: Dte, a: DmaAddr| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_reaches(
                mem,
                regs,
                no_cache(),
                d2,
                a,
                p,
            );
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_consistent_entry(mem, regs, device_id, d, i);
        lemma_reaches_level(mem, regs, a, mode, root, Perms::all(), p);
        a
    } else if exists|i: u16, d2: Dte, a: DmaAddr| #[trigger]
        dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_faults(
            mem,
            regs,
            no_cache(),
            d2,
            a,
            p,
        ) {
        let (i, d2, a) = choose|i: u16, d2: Dte, a: DmaAddr| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_faults(
                mem,
                regs,
                no_cache(),
                d2,
                a,
                p,
            );
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_consistent_entry(mem, regs, device_id, d, i);
        assert(walk_faults_at(mem, regs, a, mode, root, Perms::all(), p));
        lemma_faults_level(mem, regs, a, mode, root, Perms::all(), p);
        lemma_well_formed_faults_harmless(mem, regs, d);
        a
    } else {
        let (i, d2, a) = choose|i: u16, d2: Dte, a: DmaAddr| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] may_walk_open(
                mem,
                regs,
                no_cache(),
                d2,
                a,
            ) && pde_usable_for(p, dte_domain(d2), a);
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_domain_not_open(mem, regs, device_id, d, i, d2, a);
        a
    }
}

/// With the caches fresh for `did`, no walk through a valid entry in memory with that DomainID is
/// one that the model leaves open, its tables being well formed.
proof fn lemma_fresh_not_open(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    did: u64,
    device_id: u16,
    d: Dte,
    addr: DmaAddr,
)
    requires
        amdvi_fresh(mem, regs, pre, did),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, did),
        domain_tables_ok(mem, regs, did),
        dte(mem, regs, device_id) == Some(d),
        dte_domain(d) == did,
    ensures
        !may_walk_open(mem, regs, pre, d, addr),
{
    if dte_v(d) && dte_tv(d) && dte_mode(d) != 0 {
        let (mode, root) = (dte_mode(d) as nat, d.lo & mask(51, 12));
        assert(walk_well_formed(mem, regs, addr, mode, root));
        lemma_well_formed_not_open(mem, regs, addr, mode, root, dte_perms(d));
        lemma_well_formed_not_open(mem, regs, addr, mode, root, Perms::all());
        assert forall|q: Perms|
            !#[trigger] may_walk_tables(mem, regs, pre, d, addr, IoWalk::Open, q) by {
            if exists|p: PdeCached| #[trigger]
                pre.pdes.contains(p) && pde_usable_for(p, did, addr) && IoWalk::Open == pde_resume(
                    mem,
                    regs,
                    addr,
                    p,
                    Perms::all(),
                ) {
                let p = choose|p: PdeCached| #[trigger]
                    pre.pdes.contains(p) && pde_usable_for(p, did, addr) && IoWalk::Open
                        == pde_resume(mem, regs, addr, p, Perms::all());
                let seen = lemma_fresh_pde_source(mem, regs, device_id, d, p);
                if !pde_harmless(p) {
                    lemma_reaches_other(mem, regs, seen, addr, mode, root, Perms::all(), p);
                    lemma_resume_with_perms(
                        mem,
                        regs,
                        addr,
                        mode,
                        root,
                        Perms::all(),
                        p,
                        Perms::all(),
                    );
                    assert(Perms::all().and(Perms::all()) == Perms::all());
                }
            }
        }
    }
}

/// With the caches fresh for `did`, the walk of `addr` through entry `d` in memory, with DomainID
/// `did`, that reaches page directory entry `c`, from `d`'s root or below a cached entry, reaches
/// it from `d`'s root, with nothing cached.
proof fn lemma_fresh_pde_reaches(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    did: u64,
    device_id: u16,
    d: Dte,
    addr: DmaAddr,
    c: PdeCached,
)
    requires
        amdvi_fresh(mem, regs, pre, did),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, did),
        domain_tables_ok(mem, regs, did),
        dte(mem, regs, device_id) == Some(d),
        dte_domain(d) == did,
        pde_reaches(mem, regs, pre, d, addr, c),
    ensures
        pde_reaches(mem, regs, no_cache(), d, addr, c),
{
    let (mode, root) = (dte_mode(d) as nat, d.lo & mask(51, 12));
    if !walk_reaches(mem, regs, addr, mode, root, Perms::all(), c) || c.entry_perms != dte_perms(d)
        || addr >> (12 + 9 * dte_mode(d)) as u64 != 0 {
        let p = choose|p: PdeCached| #[trigger]
            pre.pdes.contains(p) && pde_usable_for(p, dte_domain(d), addr) && {
                let next = bits(p.entry, 11, 9) as nat;
                &&& c.entry_perms == p.entry_perms || c.entry_perms == dte_perms(d)
                &&& skipped_zero(addr, (next + 1) as nat, (p.level - 1) as nat)
                &&& walk_reaches(mem, regs, addr, next, p.entry & mask(51, 12), p.perms, c)
            };
        let seen = lemma_fresh_pde_source(mem, regs, device_id, d, p);
        if !pde_harmless(p) {
            lemma_reaches_other(mem, regs, seen, addr, mode, root, Perms::all(), p);
            lemma_reaches_through(mem, regs, addr, mode, root, Perms::all(), p, c);
            lemma_reaches_level(mem, regs, seen, mode, root, Perms::all(), p);
            lemma_prefix_above(seen, addr, p.level, mode);
            lemma_shift_more(seen, addr, level_shift(mode), (12 + 9 * mode) as u64);
        }
    }
    assert(forall|q: PdeCached| !#[trigger] no_cache().pdes.contains(q));
}

/// With the caches fresh for `did`, the walk of `addr` through entry `d` in memory, with DomainID
/// `did`, that faults at page directory entry `c`, from `d`'s root or below a cached entry, faults
/// at it from `d`'s root, with nothing cached.
proof fn lemma_fresh_pde_faults(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    did: u64,
    device_id: u16,
    d: Dte,
    addr: DmaAddr,
    c: PdeCached,
)
    requires
        amdvi_fresh(mem, regs, pre, did),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, did),
        domain_tables_ok(mem, regs, did),
        dte(mem, regs, device_id) == Some(d),
        dte_domain(d) == did,
        pde_faults(mem, regs, pre, d, addr, c),
    ensures
        pde_faults(mem, regs, no_cache(), d, addr, c),
{
    let (mode, root) = (dte_mode(d) as nat, d.lo & mask(51, 12));
    if !walk_faults_at(mem, regs, addr, mode, root, Perms::all(), c) || c.entry_perms != dte_perms(
        d,
    ) || addr >> (12 + 9 * dte_mode(d)) as u64 != 0 {
        let p = choose|p: PdeCached| #[trigger]
            pre.pdes.contains(p) && pde_usable_for(p, dte_domain(d), addr) && {
                let next = bits(p.entry, 11, 9) as nat;
                &&& c.entry_perms == p.entry_perms || c.entry_perms == dte_perms(d)
                &&& skipped_zero(addr, (next + 1) as nat, (p.level - 1) as nat)
                &&& walk_faults_at(mem, regs, addr, next, p.entry & mask(51, 12), p.perms, c)
            };
        let seen = lemma_fresh_pde_source(mem, regs, device_id, d, p);
        if !pde_harmless(p) {
            lemma_reaches_other(mem, regs, seen, addr, mode, root, Perms::all(), p);
            lemma_faults_through(mem, regs, addr, mode, root, Perms::all(), p, c);
            lemma_reaches_level(mem, regs, seen, mode, root, Perms::all(), p);
            lemma_prefix_above(seen, addr, p.level, mode);
            lemma_shift_more(seen, addr, level_shift(mode), (12 + 9 * mode) as u64);
        } else {
            lemma_faults_level(
                mem,
                regs,
                addr,
                bits(p.entry, 11, 9) as nat,
                p.entry & mask(51, 12),
                p.perms,
                c,
            );
        }
    }
    assert(forall|q: PdeCached| !#[trigger] no_cache().pdes.contains(q));
}

/// With the caches fresh for `did`, a page directory entry for `did` that the IOMMU may cache may
/// be cached with nothing else cached.
pub proof fn lemma_fresh_pde_fill(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    did: u64,
    c: PdeCached,
)
    requires
        amdvi_fresh(mem, regs, pre, did),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, did),
        domain_tables_ok(mem, regs, did),
        pde_may_cache(mem, regs, pre, c),
        c.domain == did,
    ensures
        pde_may_cache(mem, regs, no_cache(), c),
{
    if exists|i: u16, d: Dte, addr: DmaAddr| #[trigger]
        dte_may_use(mem, regs, pre, i, d) && #[trigger] pde_reaches(mem, regs, pre, d, addr, c) {
        let (i, d, addr) = choose|i: u16, d: Dte, addr: DmaAddr| #[trigger]
            dte_may_use(mem, regs, pre, i, d) && #[trigger] pde_reaches(mem, regs, pre, d, addr, c);
        assert(dte_may_cache(mem, regs, DteCached { device_id: i, dte: d }) || dte(mem, regs, i)
            == Some(d));
        lemma_fresh_pde_reaches(mem, regs, pre, did, i, d, addr, c);
        assert(dte_may_use(mem, regs, no_cache(), i, d));
    } else if exists|i: u16, d: Dte, addr: DmaAddr| #[trigger]
        dte_may_use(mem, regs, pre, i, d) && #[trigger] pde_faults(mem, regs, pre, d, addr, c) {
        let (i, d, addr) = choose|i: u16, d: Dte, addr: DmaAddr| #[trigger]
            dte_may_use(mem, regs, pre, i, d) && #[trigger] pde_faults(mem, regs, pre, d, addr, c);
        assert(dte_may_cache(mem, regs, DteCached { device_id: i, dte: d }) || dte(mem, regs, i)
            == Some(d));
        lemma_fresh_pde_faults(mem, regs, pre, did, i, d, addr, c);
        assert(dte_may_use(mem, regs, no_cache(), i, d));
    } else {
        let (i, d, addr) = choose|i: u16, d: Dte, addr: DmaAddr| #[trigger]
            dte_may_use(mem, regs, pre, i, d) && #[trigger] may_walk_open(mem, regs, pre, d, addr)
                && pde_usable_for(c, dte_domain(d), addr);
        assert(dte_may_cache(mem, regs, DteCached { device_id: i, dte: d }) || dte(mem, regs, i)
            == Some(d));
        lemma_fresh_not_open(mem, regs, pre, did, i, d, addr);
    }
}

/// A part `e` of cached translation `x`, which may be cached with nothing else cached, that the
/// IOMMU may cache through entry `d` in memory for an address that `x` covers, may be cached with
/// nothing else cached too: `x` is a part of the translation that a walk with nothing cached gives
/// for an address in its page, or stands for an entry at which such a walk faults, and so is `e`.
/// It's the case of `lemma_fresh_translation_fill` in which the walk through `d` finds `x`, and
/// hv's driver applies it in the memory that justified `x`.
pub proof fn lemma_fresh_cached_fill(
    mem: PhysMem,
    regs: AmdViRegs,
    did: u64,
    device_id: u16,
    d: Dte,
    addr: DmaAddr,
    x: TranslationCached,
    e: TranslationCached,
)
    requires
        translation_may_cache(mem, regs, no_cache(), x),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, did),
        domain_tables_ok(mem, regs, did),
        dte(mem, regs, device_id) == Some(d),
        walks(regs, d),
        dte_domain(d) == did,
        translation_usable_for(x, did, addr),
        e.entry_perms == x.entry_perms || e.entry_perms == dte_perms(d),
        e.domain == did && e.prefix == addr >> e.t.size.shift() && fractures(x.t, addr, e.t),
    ensures
        translation_may_cache(mem, regs, no_cache(), e),
{
    let (mode, root) = (dte_mode(d) as nat, d.lo & mask(51, 12));
    assert(forall|q: PdeCached| !#[trigger] no_cache().pdes.contains(q));
    assert(forall|q: TranslationCached| !#[trigger] no_cache().translations.contains(q));
    if exists|i: u16, d2: Dte, seen: DmaAddr, t: IoTranslation| #[trigger]
        dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] may_walk_tables(
            mem,
            regs,
            no_cache(),
            d2,
            seen,
            IoWalk::Translated(t),
            x.entry_perms,
        ) && {
            &&& x.domain == dte_domain(d2) && x.prefix == seen >> x.t.size.shift()
            &&& fractures(t, seen, x.t)
        } {
        let (i, d2, seen, t) = choose|i: u16, d2: Dte, seen: DmaAddr, t: IoTranslation| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] may_walk_tables(
                mem,
                regs,
                no_cache(),
                d2,
                seen,
                IoWalk::Translated(t),
                x.entry_perms,
            ) && {
                &&& x.domain == dte_domain(d2) && x.prefix == seen >> x.t.size.shift()
                &&& fractures(t, seen, x.t)
            };
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_consistent_entry(mem, regs, device_id, d, i);
        assert(io_walk_from(mem, regs, seen, mode, root, Perms::all()) == IoWalk::Translated(t));
        lemma_walk_size(mem, regs, seen, mode, root, Perms::all());
        lemma_walk_aligned(mem, regs, seen, mode, root, Perms::all());
        lemma_shift_more(seen, addr, x.t.size.shift(), t.size.shift());
        assert(walk_well_formed(mem, regs, seen, mode, root));
        lemma_walk_same_leaf(mem, regs, seen, addr, mode, root, Perms::all());
        lemma_shift_more(seen, addr, t.size.shift(), (12 + 9 * mode) as u64);
        lemma_fractures_other(t, seen, addr, x.t);
        lemma_fractures_trans(t, addr, x.t, e.t);
        assert(may_walk_tables(
            mem,
            regs,
            no_cache(),
            d,
            addr,
            IoWalk::Translated(t),
            e.entry_perms,
        ));
        assert(dte_may_use(mem, regs, no_cache(), device_id, d));
    } else if exists|i: u16, d2: Dte, seen: DmaAddr, c: PdeCached| #[trigger]
        dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_faults(
            mem,
            regs,
            no_cache(),
            d2,
            seen,
            c,
        ) && {
            &&& x.domain == dte_domain(d2) && x.entry_perms == c.entry_perms
            &&& x.prefix == seen >> x.t.size.shift() && x.t.perms == c.perms
            &&& c.level <= 3 ==> fractures(faulting_translation(c), seen, x.t)
        } {
        let (i, d2, seen, c) = choose|i: u16, d2: Dte, seen: DmaAddr, c: PdeCached| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] pde_faults(
                mem,
                regs,
                no_cache(),
                d2,
                seen,
                c,
            ) && {
                &&& x.domain == dte_domain(d2) && x.entry_perms == c.entry_perms
                &&& x.prefix == seen >> x.t.size.shift() && x.t.perms == c.perms
                &&& c.level <= 3 ==> fractures(faulting_translation(c), seen, x.t)
            };
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_consistent_entry(mem, regs, device_id, d, i);
        assert(walk_faults_at(mem, regs, seen, mode, root, Perms::all(), c));
        lemma_faults_level(mem, regs, seen, mode, root, Perms::all(), c);
        lemma_well_formed_faults_harmless(mem, regs, d);
        lemma_shift_more(seen, addr, x.t.size.shift(), level_shift(c.level));
        lemma_faults_other(mem, regs, seen, addr, mode, root, Perms::all(), c);
        lemma_prefix_above(seen, addr, c.level, mode);
        lemma_shift_more(seen, addr, level_shift(mode), (12 + 9 * mode) as u64);
        if c.level <= 3 {
            lemma_faulting_aligned(c);
            lemma_fractures_other(faulting_translation(c), seen, addr, x.t);
            lemma_fractures_trans(faulting_translation(c), addr, x.t, e.t);
        }
        assert(pde_faults(mem, regs, no_cache(), d, addr, c));
        assert(dte_may_use(mem, regs, no_cache(), device_id, d));
    } else {
        let (i, d2, seen) = choose|i: u16, d2: Dte, seen: DmaAddr| #[trigger]
            dte_may_use(mem, regs, no_cache(), i, d2) && #[trigger] may_walk_open(
                mem,
                regs,
                no_cache(),
                d2,
                seen,
            ) && x.domain == dte_domain(d2) && x.prefix == seen >> x.t.size.shift();
        lemma_no_cache_dte(mem, regs, i, d2);
        lemma_domain_not_open(mem, regs, device_id, d, i, d2, seen);
    }
}

/// With the caches fresh for `did`, a translation for `did` that the IOMMU may cache may be
/// cached with nothing else cached.
proof fn lemma_fresh_translation_fill(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    did: u64,
    e: TranslationCached,
)
    requires
        amdvi_fresh(mem, regs, pre, did),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, did),
        domain_tables_ok(mem, regs, did),
        translation_may_cache(mem, regs, pre, e),
        e.domain == did,
    ensures
        translation_may_cache(mem, regs, no_cache(), e),
{
    assert(forall|q: PdeCached| !#[trigger] no_cache().pdes.contains(q));
    assert(forall|q: TranslationCached| !#[trigger] no_cache().translations.contains(q));
    if exists|i: u16, d: Dte, addr: DmaAddr, t: IoTranslation| #[trigger]
        dte_may_use(mem, regs, pre, i, d) && #[trigger] may_walk_tables(
            mem,
            regs,
            pre,
            d,
            addr,
            IoWalk::Translated(t),
            e.entry_perms,
        ) && {
            &&& e.domain == dte_domain(d) && e.prefix == addr >> e.t.size.shift()
            &&& fractures(t, addr, e.t)
        } {
        let (i, d, addr, t) = choose|i: u16, d: Dte, addr: DmaAddr, t: IoTranslation| #[trigger]
            dte_may_use(mem, regs, pre, i, d) && #[trigger] may_walk_tables(
                mem,
                regs,
                pre,
                d,
                addr,
                IoWalk::Translated(t),
                e.entry_perms,
            ) && {
                &&& e.domain == dte_domain(d) && e.prefix == addr >> e.t.size.shift()
                &&& fractures(t, addr, e.t)
            };
        assert(dte_may_cache(mem, regs, DteCached { device_id: i, dte: d }) || dte(mem, regs, i)
            == Some(d));
        let (mode, root) = (dte_mode(d) as nat, d.lo & mask(51, 12));
        if exists|p: PdeCached| #[trigger]
            pre.pdes.contains(p) && pde_usable_for(p, did, addr) && {
                &&& e.entry_perms == p.entry_perms || e.entry_perms == dte_perms(d)
                &&& IoWalk::Translated(t) == pde_resume(mem, regs, addr, p, Perms::all())
            } {
            let p = choose|p: PdeCached| #[trigger]
                pre.pdes.contains(p) && pde_usable_for(p, did, addr) && {
                    &&& e.entry_perms == p.entry_perms || e.entry_perms == dte_perms(d)
                    &&& IoWalk::Translated(t) == pde_resume(mem, regs, addr, p, Perms::all())
                };
            let seen = lemma_fresh_pde_source(mem, regs, i, d, p);
            if !pde_harmless(p) {
                lemma_reaches_other(mem, regs, seen, addr, mode, root, Perms::all(), p);
                lemma_resume_with_perms(mem, regs, addr, mode, root, Perms::all(), p, Perms::all());
                assert(Perms::all().and(Perms::all()) == Perms::all());
                lemma_reaches_level(mem, regs, seen, mode, root, Perms::all(), p);
                lemma_prefix_above(seen, addr, p.level, mode);
                lemma_shift_more(seen, addr, level_shift(mode), (12 + 9 * mode) as u64);
            }
            assert(may_walk_tables(
                mem,
                regs,
                no_cache(),
                d,
                addr,
                IoWalk::Translated(t),
                e.entry_perms,
            ));
        } else if exists|x: TranslationCached| #[trigger]
            pre.translations.contains(x) && translation_usable_for(x, did, addr) && {
                &&& e.entry_perms == x.entry_perms || e.entry_perms == dte_perms(d)
                &&& IoWalk::Translated(t) == IoWalk::Translated(x.t)
            } {
            let x = choose|x: TranslationCached| #[trigger]
                pre.translations.contains(x) && translation_usable_for(x, did, addr) && {
                    &&& e.entry_perms == x.entry_perms || e.entry_perms == dte_perms(d)
                    &&& IoWalk::Translated(t) == IoWalk::Translated(x.t)
                };
            assert(translation_may_cache(mem, regs, no_cache(), x));
            lemma_fresh_cached_fill(mem, regs, did, i, d, addr, x, e);
        } else {
            assert(may_walk_tables(
                mem,
                regs,
                no_cache(),
                d,
                addr,
                IoWalk::Translated(t),
                e.entry_perms,
            ));
        }
        assert(dte_may_use(mem, regs, no_cache(), i, d));
    } else if exists|i: u16, d: Dte, addr: DmaAddr, c: PdeCached| #[trigger]
        dte_may_use(mem, regs, pre, i, d) && #[trigger] pde_faults(mem, regs, pre, d, addr, c) && {
            &&& e.domain == dte_domain(d) && e.entry_perms == c.entry_perms
            &&& e.prefix == addr >> e.t.size.shift() && e.t.perms == c.perms
            &&& c.level <= 3 ==> fractures(faulting_translation(c), addr, e.t)
        } {
        let (i, d, addr, c) = choose|i: u16, d: Dte, addr: DmaAddr, c: PdeCached| #[trigger]
            dte_may_use(mem, regs, pre, i, d) && #[trigger] pde_faults(mem, regs, pre, d, addr, c)
                && {
                &&& e.domain == dte_domain(d) && e.entry_perms == c.entry_perms
                &&& e.prefix == addr >> e.t.size.shift() && e.t.perms == c.perms
                &&& c.level <= 3 ==> fractures(faulting_translation(c), addr, e.t)
            };
        assert(dte_may_cache(mem, regs, DteCached { device_id: i, dte: d }) || dte(mem, regs, i)
            == Some(d));
        lemma_fresh_pde_faults(mem, regs, pre, did, i, d, addr, c);
        assert(dte_may_use(mem, regs, no_cache(), i, d));
    } else {
        let (i, d, addr) = choose|i: u16, d: Dte, addr: DmaAddr| #[trigger]
            dte_may_use(mem, regs, pre, i, d) && #[trigger] may_walk_open(mem, regs, pre, d, addr)
                && e.domain == dte_domain(d) && e.prefix == addr >> e.t.size.shift();
        assert(dte_may_cache(mem, regs, DteCached { device_id: i, dte: d }) || dte(mem, regs, i)
            == Some(d));
        lemma_fresh_not_open(mem, regs, pre, did, i, d, addr);
    }
}

/// With consistent domains, entries within the model, and well-formed, inert tables under DomainID
/// `did`, a fill keeps caches that are fresh for `did` fresh: the IOMMU caches for `did` only
/// what walks of memory, or walks resumed below fresh cached entries, reach, fault at, or
/// translate to, and parts of those translations. It's the counterpart of
/// `iotlb::proofs::lemma_vtd_fill_keeps_fresh`.
pub proof fn lemma_amdvi_fill_keeps_fresh(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    post: AmdViCache,
    did: u64,
)
    requires
        amdvi_fresh(mem, regs, pre, did),
        amdvi_domains_consistent(mem, regs),
        domain_modeled(mem, regs, did),
        domain_tables_ok(mem, regs, did),
        amdvi_fill(mem, regs, pre, post),
    ensures
        amdvi_fresh(mem, regs, post, did),
{
    if exists|c: DteCached| #[trigger]
        dte_may_cache(mem, regs, c) && post == (AmdViCache { dtes: pre.dtes.insert(c), ..pre }) {
        let c = choose|c: DteCached| #[trigger]
            dte_may_cache(mem, regs, c) && post == AmdViCache { dtes: pre.dtes.insert(c), ..pre };
        assert forall|x: DteCached| #[trigger] post.dtes.contains(x) implies dte_may_cache(
            mem,
            regs,
            x,
        ) by {
            if x != c {
                assert(pre.dtes.contains(x));
            }
        }
    } else if exists|c: PdeCached| #[trigger]
        pde_may_cache(mem, regs, pre, c) && post == (AmdViCache {
            pdes: pre.pdes.insert(c),
            ..pre
        }) {
        let c = choose|c: PdeCached| #[trigger]
            pde_may_cache(mem, regs, pre, c) && post == AmdViCache {
                pdes: pre.pdes.insert(c),
                ..pre
            };
        if c.domain == did {
            lemma_fresh_pde_fill(mem, regs, pre, did, c);
        }
        assert forall|x: PdeCached| #[trigger]
            post.pdes.contains(x) && x.domain == did implies pde_may_cache(mem, regs, no_cache(), x)
            || pde_harmless(x) by {
            if x != c {
                assert(pre.pdes.contains(x));
            }
        }
    } else {
        let e = choose|e: TranslationCached| #[trigger]
            translation_may_cache(mem, regs, pre, e) && post == AmdViCache {
                translations: pre.translations.insert(e),
                ..pre
            };
        if e.domain == did {
            lemma_fresh_translation_fill(mem, regs, pre, did, e);
        }
        assert forall|x: TranslationCached| #[trigger]
            post.translations.contains(x) && x.domain == did implies translation_may_cache(
            mem,
            regs,
            no_cache(),
            x,
        ) by {
            if x != e {
                assert(pre.translations.contains(x));
            }
        }
    }
}

} // verus!
