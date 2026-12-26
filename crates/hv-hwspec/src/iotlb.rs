// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The translation caches of a remapping hardware unit in legacy mode (VT-d §6.2): the
//! context-cache, the IOTLB, and the second-stage paging-structure caches.
//!
//! As in the `tlb` module, a cached entry stays until an invalidation or an eviction removes
//! it, and the hardware may use it instead of the structures in memory while its tags match a
//! request: the source-id for the context-cache and the IOTLB, and the domain-id for the
//! paging-structure caches (Table 17). With CM = 0, the hardware caches nothing that faults
//! (§6.2.2, §6.2.4.1, §6.2.5.5). The model allows every fill and eviction that the
//! architecture permits.

use crate::addr::*;
use crate::vtd::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A context-cache entry (§6.2.2): the context entry for requests from `source_id`.
pub struct ContextCached {
    pub source_id: u16,
    pub ctx: ContextEntry,
}

/// A second-stage paging-structure-cache entry (§6.2.5, Table 19): the state of a walk for
/// domain-id `did` after it read `entry`, which references a paging structure, at `level`, for
/// the input addresses whose bits above `level_shift(level)` are `prefix`.
pub struct SsCached {
    pub did: u64,
    pub level: nat,
    pub prefix: u64,
    pub entry: u64,
    /// The permissions of the entries walked, including `entry`, ANDed.
    pub perms: Perms,
}

/// Whether the hardware, with the root table at `rta` and context-cache `context`, may use
/// context entry `ctx` for requests from `source_id`: the valid entry in memory, or a cached
/// entry, which it may use instead (§6.2.7).
pub open spec fn context_may_use(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    context: Set<ContextCached>,
    source_id: u16,
    ctx: ContextEntry,
) -> bool {
    context_entry(mem, caps, rta, source_id) == Some(ctx) || context.contains(
        ContextCached { source_id, ctx },
    )
}

/// Whether the hardware may cache context-cache entry `c`: it's the valid context entry in
/// memory for its source-id (§6.2.2).
pub open spec fn context_may_cache(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    c: ContextCached,
) -> bool {
    context_entry(mem, caps, rta, c.source_id) == Some(c.ctx)
}

/// Whether paging-structure-cache entry `c` is tagged with domain-id `did` and covers `addr`,
/// so that the hardware may use it to translate `addr` for that domain (§6.2.7).
pub open spec fn ss_usable_for(c: SsCached, did: u64, addr: DmaAddr) -> bool {
    c.did == did && c.prefix == addr >> level_shift(c.level)
}

/// Whether the hardware may translate `addr` with result `t` for a request with context entry
/// `ctx` (§6.2.7): as a walk in memory does, or, for an address below the input width, by
/// resuming the walk below a usable entry of `ss` for the domain-id of `ctx`.
pub open spec fn ss_may_translate(
    mem: PhysMem,
    caps: VtdCaps,
    ss: Set<SsCached>,
    ctx: ContextEntry,
    addr: DmaAddr,
    t: Option<SsTranslation>,
) -> bool {
    ||| t == ss_translate(mem, caps, ctx, addr)
    ||| {
        &&& context_tt(ctx) != 2 && addr >> input_width(caps, ctx) == 0
        &&& exists|c: SsCached| #[trigger]
            ss.contains(c) && ss_usable_for(c, context_did(ctx), addr) && t == ss_walk_from(
                mem,
                caps,
                addr,
                (c.level - 1) as nat,
                c.entry & mask(51, 12),
                c.perms,
            )
    }
}

/// Whether the walk for `addr` that continues in the table at `table`, at `level`, with
/// permissions `perms`, reads `c.entry` at `c.level` with permissions `c.perms`, every entry
/// read being present, setting no reserved bit, and referencing a paging structure.
pub open spec fn ss_walk_reaches(
    mem: PhysMem,
    caps: VtdCaps,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: SsCached,
) -> bool
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let perms = perms.and(ss_entry_perms(entry));
    &&& level > 0 && ss_present(entry) && !ss_reserved_bit_set(caps, entry, level)
    &&& !ss_is_leaf(entry, level)
    &&& if level == c.level {
        entry == c.entry && perms == c.perms && c.prefix == addr >> level_shift(level)
    } else {
        level > c.level && ss_walk_reaches(
            mem,
            caps,
            addr,
            (level - 1) as nat,
            entry & mask(51, 12),
            perms,
            c,
        )
    }
}

/// Whether the walk for `addr`, below the input width, with context entry `ctx` reaches `c` for
/// the domain-id of `ctx`, from the second-stage root or from a usable entry of `ss`.
pub open spec fn ss_walk_from_reaches(
    mem: PhysMem,
    caps: VtdCaps,
    ss: Set<SsCached>,
    ctx: ContextEntry,
    addr: DmaAddr,
    c: SsCached,
) -> bool {
    &&& context_tt(ctx) != 2 && c.did == context_did(ctx) && addr >> input_width(caps, ctx) == 0
    &&& {
        ||| ss_walk_reaches(mem, caps, addr, (context_aw(ctx) + 2) as nat, ctx.lo, Perms::all(), c)
        ||| exists|d: SsCached| #[trigger]
            ss.contains(d) && ss_usable_for(d, c.did, addr) && ss_walk_reaches(
                mem,
                caps,
                addr,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
                c,
            )
    }
}

/// Whether the hardware, with the root table at `rta` and caches `context` and `ss`, may cache
/// paging-structure-cache entry `c` (§6.2.5.4, §6.2.5.5): the walk for some address, with a
/// context entry that it may use, reaches `c`. A fill may happen at any time, even for entries
/// that no translation uses.
pub open spec fn ss_may_cache(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    context: Set<ContextCached>,
    ss: Set<SsCached>,
    c: SsCached,
) -> bool {
    exists|source_id: u16, ctx: ContextEntry, addr: DmaAddr| #[trigger]
        context_may_use(mem, caps, rta, context, source_id, ctx) && #[trigger] ss_walk_from_reaches(
            mem,
            caps,
            ss,
            ctx,
            addr,
            c,
        )
}

/// An IOTLB entry (§6.2.4, Tables 17 and 18): translation `t` of the input addresses whose bits
/// above `t.size.shift()` are `prefix`, for requests from `source_id`, tagged with the domain-id
/// `did` of the context entry that led to it.
pub struct IotlbCached {
    pub source_id: u16,
    pub did: u64,
    pub prefix: u64,
    pub t: SsTranslation,
}

/// The translation caches of a remapping hardware unit.
pub struct VtdCache {
    pub context: Set<ContextCached>,
    pub iotlb: Set<IotlbCached>,
    pub ss: Set<SsCached>,
}

/// Whether IOTLB translation `small` may stand for translation `t` of `addr` (§6.2.4.1): it's
/// `t`, or a fractured translation, which maps the smaller page that contains `addr` to the
/// corresponding part of `t`'s page with `t`'s permissions.
pub open spec fn fractures(t: SsTranslation, addr: DmaAddr, small: SsTranslation) -> bool {
    &&& small.size.shift() <= t.size.shift() && small.perms == t.perms
    &&& small.page == (t.page | t.size.offset(addr)) & mask(63, small.size.shift())
}

/// Whether the hardware may cache IOTLB entry `e` (§6.2.4.1): with a context entry that it may
/// use for requests from `e.source_id`, it may translate some address outside the interrupt
/// address range in the page of `e` to a translation that `e.t` may stand for, and `e` is tagged
/// with that context entry's domain-id. A fill may happen at any time.
pub open spec fn iotlb_may_cache(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    e: IotlbCached,
) -> bool {
    exists|ctx: ContextEntry, addr: DmaAddr, t: SsTranslation| #[trigger]
        ss_may_translate(mem, caps, cache.ss, ctx, addr, Some(t)) && {
            &&& context_may_use(mem, caps, rta, cache.context, e.source_id, ctx)
            &&& e.did == context_did(ctx) && !in_interrupt_range(addr)
            &&& e.prefix == addr >> e.t.size.shift() && fractures(t, addr, e.t)
        }
}

/// Whether IOTLB entry `e` is tagged with `source_id` and covers `addr`, so that the hardware
/// may use it for a request from `source_id` to `addr` instead of the context entry and the
/// paging structures (§6.2.4.1, §6.2.7).
pub open spec fn iotlb_usable_for(e: IotlbCached, source_id: u16, addr: DmaAddr) -> bool {
    e.source_id == source_id && e.prefix == addr >> e.t.size.shift()
}

/// Whether outcome `o` accesses the frame that contains `pa`.
pub open spec fn accesses_frame(o: DmaOutcome, pa: PhysAddr) -> bool {
    o is Access && frame_number(o->0) == frame_number(pa)
}

/// Whether request `req` may access the frame that contains `pa`, with the tags of domain-id
/// `did`, when the remapping unit has the root table at `rta` and caches `cache` (§6.2.7):
/// through a context entry that the hardware may use and a translation that it may compute,
/// or, for an untranslated request, through a usable IOTLB entry. A request with PASID never
/// accesses memory, whatever the caches hold (Table 30: RTA.2), and neither does an untranslated
/// request to the interrupt address range (§3.15).
pub open spec fn dma_may_access(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    cache: VtdCache,
    req: DmaRequest,
    did: u64,
    pa: PhysAddr,
) -> bool {
    &&& !req.pasid
    &&& req.translated || !in_interrupt_range(req.addr)
    &&& {
        ||| exists|ctx: ContextEntry, t: Option<SsTranslation>| #[trigger]
            ss_may_translate(mem, caps, cache.ss, ctx, req.addr, t) && {
                &&& context_may_use(mem, caps, rta, cache.context, req.source_id, ctx)
                &&& did == context_did(ctx)
                &&& accesses_frame(dma_outcome_with(caps, ctx, req, t), pa)
            }
        ||| exists|e: IotlbCached| #[trigger]
            cache.iotlb.contains(e) && {
                &&& !req.translated && iotlb_usable_for(e, req.source_id, req.addr)
                &&& did == e.did && accesses_frame(outcome_through(req, e.t), pa)
            }
    }
}

/// Whether `post` is `pre` with one entry added that the hardware may cache; it may do so at
/// any time.
pub open spec fn vtd_fill(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    pre: VtdCache,
    post: VtdCache,
) -> bool {
    ||| exists|c: ContextCached| #[trigger]
        context_may_cache(mem, caps, rta, c) && post == VtdCache {
            context: pre.context.insert(c),
            ..pre
        }
    ||| exists|e: IotlbCached| #[trigger]
        iotlb_may_cache(mem, caps, rta, pre, e) && post == VtdCache {
            iotlb: pre.iotlb.insert(e),
            ..pre
        }
    ||| exists|c: SsCached| #[trigger]
        ss_may_cache(mem, caps, rta, pre.context, pre.ss, c) && post == VtdCache {
            ss: pre.ss.insert(c),
            ..pre
        }
}

/// Whether `post` keeps only entries that `pre` caches: the hardware may evict any entry at any
/// time (§6.2.4, §6.2.5.5).
pub open spec fn vtd_evicts(pre: VtdCache, post: VtdCache) -> bool {
    &&& post.context.subset_of(pre.context)
    &&& post.iotlb.subset_of(pre.iotlb)
    &&& post.ss.subset_of(pre.ss)
}

/// A request that the hardware allowed to access frame `frame` with the tags of domain-id `did`
/// (see `dma_may_access`), and that hasn't reached memory yet: a non-committed request, which
/// may still access the frame until it commits (§6.5.4). §6.5.4's draining covers requests to
/// memory; one to a peer destination, such as another device's registers, may stay pending.
pub struct PendingDma {
    pub did: u64,
    pub req: DmaRequest,
    pub frame: FrameNumber,
}

/// The granularities of context-cache invalidation (§6.5.1.1, §6.5.2.1).
pub enum ContextInvalidation {
    Global,
    /// Domain-selective: the entries with domain-id `did`.
    Domain { did: u64 },
    /// Device-selective: the entries for `source_id` with domain-id `did`. The function mask,
    /// which can only widen the invalidation, isn't modeled.
    Device { did: u64, source_id: u16 },
}

/// Whether context-cache invalidation `inv` covers entry `c` (§6.5.2.1).
pub open spec fn context_inv_covers(inv: ContextInvalidation, c: ContextCached) -> bool {
    match inv {
        ContextInvalidation::Global => true,
        ContextInvalidation::Domain { did } => context_did(c.ctx) == did,
        ContextInvalidation::Device { did, source_id } => context_did(c.ctx) == did && c.source_id
            == source_id,
    }
}

/// Whether `post` can follow `pre` through context-cache invalidation `inv`, once it completes
/// (§6.5.1.1, §6.5.2.1): it invalidates the entries that `inv` covers, and may invalidate
/// others too. IOTLB entries stay usable by source-id, so software follows it with an IOTLB
/// invalidation (§6.2.2.1).
pub open spec fn context_invalidate(
    pre: VtdCache,
    post: VtdCache,
    inv: ContextInvalidation,
) -> bool {
    &&& vtd_evicts(pre, post)
    &&& forall|c: ContextCached| #[trigger] post.context.contains(c) ==> !context_inv_covers(inv, c)
}

/// The granularities of IOTLB invalidation (§6.5.1.2, §6.5.2.3).
pub enum IotlbInvalidation {
    Global,
    /// Domain-selective: the entries with domain-id `did`.
    Domain { did: u64 },
    /// Page-selective-within-domain: the entries with domain-id `did` for the input addresses
    /// whose bits above 11 + `am` are those of `addr` (Table 22). With the invalidation hint
    /// `ih`, the paging-structure caches are preserved.
    Page { did: u64, addr: u64, am: u64, ih: bool },
}

/// The drain hints of an IOTLB invalidation, DR and DW (§6.5.2.3), which ask the unit to drain
/// reads and writes before the invalidation completes.
pub struct DrainHints {
    pub dr: bool,
    pub dw: bool,
}

/// Whether an IOTLB invalidation with drain hints `h` drains requests of kind `kind` (§6.5.4):
/// a unit whose VER_REG major version is 2 or higher always drains; an older one drains reads if
/// DR is set and it reports DRD, and writes if DW is set and it reports DWD. An atomic operation
/// both reads and writes.
pub open spec fn drains_kind(caps: VtdCaps, h: DrainHints, kind: DmaKind) -> bool {
    caps.major_version >= 2 || match kind {
        DmaKind::Read => h.dr && caps.drd,
        DmaKind::Write => h.dw && caps.dwd,
        DmaKind::Atomic => h.dr && caps.drd && h.dw && caps.dwd,
    }
}

/// Whether an IOTLB invalidation with drain hints `h` drains requests of every kind.
pub open spec fn drains_all(caps: VtdCaps, h: DrainHints) -> bool {
    caps.major_version >= 2 || (h.dr && caps.drd && h.dw && caps.dwd)
}

/// Whether the input addresses whose bits above `shift` are `prefix` lie within the range of
/// address `addr` and address mask `am`.
pub open spec fn within_range(prefix: u64, shift: u64, addr: u64, am: u64) -> bool {
    shift <= 12 + am && prefix >> (12 + am - shift) as u64 == addr >> (12 + am) as u64
}

/// Whether some of the input addresses whose bits above `shift` are `prefix` lie within that
/// range.
pub open spec fn overlaps_range(prefix: u64, shift: u64, addr: u64, am: u64) -> bool {
    within_range(prefix, shift, addr, am) || (shift > 12 + am && prefix == addr >> shift)
}

/// Whether IOTLB invalidation `inv` covers IOTLB entry `e` (Table 23). A page-selective
/// invalidation covers the entries whose page lies within its range; software must use an
/// address mask that covers each large page (§6.5.2.3, §6.5.3.2). Hardware without PSI, or
/// with a smaller MAMV, rejects the descriptor.
pub open spec fn iotlb_inv_covers(caps: VtdCaps, inv: IotlbInvalidation, e: IotlbCached) -> bool {
    match inv {
        IotlbInvalidation::Global => true,
        IotlbInvalidation::Domain { did } => e.did == did,
        IotlbInvalidation::Page { did, addr, am, .. } => {
            &&& caps.psi && am <= caps.mamv && e.did == did
            &&& within_range(e.prefix, e.t.size.shift(), addr, am)
        },
    }
}

/// Whether IOTLB invalidation `inv` covers paging-structure-cache entry `c` (Table 23). A
/// page-selective invalidation without the hint covers the entries that control the
/// translation of some address in its range.
pub open spec fn ss_inv_covers(caps: VtdCaps, inv: IotlbInvalidation, c: SsCached) -> bool {
    match inv {
        IotlbInvalidation::Global => true,
        IotlbInvalidation::Domain { did } => c.did == did,
        IotlbInvalidation::Page { did, addr, am, ih } => {
            &&& caps.psi && am <= caps.mamv && c.did == did && !ih
            &&& overlaps_range(c.prefix, level_shift(c.level), addr, am)
        },
    }
}

/// Whether IOTLB invalidation `inv` drains pending request `p` (§6.5.4): an untranslated
/// request with the tags of the domain-id, to an address in the range if `inv` is
/// page-selective, of a kind that the drain hints `h` make the unit drain. Draining translated
/// requests takes a device-TLB invalidation. §6.5.4 drains only requests to memory, so this holds
/// of a request to a peer destination too, which the hardware may leave pending.
pub open spec fn iotlb_inv_drains(
    caps: VtdCaps,
    inv: IotlbInvalidation,
    h: DrainHints,
    p: PendingDma,
) -> bool {
    &&& !p.req.translated
    &&& drains_kind(caps, h, p.req.kind)
    &&& match inv {
        IotlbInvalidation::Global => true,
        IotlbInvalidation::Domain { did } => p.did == did,
        IotlbInvalidation::Page { did, addr, am, .. } => {
            &&& caps.psi && am <= caps.mamv && p.did == did
            &&& within_range(p.req.addr >> 12, 12, addr, am)
        },
    }
}

/// Whether `post` can follow `pre` through IOTLB invalidation `inv`, once it completes: with
/// queued invalidation, when the next invalidation wait descriptor completes (§6.5.2.3,
/// §6.5.2.9). It invalidates the IOTLB and paging-structure-cache entries that `inv` covers,
/// and may invalidate others too.
pub open spec fn iotlb_invalidate(
    caps: VtdCaps,
    pre: VtdCache,
    post: VtdCache,
    inv: IotlbInvalidation,
) -> bool {
    &&& vtd_evicts(pre, post)
    &&& forall|e: IotlbCached| #[trigger] post.iotlb.contains(e) ==> !iotlb_inv_covers(caps, inv, e)
    &&& forall|c: SsCached| #[trigger] post.ss.contains(c) ==> !ss_inv_covers(caps, inv, c)
}

/// Whether pending requests `post` can follow `pre` through IOTLB invalidation `inv` with drain
/// hints `h`, once it completes (§6.5.4): the hardware drains, that is, commits, the requests
/// that `inv` drains, and others may commit too.
pub open spec fn iotlb_drain(
    caps: VtdCaps,
    pre: Set<PendingDma>,
    post: Set<PendingDma>,
    inv: IotlbInvalidation,
    h: DrainHints,
) -> bool {
    &&& post.subset_of(pre)
    &&& forall|p: PendingDma| #[trigger] post.contains(p) ==> !iotlb_inv_drains(caps, inv, h, p)
}

} // verus!
