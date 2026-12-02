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

} // verus!
