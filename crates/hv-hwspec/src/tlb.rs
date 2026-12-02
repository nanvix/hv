// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Cached translation information: the mappings that a logical processor may cache, which ones
//! it may use, and how invalidation removes them (SDM Vol. 3C §31.4; Vol. 3A §5.10).
//!
//! A cached mapping stays *cached* until an invalidation or an eviction removes it, but it is
//! *usable* only while the processor's current tags match it: the EPTRTA for guest-physical
//! mappings, and the VPID and EPTRTA for combined mappings. The model allows every fill and
//! eviction that the architecture permits, so a property proven against it holds whatever the
//! processor caches.

use crate::addr::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::ept::*;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A guest-physical mapping (§31.4.1): the state of a walk of the EPT paging structures tagged
/// `eptrta`, after it read `entry` at `level` for the guest-physical addresses whose bits above
/// `level_shift(level)` are `prefix`. A leaf makes it a guest-physical translation, which a TLB
/// holds; otherwise it's a guest-physical paging-structure-cache entry (§5.10.3).
pub struct GuestPhysCached {
    pub eptrta: PhysAddr,
    pub level: nat,
    pub prefix: u64,
    /// The cached entry, which was present and properly configured when it was cached.
    pub entry: u64,
    /// The permissions of the entries walked, including `entry`, ANDed.
    pub perms: Perms,
}

/// Whether cached mapping `c` is tagged with the EPTRTA of `eptp` and covers `gpa`, so that a
/// processor running with `eptp` may use it to translate `gpa`.
pub open spec fn usable_for(c: GuestPhysCached, eptp: u64, gpa: GuestPhysAddr) -> bool {
    c.eptrta == eptrta(eptp) && c.prefix == gpa >> level_shift(c.level)
}

/// The outcome of translating `gpa` from cached mapping `c`: a cached translation, or a walk
/// that resumes below the cached paging-structure entry and reads memory from there on
/// (§5.10.3.2).
pub open spec fn resume_from(
    mem: PhysMem,
    caps: EptCaps,
    c: GuestPhysCached,
    gpa: GuestPhysAddr,
) -> EptResult {
    if ept_is_leaf(c.entry, c.level) {
        EptResult::Translated(ept_leaf_translation(c.entry, c.level, c.perms))
    } else {
        ept_walk_from(mem, caps, gpa, (c.level - 1) as nat, c.entry & mask(51, 12), c.perms)
    }
}

/// Whether a processor running with `eptp` and caching `cache` may translate `gpa` with outcome
/// `r`: by walking the EPT paging structures in memory, or from any usable cached mapping, which
/// it may use instead of the entries in memory (§5.10.2.3, §31.4.2).
pub open spec fn ept_may_translate(
    mem: PhysMem,
    caps: EptCaps,
    cache: Set<GuestPhysCached>,
    eptp: u64,
    gpa: GuestPhysAddr,
    r: EptResult,
) -> bool {
    ||| r == ept_walk(mem, caps, eptp, gpa)
    ||| exists|c: GuestPhysCached| #[trigger]
        cache.contains(c) && usable_for(c, eptp, gpa) && r == resume_from(mem, caps, c, gpa)
}

/// Whether the walk for `gpa` that continues in the table at `table`, at `level`, with
/// permissions `perms`, reads `c.entry` at `c.level` with permissions `c.perms`, every entry on
/// the way being present and properly configured.
pub open spec fn ept_walk_reaches(
    mem: PhysMem,
    caps: EptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: GuestPhysCached,
) -> bool
    decreases level,
{
    let entry = mem(entry_addr(table, gpa, level));
    let perms = perms.and(ept_entry_perms(entry));
    let next = entry & mask(51, 12);
    &&& level > 0 && ept_present(entry) && !ept_misconfigured(caps, entry, level)
    &&& if level == c.level {
        entry == c.entry && perms == c.perms && c.prefix == gpa >> level_shift(level)
    } else {
        level > c.level && !ept_is_leaf(entry, level) && ept_walk_reaches(
            mem,
            caps,
            gpa,
            (level - 1) as nat,
            next,
            perms,
            c,
        )
    }
}

/// Whether a processor running with `eptp` and caching `cache` may cache `c` (§31.4.2): for some
/// guest-physical address, a walk from the EPT root, or from a usable cached paging-structure
/// entry, reaches `c`. Entries that aren't present or are misconfigured are never cached, and a
/// fill may happen at any time, even for addresses that no access uses (§5.10.2.3).
pub open spec fn ept_may_cache(
    mem: PhysMem,
    caps: EptCaps,
    cache: Set<GuestPhysCached>,
    eptp: u64,
    c: GuestPhysCached,
) -> bool {
    let levels = ept_levels(eptp);
    &&& c.eptrta == eptrta(eptp)
    &&& exists|gpa: GuestPhysAddr|
        {
            ||| (levels == 5 || gpa & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
                mem,
                caps,
                gpa,
                levels,
                eptp,
                Perms::all(),
                c,
            )
            ||| exists|d: GuestPhysCached| #[trigger]
                cache.contains(d) && usable_for(d, eptp, gpa) && !ept_is_leaf(d.entry, d.level)
                    && ept_walk_reaches(
                    mem,
                    caps,
                    gpa,
                    (d.level - 1) as nat,
                    d.entry & mask(51, 12),
                    d.perms,
                    c,
                )
        }
}

} // verus!
