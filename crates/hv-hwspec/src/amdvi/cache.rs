// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The caches of an AMD IOMMU (48882 rev 3.11, §2.2.1, §2.2.2.2, §2.4.2, and §2.4.3), for the
//! translation that `amdvi` models: device table entries, cached by DeviceID, and the page
//! translations and page directory entries of the host page tables, both cached by DomainID; what
//! the IOMMU may cache, and what a request may access through what it cached.
//!
//! As in `iotlb`, a cached entry stays until an invalidation or an eviction removes it, and the
//! IOMMU may use it instead of the tables in memory while its tag matches a request: the DeviceID
//! for a device table entry, and the DomainID of the device table entry in use for the others, so
//! that devices whose entries share a DomainID share those caches. The model allows every fill
//! that a walk of the tables, in memory or through cached entries, supports, at any time, and
//! every eviction. Since the specification lets the IOMMU cache an entry before it finds that the
//! entry causes an event (§2.1.3), a walk that faults may leave the entry at which it faults
//! cached, as a page directory entry or a page entry, its IR and IW counted; so a table entry that
//! isn't present grants nothing only if its IR and IW are clear, and leads no walk further only if
//! its Next Level is 0 too. Where a walk is one that `amdvi` leaves open, the model lets the IOMMU
//! cache anything for the address under the walk's DomainID. The specification doesn't say whether
//! a cached translation keeps the IR and IW of the device table entry that it came through or
//! takes those of the entry in use, so the model allows both. Devices' own IOTLBs, interrupt
//! remapping, and guest translation are left out.

use super::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A device table entry that the IOMMU caches for `device_id`.
pub struct DteCached {
    pub device_id: u16,
    pub dte: Dte,
}

/// A page directory entry that the IOMMU caches (§2.4.3): for DomainID `domain`, `entry`, which a
/// walk read at `level` for the addresses whose bits above `level_shift(level)` are `prefix`.
/// `perms` ANDs the permissions of the table entries walked, `entry` included, and `entry_perms`
/// holds those of the device table entry that the walk started from.
pub struct PdeCached {
    pub domain: u64,
    pub level: nat,
    pub prefix: u64,
    pub entry: u64,
    pub perms: Perms,
    pub entry_perms: Perms,
}

/// A page translation that the IOMMU caches (§2.4.3): for DomainID `domain`, translation `t` of the
/// addresses whose bits above `t.size.shift()` are `prefix`, with the permissions of the table
/// entries alone in `t.perms`, and those of the device table entry that its walk started from in
/// `entry_perms`.
pub struct TranslationCached {
    pub domain: u64,
    pub prefix: u64,
    pub t: IoTranslation,
    pub entry_perms: Perms,
}

/// The caches of an AMD IOMMU.
pub struct AmdViCache {
    pub dtes: Set<DteCached>,
    pub pdes: Set<PdeCached>,
    pub translations: Set<TranslationCached>,
}

/// Whether the IOMMU may use device table entry `d` for a request from `device_id`: the entry in
/// memory, or a cached one, which it may use until an invalidation removes it (§2.4.2).
pub open spec fn dte_may_use(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    device_id: u16,
    d: Dte,
) -> bool {
    dte(mem, regs, device_id) == Some(d) || cache.dtes.contains(DteCached { device_id, dte: d })
}

/// Whether the IOMMU may cache `c`: it's the device table entry in memory for its DeviceID.
pub open spec fn dte_may_cache(mem: PhysMem, regs: AmdViRegs, c: DteCached) -> bool {
    dte(mem, regs, c.device_id) == Some(c.dte)
}

/// Translation `t` with the permissions of its table entries ANDed with `perms`.
pub open spec fn with_perms(t: IoTranslation, perms: Perms) -> IoWalk {
    IoWalk::Translated(IoTranslation { perms: t.perms.and(perms), ..t })
}

/// Whether entry `d` turns host translation on with a depth that the walk covers: V, TV, and a
/// Mode of 1 to 5 within HATS.
pub open spec fn walks(regs: AmdViRegs, d: Dte) -> bool {
    dte_v(d) && dte_tv(d) && 1 <= dte_mode(d) <= 5 && dte_mode(d) <= regs.hats_levels
}

/// Whether the walk of `addr` that continues in the table at `table`, at `level`, with
/// permissions `perms`, reads `c.entry` at `c.level` with permissions `c.perms`, every entry that
/// it reads being a page directory entry that `io_walk_from` follows: present, without reserved
/// bits, and naming a lower level within HATS, the address bits of the levels skipped zero.
pub open spec fn walk_reaches(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: PdeCached,
) -> bool
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    let perms = perms.and(io_entry_perms(entry));
    &&& 1 <= level <= 5 && bit(entry, 0) && entry & mask(60, 52) == 0
    &&& 1 <= next < level && next as u64 <= regs.hats_levels
    &&& skipped_zero(addr, (next + 1) as nat, (level - 1) as nat)
    &&& if level == c.level {
        entry == c.entry && perms == c.perms && c.prefix == addr >> level_shift(level)
    } else {
        level > c.level && walk_reaches(mem, regs, addr, next, entry & mask(51, 12), perms, c)
    }
}

/// Whether cached page directory entry `c` is tagged with DomainID `domain` and covers `addr`.
pub open spec fn pde_usable_for(c: PdeCached, domain: u64, addr: DmaAddr) -> bool {
    c.domain == domain && c.prefix == addr >> level_shift(c.level)
}

/// The walk of `addr` resumed below cached page directory entry `c`, the device table entry's
/// permissions being `perms`: as `io_walk_from` continues after reading `c.entry`, checking again
/// that the address bits of the levels that it skips are zero.
pub open spec fn pde_resume(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    c: PdeCached,
    perms: Perms,
) -> IoWalk {
    let next = bits(c.entry, 11, 9) as nat;
    if !skipped_zero(addr, (next + 1) as nat, (c.level - 1) as nat) {
        IoWalk::Fault
    } else {
        io_walk_from(mem, regs, addr, next, c.entry & mask(51, 12), c.perms.and(perms))
    }
}

/// Whether cached translation `e` is tagged with DomainID `domain` and covers `addr`.
pub open spec fn translation_usable_for(e: TranslationCached, domain: u64, addr: DmaAddr) -> bool {
    e.domain == domain && e.prefix == addr >> e.t.size.shift()
}

/// Whether the IOMMU may find `w` for `addr` through device table entry `d` (§2.4.3): what the
/// tables in memory give, or, where `d` turns translation on, a walk resumed below a usable cached
/// page directory entry, or a usable cached translation, either with the device table entry
/// permissions that it was cached with or with those of `d`.
pub open spec fn may_walk(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    d: Dte,
    addr: DmaAddr,
    w: IoWalk,
) -> bool {
    ||| w == io_walk(mem, regs, d, addr)
    ||| walks(regs, d) && exists|c: PdeCached| #[trigger]
        cache.pdes.contains(c) && pde_usable_for(c, dte_domain(d), addr) && (w == pde_resume(
            mem,
            regs,
            addr,
            c,
            c.entry_perms,
        ) || w == pde_resume(mem, regs, addr, c, dte_perms(d)))
    ||| walks(regs, d) && exists|e: TranslationCached| #[trigger]
        cache.translations.contains(e) && translation_usable_for(e, dte_domain(d), addr) && (w
            == with_perms(e.t, e.entry_perms) || w == with_perms(e.t, dte_perms(d)))
}

/// Whether the IOMMU may find `w` for `addr` through device table entry `d`, which turns
/// translation on, with the permissions of the table entries alone, and `entry_perms` as the
/// device table entry permissions that go with it: the walk in memory from `d`'s root with `d`'s
/// permissions, or a walk resumed below a usable cached page directory entry, or a usable cached
/// translation, with the permissions that the entry was cached with or with `d`'s.
pub open spec fn may_walk_tables(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    d: Dte,
    addr: DmaAddr,
    w: IoWalk,
    entry_perms: Perms,
) -> bool {
    &&& walks(regs, d)
    &&& {
        ||| {
            &&& entry_perms == dte_perms(d) && addr >> (12 + 9 * dte_mode(d)) as u64 == 0
            &&& w == io_walk_from(
                mem,
                regs,
                addr,
                dte_mode(d) as nat,
                d.lo & mask(51, 12),
                Perms::all(),
            )
        }
        ||| exists|c: PdeCached| #[trigger]
            cache.pdes.contains(c) && pde_usable_for(c, dte_domain(d), addr) && {
                &&& entry_perms == c.entry_perms || entry_perms == dte_perms(d)
                &&& w == pde_resume(mem, regs, addr, c, Perms::all())
            }
        ||| exists|e: TranslationCached| #[trigger]
            cache.translations.contains(e) && translation_usable_for(e, dte_domain(d), addr) && {
                &&& entry_perms == e.entry_perms || entry_perms == dte_perms(d)
                &&& w == IoWalk::Translated(e.t)
            }
    }
}

/// Whether `io_walk_from` faults at `entry`, read at `level` for `addr`, rather than following it
/// or leaving the walk open: it isn't present or `level` is out of range; it's a page entry of a
/// level of 3 or less without bits 58:57, and sets a reserved bit or isn't aligned; or it's a
/// directory entry that sets a reserved bit, names a level that isn't below `level` or is beyond
/// HATS, or skips levels whose address bits aren't zero.
pub open spec fn entry_faults(regs: AmdViRegs, addr: DmaAddr, level: nat, entry: u64) -> bool {
    let next = bits(entry, 11, 9) as nat;
    let size = PageSize::from_level(level);
    ||| level == 0 || level > 5 || !bit(entry, 0)
    ||| next == 0 && level <= 3 && entry & mask(58, 57) == 0 && (entry & mask(56, 52) != 0 || (level
        > 1 && entry & mask((size.shift() - 1) as u64, 12) != 0))
    ||| next != 0 && next != 7 && (entry & mask(60, 52) != 0 || next >= level || next as u64
        > regs.hats_levels || !skipped_zero(addr, (next + 1) as nat, (level - 1) as nat))
}

/// Whether the walk of `addr` that continues in the table at `table`, at `level`, with
/// permissions `perms`, faults at the entry that it reads at `c.level`, which is `c.entry`, with
/// permissions `c.perms`, `c.entry`'s included: the entries above are directory entries that
/// `io_walk_from` follows, as for `walk_reaches`.
pub open spec fn walk_faults_at(
    mem: PhysMem,
    regs: AmdViRegs,
    addr: DmaAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: PdeCached,
) -> bool
    decreases level,
{
    let entry = mem(entry_addr(table, addr, level));
    let next = bits(entry, 11, 9) as nat;
    let perms = perms.and(io_entry_perms(entry));
    if level == c.level {
        &&& entry == c.entry && perms == c.perms && c.prefix == addr >> level_shift(level)
        &&& entry_faults(regs, addr, level, entry)
    } else {
        &&& 1 <= level <= 5 && bit(entry, 0) && entry & mask(60, 52) == 0
        &&& 1 <= next < level && next as u64 <= regs.hats_levels
        &&& skipped_zero(addr, (next + 1) as nat, (level - 1) as nat)
        &&& level > c.level && walk_faults_at(mem, regs, addr, next, entry & mask(51, 12), perms, c)
    }
}

/// Whether the walk of `addr` through entry `d`, from its root or below a usable cached page
/// directory entry, faults at the entry that `c` holds, with the permissions of the table entries
/// alone.
pub open spec fn pde_faults(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    d: Dte,
    addr: DmaAddr,
    c: PdeCached,
) -> bool {
    &&& walks(regs, d) && c.domain == dte_domain(d)
    &&& {
        ||| {
            &&& c.entry_perms == dte_perms(d)
            &&& addr >> (12 + 9 * dte_mode(d)) as u64 == 0
            &&& walk_faults_at(
                mem,
                regs,
                addr,
                dte_mode(d) as nat,
                d.lo & mask(51, 12),
                Perms::all(),
                c,
            )
        }
        ||| exists|p: PdeCached| #[trigger]
            cache.pdes.contains(p) && pde_usable_for(p, dte_domain(d), addr) && {
                let next = bits(p.entry, 11, 9) as nat;
                &&& c.entry_perms == p.entry_perms || c.entry_perms == dte_perms(d)
                &&& skipped_zero(addr, (next + 1) as nat, (p.level - 1) as nat)
                &&& walk_faults_at(mem, regs, addr, next, p.entry & mask(51, 12), p.perms, c)
            }
    }
}

/// The translation that an entry at which a walk faults, `c.entry` at `c.level`, gives if the
/// IOMMU caches it as a page entry at a level of 3 or below: its address bits for the level's page
/// size, with permissions `c.perms`. Above level 3 the page would be larger than the model's page
/// sizes, so `translation_may_cache` lets any page and size stand for it, with `c.perms`.
pub open spec fn faulting_translation(c: PdeCached) -> IoTranslation {
    let size = PageSize::from_level(c.level);
    IoTranslation { page: c.entry & mask(51, size.shift()), size, perms: c.perms }
}

/// Whether the walk of `addr` through entry `d` may be one that the model leaves open, so that the
/// IOMMU may have cached anything for it: `d` sets a bit outside the model, or its walk, in memory
/// or through cached entries, is open (`IoWalk::Open`), as with Next Level 7 or six levels.
pub open spec fn may_walk_open(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    d: Dte,
    addr: DmaAddr,
) -> bool {
    ||| dte_v(d) && dte_unmodeled(d)
    ||| dte_v(d) && dte_tv(d) && dte_mode(d) != 0 && io_walk(mem, regs, d, addr) is Open
    ||| exists|p: Perms| #[trigger] may_walk_tables(mem, regs, cache, d, addr, IoWalk::Open, p)
}

/// Whether the walk of `addr` through entry `d`, from its root or below a usable cached page
/// directory entry, reaches `c`, with the permissions of the table entries alone.
pub open spec fn pde_reaches(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    d: Dte,
    addr: DmaAddr,
    c: PdeCached,
) -> bool {
    &&& walks(regs, d) && c.domain == dte_domain(d)
    &&& {
        ||| {
            &&& c.entry_perms == dte_perms(d)
            &&& addr >> (12 + 9 * dte_mode(d)) as u64 == 0
            &&& walk_reaches(
                mem,
                regs,
                addr,
                dte_mode(d) as nat,
                d.lo & mask(51, 12),
                Perms::all(),
                c,
            )
        }
        ||| exists|p: PdeCached| #[trigger]
            cache.pdes.contains(p) && pde_usable_for(p, dte_domain(d), addr) && {
                let next = bits(p.entry, 11, 9) as nat;
                &&& c.entry_perms == p.entry_perms || c.entry_perms == dte_perms(d)
                &&& skipped_zero(addr, (next + 1) as nat, (p.level - 1) as nat)
                &&& walk_reaches(mem, regs, addr, next, p.entry & mask(51, 12), p.perms, c)
            }
    }
}

/// Whether the IOMMU may cache page directory entry `c`: the walk of some address, through an
/// entry that it may use for some device, reaches it or faults at it, since the specification lets
/// the IOMMU cache an entry before it finds that the entry causes an event (§2.1.3), or is one that
/// the model leaves open, for an entry of that walk's DomainID that covers the address. A fill may
/// happen at any time, even for entries that no translation uses.
pub open spec fn pde_may_cache(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    c: PdeCached,
) -> bool {
    ||| exists|device_id: u16, d: Dte, addr: DmaAddr| #[trigger]
        dte_may_use(mem, regs, cache, device_id, d) && #[trigger] pde_reaches(
            mem,
            regs,
            cache,
            d,
            addr,
            c,
        )
    ||| exists|device_id: u16, d: Dte, addr: DmaAddr| #[trigger]
        dte_may_use(mem, regs, cache, device_id, d) && #[trigger] pde_faults(
            mem,
            regs,
            cache,
            d,
            addr,
            c,
        )
    ||| exists|device_id: u16, d: Dte, addr: DmaAddr| #[trigger]
        dte_may_use(mem, regs, cache, device_id, d) && #[trigger] may_walk_open(
            mem,
            regs,
            cache,
            d,
            addr,
        ) && pde_usable_for(c, dte_domain(d), addr)
}

/// Whether cached translation `small` may stand for translation `t` of `addr`: it's `t`, or the
/// part of it that maps a smaller page containing `addr`, with the same permissions. The
/// specification lets an implementation cache a larger page as 4-KByte pieces (§2.2.3's
/// implementation note; §2.1.4.11 gives nested translation the smaller page's size); the model
/// allows pieces of every smaller size, which is the strict side for the other sizes.
pub open spec fn fractures(t: IoTranslation, addr: DmaAddr, small: IoTranslation) -> bool {
    &&& small.size.shift() <= t.size.shift() && small.perms == t.perms
    &&& small.page == (t.page | t.size.offset(addr)) & mask(63, small.size.shift())
}

/// Whether the IOMMU may cache translation `e`: through an entry that it may use for some device,
/// what `may_walk_tables` finds for some address in `e`'s page is a translation that `e.t` may
/// stand for, and `e` carries that entry's DomainID and the device table entry permissions that go
/// with the translation; or the walk of some address in `e`'s page faults at an entry that `e.t`
/// may stand for as a page entry, with that entry's permissions (`faulting_translation`,
/// §2.1.3); or that walk is one that the model leaves open, and `e` carries that entry's DomainID.
/// A fill may happen at any time.
pub open spec fn translation_may_cache(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    e: TranslationCached,
) -> bool {
    ||| exists|device_id: u16, d: Dte, addr: DmaAddr, t: IoTranslation| #[trigger]
        dte_may_use(mem, regs, cache, device_id, d) && #[trigger] may_walk_tables(
            mem,
            regs,
            cache,
            d,
            addr,
            IoWalk::Translated(t),
            e.entry_perms,
        ) && {
            &&& e.domain == dte_domain(d) && e.prefix == addr >> e.t.size.shift()
            &&& fractures(t, addr, e.t)
        }
    ||| exists|device_id: u16, d: Dte, addr: DmaAddr, c: PdeCached| #[trigger]
        dte_may_use(mem, regs, cache, device_id, d) && #[trigger] pde_faults(
            mem,
            regs,
            cache,
            d,
            addr,
            c,
        ) && {
            &&& e.domain == dte_domain(d) && e.entry_perms == c.entry_perms
            &&& e.prefix == addr >> e.t.size.shift() && e.t.perms == c.perms
            &&& c.level <= 3 ==> fractures(faulting_translation(c), addr, e.t)
        }
    ||| exists|device_id: u16, d: Dte, addr: DmaAddr| #[trigger]
        dte_may_use(mem, regs, cache, device_id, d) && #[trigger] may_walk_open(
            mem,
            regs,
            cache,
            d,
            addr,
        ) && e.domain == dte_domain(d) && e.prefix == addr >> e.t.size.shift()
}

/// Whether outcome `o` may access the frame that contains `pa`: an access of it, or an outcome
/// that the model leaves open.
pub open spec fn may_access_frame(o: Option<AmdDmaOutcome>, pa: PhysAddr) -> bool {
    ||| o is None
    ||| o matches Some(AmdDmaOutcome::Access(x)) && frame_number(x) == frame_number(pa)
}

/// Whether request `req` may access the frame that contains `pa`, under DomainID `domain`, when
/// the IOMMU has caches `cache`: through a device table entry that it may use for the device,
/// with that entry's DomainID, and what it may find for the address.
pub open spec fn dma_may_access(
    mem: PhysMem,
    regs: AmdViRegs,
    cache: AmdViCache,
    req: AmdDmaRequest,
    domain: u64,
    pa: PhysAddr,
) -> bool {
    exists|d: Dte, w: IoWalk| #[trigger]
        dte_may_use(mem, regs, cache, req.device_id, d) && #[trigger] may_walk(
            mem,
            regs,
            cache,
            d,
            req.addr,
            w,
        ) && domain == dte_domain(d) && may_access_frame(outcome_with(regs, d, req, w), pa)
}

/// Whether `post` is `pre` with one entry added that the IOMMU may cache; it may do so at any
/// time, and after an invalidation completes, from the tables as they are then (§2.4.2, §2.4.8).
pub open spec fn amdvi_fill(
    mem: PhysMem,
    regs: AmdViRegs,
    pre: AmdViCache,
    post: AmdViCache,
) -> bool {
    ||| exists|c: DteCached| #[trigger]
        dte_may_cache(mem, regs, c) && post == AmdViCache { dtes: pre.dtes.insert(c), ..pre }
    ||| exists|c: PdeCached| #[trigger]
        pde_may_cache(mem, regs, pre, c) && post == AmdViCache { pdes: pre.pdes.insert(c), ..pre }
    ||| exists|e: TranslationCached| #[trigger]
        translation_may_cache(mem, regs, pre, e) && post == AmdViCache {
            translations: pre.translations.insert(e),
            ..pre
        }
}

/// Whether `post` keeps only entries that `pre` caches: the IOMMU may evict any entry at any time.
pub open spec fn amdvi_evicts(pre: AmdViCache, post: AmdViCache) -> bool {
    &&& post.dtes.subset_of(pre.dtes)
    &&& post.pdes.subset_of(pre.pdes)
    &&& post.translations.subset_of(pre.translations)
}

} // verus!
