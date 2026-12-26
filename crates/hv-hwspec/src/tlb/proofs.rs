// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about cached translation information, and about where a guest's writes land.

use vstd::prelude::*;

use super::*;

verus! {

/// Addresses that agree in the bits that select entries at level `lo` and above agree in those
/// at every higher level.
pub proof fn lemma_prefix_above(x: u64, y: u64, lo: nat, hi: nat)
    requires
        1 <= lo <= hi <= 5,
        x >> level_shift(lo) == y >> level_shift(lo),
    ensures
        x >> level_shift(hi) == y >> level_shift(hi),
    decreases hi - lo,
{
    if lo < hi {
        if lo == 1 {
            assert(x >> 21u64 == y >> 21u64) by (bit_vector)
                requires
                    x >> 12u64 == y >> 12u64,
            ;
        } else if lo == 2 {
            assert(x >> 30u64 == y >> 30u64) by (bit_vector)
                requires
                    x >> 21u64 == y >> 21u64,
            ;
        } else if lo == 3 {
            assert(x >> 39u64 == y >> 39u64) by (bit_vector)
                requires
                    x >> 30u64 == y >> 30u64,
            ;
        } else {
            assert(x >> 48u64 == y >> 48u64) by (bit_vector)
                requires
                    x >> 39u64 == y >> 39u64,
            ;
        }
        lemma_prefix_above(x, y, (lo + 1) as nat, hi);
    }
}

/// A walk that reaches cached mapping `c` starts at or above `c`'s level, and `c` covers the
/// address it translates.
pub proof fn lemma_reaches(
    mem: PhysMem,
    caps: EptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: GuestPhysCached,
)
    requires
        ept_walk_reaches(mem, caps, gpa, level, table, perms, c),
    ensures
        1 <= c.level <= level,
        c.prefix == gpa >> level_shift(c.level),
    decreases level,
{
    if level > c.level {
        let entry = mem(entry_addr(table, gpa, level));
        let next = entry & mask(51, 12);
        lemma_reaches(
            mem,
            caps,
            gpa,
            (level - 1) as nat,
            next,
            perms.and(ept_entry_perms(entry)),
            c,
        );
    }
}

/// A walk that reached cached mapping `c` for one address continues, for any other address
/// that `c` covers, exactly as resuming from `c` does.
pub proof fn lemma_walk_through_cached(
    mem: PhysMem,
    caps: EptCaps,
    seen: GuestPhysAddr,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: GuestPhysCached,
)
    requires
        ept_walk_reaches(mem, caps, seen, level, table, perms, c),
        level <= 5,
        c.level >= 1 ==> c.prefix == gpa >> level_shift(c.level),
    ensures
        ept_walk_from(mem, caps, gpa, level, table, perms) == resume_from(mem, caps, c, gpa),
    decreases level,
{
    lemma_reaches(mem, caps, seen, level, table, perms, c);
    lemma_prefix_above(seen, gpa, c.level, level);
    assert(entry_addr(table, gpa, level) == entry_addr(table, seen, level));
    if level > c.level {
        let entry = mem(entry_addr(table, seen, level));
        let next = entry & mask(51, 12);
        let perms = perms.and(ept_entry_perms(entry));
        lemma_walk_through_cached(mem, caps, seen, gpa, (level - 1) as nat, next, perms, c);
    }
}

/// A cached mapping that a walk from the EPT root reaches in the current memory, that is, one
/// that isn't stale, translates every address it covers as a walk of memory does.
pub proof fn lemma_fresh_cached_mapping(
    mem: PhysMem,
    caps: EptCaps,
    eptp: u64,
    seen: GuestPhysAddr,
    gpa: GuestPhysAddr,
    c: GuestPhysCached,
)
    requires
        ept_levels(eptp) == 4 || ept_levels(eptp) == 5,
        ept_levels(eptp) == 5 || seen & mask(51, 48) == 0,
        ept_walk_reaches(mem, caps, seen, ept_levels(eptp), eptp, Perms::all(), c),
        usable_for(c, eptp, gpa),
    ensures
        resume_from(mem, caps, c, gpa) == ept_walk(mem, caps, eptp, gpa),
{
    let levels = ept_levels(eptp);
    lemma_reaches(mem, caps, seen, levels, eptp, Perms::all(), c);
    if levels == 4 {
        lemma_prefix_above(seen, gpa, c.level, 4);
        assert(mask(51, 48) == (u64::MAX >> 12u64) & (u64::MAX << 48u64));
        assert(gpa & ((u64::MAX >> 12u64) & (u64::MAX << 48u64)) == 0) by (bit_vector)
            requires
                seen >> 39u64 == gpa >> 39u64,
                seen & ((u64::MAX >> 12u64) & (u64::MAX << 48u64)) == 0,
        ;
    }
    lemma_walk_through_cached(mem, caps, seen, gpa, levels, eptp, Perms::all(), c);
}

/// After INVEPT for `eptp`, a processor that runs with the same EPTRTA translates a
/// guest-physical address only by walking memory, until it caches mappings again.
pub proof fn lemma_invept_leaves_walks(
    mem: PhysMem,
    caps: EptCaps,
    pre: TlbState,
    post: TlbState,
    kind: InveptType,
    eptp: u64,
    ctx: TlbContext,
    gpa: GuestPhysAddr,
    r: EptResult,
)
    requires
        invept(pre, post, kind, eptp),
        eptrta(ctx.eptp) == eptrta(eptp),
        ept_may_translate(mem, caps, post.guest_phys, ctx.eptp, gpa, r),
    ensures
        r == ept_walk(mem, caps, ctx.eptp, gpa),
{
    if r != ept_walk(mem, caps, ctx.eptp, gpa) {
        let c = choose|c: GuestPhysCached| #[trigger]
            post.guest_phys.contains(c) && usable_for(c, ctx.eptp, gpa) && r == resume_from(
                mem,
                caps,
                c,
                gpa,
            );
        assert(post.guest_phys.contains(c));
    }
}

/// Whether walking memory translates `gpa` to the frame that contains `pa`, with permissions that
/// allow `access`.
pub open spec fn walk_reaches_frame(
    mem: PhysMem,
    caps: EptCaps,
    eptp: u64,
    gpa: GuestPhysAddr,
    pa: PhysAddr,
    access: AccessKind,
) -> bool {
    match ept_walk(mem, caps, eptp, gpa) {
        EptResult::Translated(t) => t.perms.allows(access) && frame_number(ept_phys_addr(t, gpa))
            == frame_number(pa),
        _ => false,
    }
}

/// After INVEPT for `eptp`, an access by a processor that runs with the same EPTRTA reaches only
/// frames that a walk of memory translates to, with the walk's permissions: no stale mapping is
/// usable, however many stay cached under other tags.
pub proof fn lemma_invept_access_is_fresh(
    mem: PhysMem,
    caps: EptCaps,
    pre: TlbState,
    post: TlbState,
    kind: InveptType,
    eptp: u64,
    ctx: TlbContext,
    pa: PhysAddr,
    access: AccessKind,
)
    requires
        invept(pre, post, kind, eptp),
        eptrta(ctx.eptp) == eptrta(eptp),
        may_access(mem, caps, post, ctx, pa, access),
    ensures
        exists|gpa: GuestPhysAddr| #[trigger]
            walk_reaches_frame(mem, caps, ctx.eptp, gpa, pa, access),
{
    if exists|c: CombinedCached| #[trigger]
        post.combined.contains(c) && combined_usable(c, ctx) && c.perms.allows(access)
            && frame_number(c.frame) == frame_number(pa) {
        let c = choose|c: CombinedCached| #[trigger]
            post.combined.contains(c) && combined_usable(c, ctx) && c.perms.allows(access)
                && frame_number(c.frame) == frame_number(pa);
        assert(post.combined.contains(c));
    } else {
        let (gpa, t) = choose|gpa: GuestPhysAddr, t: EptTranslation| #[trigger]
            ept_may_translate(mem, caps, post.guest_phys, ctx.eptp, gpa, EptResult::Translated(t))
                && t.perms.allows(access) && frame_number(ept_phys_addr(t, gpa)) == frame_number(
                pa,
            );
        lemma_invept_leaves_walks(
            mem,
            caps,
            pre,
            post,
            kind,
            eptp,
            ctx,
            gpa,
            EptResult::Translated(t),
        );
        assert(walk_reaches_frame(mem, caps, ctx.eptp, gpa, pa, access));
    }
}

/// Whether `tlb` caches no mapping tagged with EPTRTA `rta`: no guest-physical mapping, and no
/// combined mapping for any VPID. A processor may then cache mappings with `rta` only by
/// walking the paging structures that `rta` locates.
pub open spec fn eptrta_clean(tlb: TlbState, rta: PhysAddr) -> bool {
    &&& forall|c: GuestPhysCached| #[trigger] tlb.guest_phys.contains(c) ==> c.eptrta != rta
    &&& forall|c: CombinedCached| #[trigger] tlb.combined.contains(c) ==> c.eptrta != rta
}

/// Whether `tlb` caches no combined mapping tagged with VPID `vpid`, for any EPTRTA.
pub open spec fn vpid_clean(tlb: TlbState, vpid: u16) -> bool {
    forall|c: CombinedCached| #[trigger] tlb.combined.contains(c) ==> c.vpid != vpid
}

/// INVEPT cleans the EPTRTA of `eptp`, and the all-context type cleans every EPTRTA.
pub proof fn lemma_invept_cleans(
    pre: TlbState,
    post: TlbState,
    kind: InveptType,
    eptp: u64,
    rta: PhysAddr,
)
    requires
        invept(pre, post, kind, eptp),
        kind is AllContext || rta == eptrta(eptp),
    ensures
        eptrta_clean(post, rta),
{
}

/// INVVPID of the single-context type cleans `vpid`, and the all-context type every VPID but
/// 0000H.
pub proof fn lemma_invvpid_cleans(
    pre: TlbState,
    post: TlbState,
    kind: InvvpidType,
    vpid: u16,
    la: LinearAddr,
    v: u16,
)
    requires
        invvpid(pre, post, kind, vpid, la),
        (kind is SingleContext && v == vpid) || (kind is AllContext && v != 0),
    ensures
        vpid_clean(post, v),
{
}

/// With "enable VPID" 0, a VM entry or a VM exit cleans VPID 0000H.
pub proof fn lemma_vmx_transition_cleans(pre: TlbState, post: TlbState)
    requires
        vmx_transition(pre, post, false),
    ensures
        vpid_clean(post, 0),
{
}

/// A processor caches mappings only with its current tags, so filling its cache keeps every
/// other tag clean.
pub proof fn lemma_fill_keeps_clean(
    mem: PhysMem,
    caps: EptCaps,
    ctx: TlbContext,
    pre: TlbState,
    post: TlbState,
    rta: PhysAddr,
    vpid: u16,
)
    requires
        tlb_fill(mem, caps, ctx, pre, post),
    ensures
        eptrta_clean(pre, rta) && rta != eptrta(ctx.eptp) ==> eptrta_clean(post, rta),
        vpid_clean(pre, vpid) && vpid != ctx.vpid ==> vpid_clean(post, vpid),
{
    if exists|c: GuestPhysCached| #[trigger]
        ept_may_cache(mem, caps, pre.guest_phys, ctx.eptp, c) && post == (TlbState {
            guest_phys: pre.guest_phys.insert(c),
            ..pre
        }) {
        let c = choose|c: GuestPhysCached| #[trigger]
            ept_may_cache(mem, caps, pre.guest_phys, ctx.eptp, c) && post == TlbState {
                guest_phys: pre.guest_phys.insert(c),
                ..pre
            };
        assert(c.eptrta == eptrta(ctx.eptp));
    } else {
        let c = choose|c: CombinedCached| #[trigger]
            combined_may_cache(mem, caps, pre, ctx, c) && post == TlbState {
                combined: pre.combined.insert(c),
                ..pre
            };
        assert(combined_usable(c, ctx));
    }
}

/// Evictions and invalidations only remove mappings, so they keep clean tags clean.
pub proof fn lemma_eviction_keeps_clean(pre: TlbState, post: TlbState, rta: PhysAddr, vpid: u16)
    requires
        tlb_evicts(pre, post),
    ensures
        eptrta_clean(pre, rta) ==> eptrta_clean(post, rta),
        vpid_clean(pre, vpid) ==> vpid_clean(post, vpid),
{
    assert(forall|c: GuestPhysCached| #[trigger]
        post.guest_phys.contains(c) ==> pre.guest_phys.contains(c));
    assert(forall|c: CombinedCached| #[trigger]
        post.combined.contains(c) ==> pre.combined.contains(c));
}

/// Whether every combined mapping that `tlb` caches is tagged with a nonzero VPID in `vpids`, as
/// for the VP tags under which hv-virt's `Processor::linear` says a processor may cache
/// guest-linear translations. With "enable VPID" 1, a VM entry needs a nonzero VPID (§29.2.1.1).
pub open spec fn vpids_within(tlb: TlbState, vpids: Set<u64>) -> bool {
    forall|c: CombinedCached| #[trigger]
        tlb.combined.contains(c) ==> c.vpid != 0 && vpids.contains(c.vpid as u64)
}

/// A processor that runs with a nonzero VPID caches combined mappings only under it, so filling
/// its cache adds at most that VPID.
pub proof fn lemma_fill_keeps_within(
    mem: PhysMem,
    caps: EptCaps,
    ctx: TlbContext,
    pre: TlbState,
    post: TlbState,
    vpids: Set<u64>,
)
    requires
        tlb_fill(mem, caps, ctx, pre, post),
        vpids_within(pre, vpids),
        ctx.vpid != 0,
    ensures
        vpids_within(post, vpids.insert(ctx.vpid as u64)),
{
    if !exists|c: GuestPhysCached| #[trigger]
        ept_may_cache(mem, caps, pre.guest_phys, ctx.eptp, c) && post == (TlbState {
            guest_phys: pre.guest_phys.insert(c),
            ..pre
        }) {
        let c = choose|c: CombinedCached| #[trigger]
            combined_may_cache(mem, caps, pre, ctx, c) && post == TlbState {
                combined: pre.combined.insert(c),
                ..pre
            };
        assert(combined_usable(c, ctx));
    }
}

/// Evictions and invalidations only remove mappings, so they keep the VPIDs within what they were:
/// INVEPT's single-context type, and VM entries and exits, included.
pub proof fn lemma_eviction_keeps_within(pre: TlbState, post: TlbState, vpids: Set<u64>)
    requires
        tlb_evicts(pre, post),
        vpids_within(pre, vpids),
    ensures
        vpids_within(post, vpids),
{
    assert(forall|c: CombinedCached| #[trigger]
        post.combined.contains(c) ==> pre.combined.contains(c));
}

/// INVVPID of the single-context type drops its VPID, and the all-context type every nonzero one,
/// so either drops `t` if it names it.
pub proof fn lemma_invvpid_drops_within(
    pre: TlbState,
    post: TlbState,
    kind: InvvpidType,
    vpid: u16,
    la: LinearAddr,
    vpids: Set<u64>,
    t: u64,
)
    requires
        vpids_within(pre, vpids),
        invvpid(pre, post, kind, vpid, la),
        kind is AllContext || (kind is SingleContext && t == vpid as u64),
    ensures
        vpids_within(post, vpids.remove(t)),
{
    lemma_eviction_keeps_within(pre, post, vpids);
}

/// INVEPT of the all-context type leaves no combined mapping, under any VPID.
pub proof fn lemma_invept_all_drops_within(pre: TlbState, post: TlbState, eptp: u64)
    requires
        invept(pre, post, InveptType::AllContext, eptp),
    ensures
        vpids_within(post, Set::empty()),
{
}

/// Whether a walk from the EPT root that `eptp` locates reaches cached mapping `c`, for some
/// guest-physical address that `eptp` can translate.
pub open spec fn root_reaches(mem: PhysMem, caps: EptCaps, eptp: u64, c: GuestPhysCached) -> bool {
    exists|gpa: GuestPhysAddr|
        (ept_levels(eptp) == 5 || gpa & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
            mem,
            caps,
            gpa,
            ept_levels(eptp),
            eptp,
            Perms::all(),
            c,
        )
}

/// Whether combined mapping `c` reaches a frame that a walk of memory translates some
/// guest-physical address to, with at most the walk's permissions.
pub open spec fn walk_covers(mem: PhysMem, caps: EptCaps, eptp: u64, c: CombinedCached) -> bool {
    exists|gpa: GuestPhysAddr|
        #![trigger ept_walk(mem, caps, eptp, gpa)]
        match ept_walk(mem, caps, eptp, gpa) {
            EptResult::Translated(t) => frame_number(c.frame) == frame_number(ept_phys_addr(t, gpa))
                && c.perms.within(t.perms),
            _ => false,
        }
}

/// Whether every mapping that `tlb` caches with the EPTRTA of `eptp` agrees with the EPT paging
/// structures in `mem`: a walk from the root reaches each guest-physical mapping, and a walk
/// covers each combined mapping. Mappings with other tags are unconstrained, and unusable until
/// the processor runs with their tags.
pub open spec fn tlb_fresh(mem: PhysMem, caps: EptCaps, tlb: TlbState, eptp: u64) -> bool {
    &&& forall|c: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(c) && c.eptrta == eptrta(eptp) ==> root_reaches(mem, caps, eptp, c)
    &&& forall|c: CombinedCached| #[trigger]
        tlb.combined.contains(c) && c.eptrta == eptrta(eptp) ==> walk_covers(mem, caps, eptp, c)
}

/// A clean tag is fresh in any memory.
pub proof fn lemma_clean_is_fresh(mem: PhysMem, caps: EptCaps, tlb: TlbState, eptp: u64)
    requires
        eptrta_clean(tlb, eptrta(eptp)),
    ensures
        tlb_fresh(mem, caps, tlb, eptp),
{
}

/// A walk for `gpa` that agrees with a walk for `seen` in the entries down to `d`, which a walk
/// for `seen` reaches, reaches whatever the walk for `gpa` reaches below `d`.
proof fn lemma_reaches_through(
    mem: PhysMem,
    caps: EptCaps,
    seen: GuestPhysAddr,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    d: GuestPhysCached,
    c: GuestPhysCached,
)
    requires
        ept_walk_reaches(mem, caps, seen, level, table, perms, d),
        level <= 5,
        d.prefix == gpa >> level_shift(d.level),
        !ept_is_leaf(d.entry, d.level),
        ept_walk_reaches(mem, caps, gpa, (d.level - 1) as nat, d.entry & mask(51, 12), d.perms, c),
    ensures
        ept_walk_reaches(mem, caps, gpa, level, table, perms, c),
    decreases level,
{
    lemma_reaches(mem, caps, seen, level, table, perms, d);
    lemma_reaches(mem, caps, gpa, (d.level - 1) as nat, d.entry & mask(51, 12), d.perms, c);
    lemma_prefix_above(seen, gpa, d.level, level);
    assert(entry_addr(table, gpa, level) == entry_addr(table, seen, level));
    if level > d.level {
        let entry = mem(entry_addr(table, seen, level));
        let next = entry & mask(51, 12);
        let perms = perms.and(ept_entry_perms(entry));
        lemma_reaches_through(mem, caps, seen, gpa, (level - 1) as nat, next, perms, d, c);
    }
}

/// With a fresh cache, every translation that a processor running with `eptp` may use is the
/// walk's.
pub proof fn lemma_fresh_translation(
    mem: PhysMem,
    caps: EptCaps,
    tlb: TlbState,
    eptp: u64,
    gpa: GuestPhysAddr,
    r: EptResult,
)
    requires
        ept_levels(eptp) == 4 || ept_levels(eptp) == 5,
        tlb_fresh(mem, caps, tlb, eptp),
        ept_may_translate(mem, caps, tlb.guest_phys, eptp, gpa, r),
    ensures
        r == ept_walk(mem, caps, eptp, gpa),
{
    if r != ept_walk(mem, caps, eptp, gpa) {
        let d = choose|d: GuestPhysCached| #[trigger]
            tlb.guest_phys.contains(d) && usable_for(d, eptp, gpa) && r == resume_from(
                mem,
                caps,
                d,
                gpa,
            );
        assert(root_reaches(mem, caps, eptp, d));
        let seen = choose|seen: GuestPhysAddr|
            (ept_levels(eptp) == 5 || seen & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
                mem,
                caps,
                seen,
                ept_levels(eptp),
                eptp,
                Perms::all(),
                d,
            );
        lemma_fresh_cached_mapping(mem, caps, eptp, seen, gpa, d);
    }
}

/// With a fresh cache, a processor running with `eptp` may cache only guest-physical mappings
/// that a walk from the root reaches.
proof fn lemma_fresh_fill_reaches(
    mem: PhysMem,
    caps: EptCaps,
    tlb: TlbState,
    eptp: u64,
    c: GuestPhysCached,
)
    requires
        ept_levels(eptp) == 4 || ept_levels(eptp) == 5,
        tlb_fresh(mem, caps, tlb, eptp),
        ept_may_cache(mem, caps, tlb.guest_phys, eptp, c),
    ensures
        root_reaches(mem, caps, eptp, c),
{
    let levels = ept_levels(eptp);
    if !exists|gpa: GuestPhysAddr|
        (levels == 5 || gpa & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
            mem,
            caps,
            gpa,
            levels,
            eptp,
            Perms::all(),
            c,
        ) {
        // The fill resumed a walk below a cached entry `d`.
        let (gpa, d) = choose|gpa: GuestPhysAddr, d: GuestPhysCached|
            #![trigger tlb.guest_phys.contains(d), usable_for(d, eptp, gpa)]
            tlb.guest_phys.contains(d) && usable_for(d, eptp, gpa) && !ept_is_leaf(d.entry, d.level)
                && ept_walk_reaches(
                mem,
                caps,
                gpa,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
                c,
            );
        assert(root_reaches(mem, caps, eptp, d));
        let seen = choose|seen: GuestPhysAddr|
            (levels == 5 || seen & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
                mem,
                caps,
                seen,
                levels,
                eptp,
                Perms::all(),
                d,
            );
        lemma_reaches_through(mem, caps, seen, gpa, levels, eptp, Perms::all(), d, c);
        lemma_reaches(mem, caps, seen, levels, eptp, Perms::all(), d);
        if levels == 4 {
            lemma_prefix_above(seen, gpa, d.level, 4);
            assert(mask(51, 48) == (u64::MAX >> 12u64) & (u64::MAX << 48u64));
            assert(gpa & ((u64::MAX >> 12u64) & (u64::MAX << 48u64)) == 0) by (bit_vector)
                requires
                    seen >> 39u64 == gpa >> 39u64,
                    seen & ((u64::MAX >> 12u64) & (u64::MAX << 48u64)) == 0,
            ;
        }
    }
}

/// A fill by a processor running with `ctx` keeps the cache fresh for `eptp`, unless the
/// processor runs with the same EPTRTA but another EPT pointer: it caches mappings that walks of
/// memory, or walks resumed below fresh cached mappings, reach.
pub proof fn lemma_fill_keeps_fresh(
    mem: PhysMem,
    caps: EptCaps,
    ctx: TlbContext,
    pre: TlbState,
    post: TlbState,
    eptp: u64,
)
    requires
        ept_levels(eptp) == 4 || ept_levels(eptp) == 5,
        ctx.eptp == eptp || eptrta(ctx.eptp) != eptrta(eptp),
        tlb_fresh(mem, caps, pre, eptp),
        tlb_fill(mem, caps, ctx, pre, post),
    ensures
        tlb_fresh(mem, caps, post, eptp),
{
    if exists|c: GuestPhysCached| #[trigger]
        ept_may_cache(mem, caps, pre.guest_phys, ctx.eptp, c) && post == (TlbState {
            guest_phys: pre.guest_phys.insert(c),
            ..pre
        }) {
        let c = choose|c: GuestPhysCached| #[trigger]
            ept_may_cache(mem, caps, pre.guest_phys, ctx.eptp, c) && post == TlbState {
                guest_phys: pre.guest_phys.insert(c),
                ..pre
            };
        if c.eptrta == eptrta(eptp) {
            lemma_fresh_fill_reaches(mem, caps, pre, eptp, c);
        }
        assert forall|e: GuestPhysCached| #[trigger]
            post.guest_phys.contains(e) && e.eptrta == eptrta(eptp) implies root_reaches(
            mem,
            caps,
            eptp,
            e,
        ) by {
            if e != c {
                assert(pre.guest_phys.contains(e));
            }
        }
    } else {
        let c = choose|c: CombinedCached| #[trigger]
            combined_may_cache(mem, caps, pre, ctx, c) && post == TlbState {
                combined: pre.combined.insert(c),
                ..pre
            };
        if c.eptrta == eptrta(eptp) {
            let (gpa, t) = choose|gpa: GuestPhysAddr, t: EptTranslation| #[trigger]
                ept_may_translate(
                    mem,
                    caps,
                    pre.guest_phys,
                    ctx.eptp,
                    gpa,
                    EptResult::Translated(t),
                ) && frame_number(c.frame) == frame_number(ept_phys_addr(t, gpa)) && c.perms.within(
                    t.perms,
                );
            lemma_fresh_translation(mem, caps, pre, eptp, gpa, EptResult::Translated(t));
            assert(ept_walk(mem, caps, eptp, gpa) == EptResult::Translated(t));
        }
        assert forall|e: CombinedCached| #[trigger]
            post.combined.contains(e) && e.eptrta == eptrta(eptp) implies walk_covers(
            mem,
            caps,
            eptp,
            e,
        ) by {
            if e != c {
                assert(pre.combined.contains(e));
            }
        }
    }
}

/// Evictions and invalidations only remove mappings, so they keep the cache fresh.
pub proof fn lemma_eviction_keeps_fresh(
    mem: PhysMem,
    caps: EptCaps,
    pre: TlbState,
    post: TlbState,
    eptp: u64,
)
    requires
        tlb_evicts(pre, post),
        tlb_fresh(mem, caps, pre, eptp),
    ensures
        tlb_fresh(mem, caps, post, eptp),
{
    assert(forall|c: GuestPhysCached| #[trigger]
        post.guest_phys.contains(c) ==> pre.guest_phys.contains(c));
    assert(forall|c: CombinedCached| #[trigger]
        post.combined.contains(c) ==> pre.combined.contains(c));
}

/// With a fresh cache, an access by a processor in context `ctx` reaches only frames that a walk
/// of memory translates to, with the walk's permissions: none of the stale mappings it may
/// still cache under other tags is usable.
pub proof fn lemma_fresh_access(
    mem: PhysMem,
    caps: EptCaps,
    tlb: TlbState,
    ctx: TlbContext,
    pa: PhysAddr,
    access: AccessKind,
)
    requires
        ept_levels(ctx.eptp) == 4 || ept_levels(ctx.eptp) == 5,
        tlb_fresh(mem, caps, tlb, ctx.eptp),
        may_access(mem, caps, tlb, ctx, pa, access),
    ensures
        exists|gpa: GuestPhysAddr| #[trigger]
            walk_reaches_frame(mem, caps, ctx.eptp, gpa, pa, access),
{
    if exists|c: CombinedCached| #[trigger]
        tlb.combined.contains(c) && combined_usable(c, ctx) && c.perms.allows(access)
            && frame_number(c.frame) == frame_number(pa) {
        let c = choose|c: CombinedCached| #[trigger]
            tlb.combined.contains(c) && combined_usable(c, ctx) && c.perms.allows(access)
                && frame_number(c.frame) == frame_number(pa);
        assert(walk_covers(mem, caps, ctx.eptp, c));
        let gpa = choose|gpa: GuestPhysAddr|
            #![trigger ept_walk(mem, caps, ctx.eptp, gpa)]
            match ept_walk(mem, caps, ctx.eptp, gpa) {
                EptResult::Translated(t) => frame_number(c.frame) == frame_number(
                    ept_phys_addr(t, gpa),
                ) && c.perms.within(t.perms),
                _ => false,
            };
        assert(walk_reaches_frame(mem, caps, ctx.eptp, gpa, pa, access));
    } else {
        let (gpa, t) = choose|gpa: GuestPhysAddr, t: EptTranslation| #[trigger]
            ept_may_translate(mem, caps, tlb.guest_phys, ctx.eptp, gpa, EptResult::Translated(t))
                && t.perms.allows(access) && frame_number(ept_phys_addr(t, gpa)) == frame_number(
                pa,
            );
        lemma_fresh_translation(mem, caps, tlb, ctx.eptp, gpa, EptResult::Translated(t));
        assert(walk_reaches_frame(mem, caps, ctx.eptp, gpa, pa, access));
    }
}

/// A guest paging walk's write is one of the guest's writes: it lands only in a frame that a
/// write may reach.
pub proof fn lemma_walk_writes_land(
    pre: PhysMem,
    post: PhysMem,
    caps: EptCaps,
    tlb: TlbState,
    ctx: TlbContext,
)
    requires
        guest_walk_writes(pre, post, caps, tlb, ctx),
    ensures
        guest_writes(pre, post, caps, tlb, ctx),
{
}

/// Setting accessed and dirty flags `f` in an 8-byte entry, or in a 4-byte entry of 32-bit paging
/// in either half of word `w` (`high`), changes only `GUEST_ACCESSED_DIRTY`'s bits of `w`, and
/// clears none of them: the change that `guest_walk_writes` admits.
pub proof fn lemma_flag_updates(w: u64, f: u64, high: bool)
    requires
        f & !0x60u64 == 0,
    ensures
        ({
            let v = if high {
                w | (f << 32u64)
            } else {
                w | f
            };
            v & !GUEST_ACCESSED_DIRTY == w & !GUEST_ACCESSED_DIRTY && w & GUEST_ACCESSED_DIRTY & !v
                == 0
        }),
{
    if high {
        assert((w | (f << 32u64)) & !0x60_0000_0060u64 == w & !0x60_0000_0060u64 && w
            & 0x60_0000_0060u64 & !(w | (f << 32u64)) == 0) by (bit_vector)
            requires
                f & !0x60u64 == 0,
        ;
    } else {
        assert((w | f) & !0x60_0000_0060u64 == w & !0x60_0000_0060u64 && w & 0x60_0000_0060u64 & !(w
            | f) == 0) by (bit_vector)
            requires
                f & !0x60u64 == 0,
        ;
    }
}

} // verus!
