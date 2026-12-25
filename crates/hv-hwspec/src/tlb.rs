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
//!
//! Every write that a processor makes on behalf of the guest that it runs, its instructions' and
//! its paging walks' alike, lands in a frame that its walks and cached mappings let it write
//! (`guest_writes`, `guest_walk_writes`).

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

/// A combined mapping (§31.4.1), reduced to what accesses through it can reach: linear accesses
/// tagged with `vpid` and `eptrta` may reach the frame at `frame` with at most `perms`. It stands
/// for a combined translation, or for a combined paging-structure-cache entry, through which the
/// processor reads guest paging structures and may write their accessed and dirty flags. The
/// linear page and the global flag matter only to INVVPID.
pub struct CombinedCached {
    pub vpid: u16,
    pub eptrta: PhysAddr,
    /// A linear address shifted right by 12.
    pub linear_page: u64,
    pub global: bool,
    pub frame: PhysAddr,
    pub perms: Perms,
}

/// The tags that a logical processor in VMX non-root operation uses (§31.1, §31.4.2): its EPTP,
/// and its VPID, which is 0 when the "enable VPID" VM-execution control is 0.
pub struct TlbContext {
    pub eptp: u64,
    pub vpid: u16,
}

/// The mappings that a logical processor caches.
pub struct TlbState {
    pub guest_phys: Set<GuestPhysCached>,
    pub combined: Set<CombinedCached>,
}

/// Whether combined mapping `c` is usable in context `ctx`: its tags are the current ones.
pub open spec fn combined_usable(c: CombinedCached, ctx: TlbContext) -> bool {
    c.vpid == ctx.vpid && c.eptrta == eptrta(ctx.eptp)
}

/// Whether a processor in context `ctx` may cache combined mapping `c` (§31.4.2). Guest paging,
/// which the guest controls, maps linear addresses only to guest-physical addresses, so `c` must
/// reach a frame of a page that some guest-physical address may translate to, with at most that
/// translation's permissions; the guest chooses the rest.
pub open spec fn combined_may_cache(
    mem: PhysMem,
    caps: EptCaps,
    tlb: TlbState,
    ctx: TlbContext,
    c: CombinedCached,
) -> bool {
    &&& combined_usable(c, ctx)
    &&& exists|gpa: GuestPhysAddr, t: EptTranslation| #[trigger]
        ept_may_translate(mem, caps, tlb.guest_phys, ctx.eptp, gpa, EptResult::Translated(t))
            && frame_number(c.frame) == frame_number(ept_phys_addr(t, gpa)) && c.perms.within(
            t.perms,
        )
}

/// Whether an access of `kind` by a processor in context `ctx` may reach the frame that contains
/// `pa`: through the translation of a guest-physical address, by a walk or from a usable cached
/// guest-physical mapping, or through a usable combined mapping. Mappings cached with other tags
/// are not usable until the processor runs with those tags again.
pub open spec fn may_access(
    mem: PhysMem,
    caps: EptCaps,
    tlb: TlbState,
    ctx: TlbContext,
    pa: PhysAddr,
    kind: AccessKind,
) -> bool {
    ||| exists|gpa: GuestPhysAddr, t: EptTranslation| #[trigger]
        ept_may_translate(mem, caps, tlb.guest_phys, ctx.eptp, gpa, EptResult::Translated(t))
            && t.perms.allows(kind) && frame_number(ept_phys_addr(t, gpa)) == frame_number(pa)
    ||| exists|c: CombinedCached| #[trigger]
        tlb.combined.contains(c) && combined_usable(c, ctx) && c.perms.allows(kind) && frame_number(
            c.frame,
        ) == frame_number(pa)
}

/// Whether physical memory `post` can follow `pre` through one write that a processor in context
/// `ctx`, caching `tlb`, makes on behalf of the guest that it runs, under controls that
/// `vmx::controls::controls_modeled` admits: every word that changes lies in a frame that a write
/// may reach (`may_access`). The write may be explicit or implicit in a guest instruction, as a
/// descriptor's accessed bit, an event's stack frame, or a task switch's TSS is, or be a guest
/// paging walk's update of accessed and dirty flags (`guest_walk_writes`). Each is a write to a
/// guest-physical address, which EPT translates and checks as a write (§31.3.3.2). A sequence of
/// writes takes them one at a time, each against the memory and the cached mappings of its time.
/// A VM exit's save of the guest's state into the VMCS belongs to the exit, not to the guest, and
/// `controls_modeled` rules out the exit's MSR-store list.
/// *Premise:* Intel PT doesn't trace while the guest runs, since with "Intel PT uses guest
/// physical addresses" 0, which `controls_modeled` requires, its output goes to the physical
/// addresses that its MSRs name, outside EPT.
/// *Premise:* neither BTS nor PEBS runs while the guest runs. Their records go to the Debug Store
/// area through a linear address, as this rule takes, but only processors with EPT-friendly PEBS
/// support a guest's Debug Store area under EPT (Vol. 3B §22.9.5).
/// *Premise:* the hardware feedback interface is off, whose structure the processor writes at the
/// physical address that IA32_HW_FEEDBACK_PTR names, outside EPT (Vol. 3B §17.6.4).
/// *Premise:* Remote Action Requests are off, with which the processor answers another one's
/// request at the physical address that MSR_RAR_ACTION_VECTOR_BASE names, outside EPT (Vol. 4,
/// Table 2-52, and Intel's white paper 341431, §5.2).
/// hv meets all four: it starts only where firmware left Intel PT, PEBS, the feedback interface, and
/// Remote Action Requests off on every CPU (hv-boot's `locks::check_writers`), unless the
/// development-only `unsafe_unlocked_platform` lets it, with a warning; it turns BTS off there, with
/// the rest of IA32_DEBUGCTL (hv-vmx's `cpu::enter`); and its guests turn none of them on.
pub open spec fn guest_writes(
    pre: PhysMem,
    post: PhysMem,
    caps: EptCaps,
    tlb: TlbState,
    ctx: TlbContext,
) -> bool {
    forall|a: PhysAddr| #[trigger]
        post(a) != pre(a) ==> may_access(pre, caps, tlb, ctx, a, AccessKind::Write)
}

/// The accessed and dirty flags, bits 5 and 6, of the guest paging-structure entries that a word
/// of memory holds (Vol. 3A §5.8): an 8-byte entry's, or the two 4-byte entries' of 32-bit
/// paging, the second's at bits 37 and 38 (`paging32::entry32`). *Permissive:* bits 37 and 38 of
/// an 8-byte entry count too.
pub spec const GUEST_ACCESSED_DIRTY: u64 = 0x60_0000_0060;

/// Whether physical memory `post` can follow `pre` through one write of a guest paging walk on a
/// processor in context `ctx`, caching `tlb`: the walk only sets accessed and dirty flags in guest
/// paging-structure entries, and never clears them (Vol. 3A §5.8). EPT checks each such write as a
/// data write (§31.3.3.2, as `EptTranslation`'s permissions say), so it lands only where
/// `guest_writes` lets a write land. EPT's own walks never update EPT entries, since `ept`'s model
/// has EPT's accessed and dirty flags off (EPTP bit 6). A guest walk's write reaches a frame that
/// holds EPT tables only where the guest's translations let it write that frame, which the
/// caller's isolation of its tables must exclude.
pub open spec fn guest_walk_writes(
    pre: PhysMem,
    post: PhysMem,
    caps: EptCaps,
    tlb: TlbState,
    ctx: TlbContext,
) -> bool {
    &&& forall|a: PhysAddr|
        #![trigger post(a)]
        post(a) & !GUEST_ACCESSED_DIRTY == pre(a) & !GUEST_ACCESSED_DIRTY && pre(a)
            & GUEST_ACCESSED_DIRTY & !post(a) == 0
    &&& guest_writes(pre, post, caps, tlb, ctx)
}

/// Whether `post` is `pre` with one mapping added that a processor in context `ctx` may cache; it
/// may do so at any time (§5.10.2.3, §31.4.2).
pub open spec fn tlb_fill(
    mem: PhysMem,
    caps: EptCaps,
    ctx: TlbContext,
    pre: TlbState,
    post: TlbState,
) -> bool {
    ||| exists|c: GuestPhysCached| #[trigger]
        ept_may_cache(mem, caps, pre.guest_phys, ctx.eptp, c) && post == TlbState {
            guest_phys: pre.guest_phys.insert(c),
            ..pre
        }
    ||| exists|c: CombinedCached| #[trigger]
        combined_may_cache(mem, caps, pre, ctx, c) && post == TlbState {
            combined: pre.combined.insert(c),
            ..pre
        }
}

/// Whether `post` keeps only mappings that `pre` caches: a processor may invalidate any cached
/// mapping at any time (§5.10.2.2, §31.4.3.2).
pub open spec fn tlb_evicts(pre: TlbState, post: TlbState) -> bool {
    post.guest_phys.subset_of(pre.guest_phys) && post.combined.subset_of(pre.combined)
}

/// The INVEPT types (§31.4.3.1).
pub enum InveptType {
    SingleContext,
    AllContext,
}

/// Whether `post` can follow `pre` through INVEPT of type `kind` for `eptp` (§31.4.3.1). The
/// single-context type invalidates the guest-physical and combined mappings tagged with the
/// EPTRTA of `eptp`, for all VPIDs and PCIDs; the all-context type invalidates them for every
/// EPTRTA. Either may invalidate other mappings too.
pub open spec fn invept(pre: TlbState, post: TlbState, kind: InveptType, eptp: u64) -> bool {
    &&& tlb_evicts(pre, post)
    &&& forall|c: GuestPhysCached| #[trigger]
        post.guest_phys.contains(c) ==> kind is SingleContext && c.eptrta != eptrta(eptp)
    &&& forall|c: CombinedCached| #[trigger]
        post.combined.contains(c) ==> kind is SingleContext && c.eptrta != eptrta(eptp)
}

/// The INVVPID types (§31.4.3.1).
pub enum InvvpidType {
    IndividualAddress,
    SingleContext,
    AllContext,
    SingleContextRetainingGlobals,
}

/// Whether INVVPID of type `kind` for `vpid` and linear address `la` invalidates combined mapping
/// `c` (§31.4.3.1). The all-context type spares VPID 0000H.
pub open spec fn invvpid_covers(
    kind: InvvpidType,
    vpid: u16,
    la: LinearAddr,
    c: CombinedCached,
) -> bool {
    match kind {
        InvvpidType::IndividualAddress => c.vpid == vpid && c.linear_page == la >> 12,
        InvvpidType::SingleContext => c.vpid == vpid,
        InvvpidType::AllContext => c.vpid != 0,
        InvvpidType::SingleContextRetainingGlobals => c.vpid == vpid && !c.global,
    }
}

/// Whether `post` can follow `pre` through INVVPID of type `kind` for `vpid` and `la`
/// (§31.4.3.1, §31.4.3.2): it invalidates the combined mappings it covers, and need not
/// invalidate any guest-physical mapping. It may invalidate other mappings too.
pub open spec fn invvpid(
    pre: TlbState,
    post: TlbState,
    kind: InvvpidType,
    vpid: u16,
    la: LinearAddr,
) -> bool {
    &&& tlb_evicts(pre, post)
    &&& forall|c: CombinedCached| #[trigger]
        post.combined.contains(c) ==> !invvpid_covers(kind, vpid, la, c)
}

/// Whether `post` can follow `pre` through a VM entry or VM exit (§31.4.3.1, §31.4.3.2). With the
/// "enable VPID" VM-execution control 0, it invalidates the combined mappings for VPID 0000H,
/// for all EPTRTAs; otherwise it need not invalidate anything.
pub open spec fn vmx_transition(pre: TlbState, post: TlbState, enable_vpid: bool) -> bool {
    &&& tlb_evicts(pre, post)
    &&& !enable_vpid ==> forall|c: CombinedCached| #[trigger]
        post.combined.contains(c) ==> c.vpid != 0
}

} // verus!
