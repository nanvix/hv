// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Cached translation information under SVM (APM Vol. 2 §15.16, §15.25.1; §5.5.3): the mappings
//! that a processor may cache while it runs a guest with nested paging, which ones it may use, what
//! VMRUN's TLB_CONTROL removes, and what the processor's nested walks, those that resume below a
//! cached entry included, may write.
//!
//! SVM tags a cached mapping with the ASID that the guest ran with, and with nothing else: unlike
//! VMX's EPTRTA, the nested root isn't part of the tag, so a mapping cached under one N_CR3 stays
//! usable under another with the same ASID, and a global page is global only within its ASID
//! (§15.16). A cached mapping stays cached until a flush or an eviction removes it, and it's usable
//! only while the processor runs a guest with its ASID. The model allows every fill and eviction
//! that the architecture permits, so a property proven against it holds whatever the processor
//! caches.
//!
//! The model covers guests that `svm::vmrun::vmcb_modeled` allows, so TLB_CONTROL is 00h or 01h.
//! Its guest-physical addresses are those within the nested walk's reach. One beyond the reach
//! counts as its bits within it: by `svm::npt`'s reading, the processor faults there or translates
//! those bits, so that a guest reaches nothing more through it
//! (`proofs::lemma_guest_access_covered`, `proofs::lemma_guest_walk_covered`), and what the
//! processor caches for it counts as cached for those bits, even if the processor's tag has the
//! others too (`past_reach`). The processor caches mappings with a guest's ASID only while it runs
//! that guest: the current ASID is 0 outside a guest (§15.16.1), and #VMEXIT ends nested paging
//! (§15.25.3). The host's own translations, with ASID 0, are left out, and so are the flushes that
//! the model doesn't rely on, which it allows as evictions: INVLPGA's and INVLPGB's, those of a
//! guest's own CR0, CR3, and CR4 writes and INVLPG, which act on its ASID alone, and those of SMIs,
//! RSM, and MTRR and IORR writes.

use crate::addr::*;
use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::svm::npt::*;
#[cfg(verus_only)]
use crate::table::*;

#[cfg(verus_keep_ghost)]
pub mod past_reach;
#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A nested mapping: the state of a nested walk by a processor that runs a guest with ASID `asid`,
/// after it read `entry` at `level` for the guest-physical addresses whose bits above
/// `level_shift(level)` are `prefix`. A leaf makes it a nested translation; otherwise it's a cached
/// nested paging-structure entry (§5.5.3).
pub struct NestedCached {
    pub asid: u32,
    pub level: nat,
    pub prefix: u64,
    /// The cached entry, which was present and set no reserved bit when it was cached.
    pub entry: u64,
    /// The permissions of the entries walked, including `entry`, ANDed.
    pub perms: Perms,
}

/// Whether nested mapping `c` is usable for `gpa` by a processor that runs a guest with ASID
/// `asid`, whatever its N_CR3: `c` has that ASID and covers `gpa`.
pub open spec fn nested_usable(c: NestedCached, asid: u32, gpa: GuestPhysAddr) -> bool {
    c.asid == asid && c.prefix == gpa >> level_shift(c.level)
}

/// The outcome of translating `gpa` from nested mapping `c`: its translation, or a walk that
/// resumes below the cached entry and reads memory from there on (§5.5.3).
pub open spec fn npt_resume_from(
    mem: PhysMem,
    caps: NptCaps,
    c: NestedCached,
    gpa: GuestPhysAddr,
) -> NptResult {
    if npt_is_leaf(c.entry, c.level) {
        NptResult::Translated(npt_leaf_translation(c.entry, c.level, c.perms))
    } else {
        npt_walk_from(mem, caps, gpa, (c.level - 1) as nat, c.entry & mask(51, 12), c.perms)
    }
}

/// What a processor that runs a guest translates with: the guest's ASID, which isn't 0 (§15.5.1),
/// and N_CR3 (§15.25.4). The predicates that take a context hold for no context with ASID 0, so
/// that the model of a guest's TLB never stands for the host's.
pub struct SvmTlbContext {
    pub asid: u32,
    pub ncr3: u64,
}

/// Whether a processor that runs a guest in context `ctx`, caching nested mappings `cache`, may
/// translate `gpa`, within the walk's reach, with outcome `r`: by a nested walk from N_CR3, or from
/// any usable nested mapping, which it may use instead of the entries in memory, whatever N_CR3 it
/// was cached under. A guest-physical address beyond the reach counts as its bits within it, on
/// both paths (the module's text).
pub open spec fn npt_may_translate(
    mem: PhysMem,
    caps: NptCaps,
    cache: Set<NestedCached>,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    r: NptResult,
) -> bool {
    &&& ctx.asid != 0
    &&& gpa >> npt_reach(caps) == 0
    &&& {
        ||| r == npt_walk(mem, caps, ctx.ncr3, gpa)
        ||| exists|c: NestedCached| #[trigger]
            cache.contains(c) && nested_usable(c, ctx.asid, gpa) && r == npt_resume_from(
                mem,
                caps,
                c,
                gpa,
            )
    }
}

/// Whether a nested walk of `gpa` by a processor that runs a guest in context `ctx`, caching nested
/// mappings `cache`, may read the entry at `a` at level `at`: a walk from N_CR3, or one that
/// resumes below a usable cached nested paging-structure entry and reads memory from there on
/// (§5.5.3, `npt_resume_from`), whatever N_CR3 the entry was cached under.
pub open spec fn npt_walk_may_read(
    mem: PhysMem,
    caps: NptCaps,
    cache: Set<NestedCached>,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    a: PhysAddr,
    at: nat,
) -> bool {
    &&& ctx.asid != 0
    &&& {
        ||| npt_walk_reads(mem, caps, gpa, npt_levels(caps), ctx.ncr3, a, at)
        ||| exists|c: NestedCached| #[trigger]
            cache.contains(c) && nested_usable(c, ctx.asid, gpa) && !npt_is_leaf(c.entry, c.level)
                && npt_walk_reads(
                mem,
                caps,
                gpa,
                (c.level - 1) as nat,
                c.entry & mask(51, 12),
                a,
                at,
            )
    }
}

/// Whether a processor that runs a guest in context `ctx`, caching nested mappings `cache`, may
/// write `v` at `a` by its own nested walks: a walk of any guest-physical address within its reach,
/// at any time, speculatively too (§5.4.2), sets the accessed and dirty bits of an entry that it
/// reads, as `npt_ad_update` allows, whether it starts from N_CR3, as `npt_walk_writes` says, or
/// resumes below a cached entry. Each write changes one entry. *Reading:* the APM doesn't separate
/// walks that resume below a cached entry from walks from N_CR3 when it describes these updates
/// (§5.4.2, §15.25.5), so a resumed walk writes only in the entries that it reads from there on.
pub open spec fn npt_walk_may_write(
    mem: PhysMem,
    caps: NptCaps,
    cache: Set<NestedCached>,
    ctx: SvmTlbContext,
    a: PhysAddr,
    v: u64,
) -> bool {
    &&& ctx.asid != 0
    &&& exists|gpa: GuestPhysAddr, at: nat| #[trigger]
        npt_walk_may_read(mem, caps, cache, ctx, gpa, a, at) && gpa >> npt_reach(caps) == 0
            && npt_ad_update(mem(a), at, v)
}

/// Whether the nested walk for `gpa` that continues in the table at `table`, at `level`, with
/// permissions `perms`, reads `c.entry` at `c.level` with permissions `c.perms`, every entry on the
/// way being present and setting no reserved bit.
pub open spec fn npt_walk_reaches(
    mem: PhysMem,
    caps: NptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: NestedCached,
) -> bool
    decreases level,
{
    let entry = mem(entry_addr(table, gpa, level));
    let perms = perms.and(npt_entry_perms(caps, entry));
    let next = entry & mask(51, 12);
    &&& level > 0 && npt_present(entry) && !npt_reserved(caps, entry, level)
    &&& if level == c.level {
        entry == c.entry && perms == c.perms && c.prefix == gpa >> level_shift(level)
    } else {
        level > c.level && !npt_is_leaf(entry, level) && npt_walk_reaches(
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

/// Whether a processor that runs a guest in context `ctx`, caching nested mappings `cache`, may
/// cache `c` (§5.4.1, §5.5.3): `c` has the guest's ASID, and for some guest-physical address within
/// the walk's reach, on either path, a nested walk from N_CR3, or from a usable cached
/// paging-structure entry, reaches it. Entries that aren't present or set a reserved bit are never
/// cached, and a fill may happen at any time while the processor runs the guest, speculatively too,
/// even for addresses that no access uses.
pub open spec fn npt_may_cache(
    mem: PhysMem,
    caps: NptCaps,
    cache: Set<NestedCached>,
    ctx: SvmTlbContext,
    c: NestedCached,
) -> bool {
    &&& ctx.asid != 0 && c.asid == ctx.asid
    &&& exists|gpa: GuestPhysAddr|
        gpa >> npt_reach(caps) == 0 && {
            ||| #[trigger] npt_walk_reaches(
                mem,
                caps,
                gpa,
                npt_levels(caps),
                ctx.ncr3,
                Perms::all(),
                c,
            )
            ||| exists|d: NestedCached| #[trigger]
                cache.contains(d) && nested_usable(d, ctx.asid, gpa) && !npt_is_leaf(
                    d.entry,
                    d.level,
                ) && npt_walk_reaches(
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

/// A guest-linear mapping, reduced to what accesses through it can reach: accesses by a guest with
/// ASID `asid` may reach the frame at `frame` with at most `perms`. It stands for a TLB entry that
/// translates a guest-linear page to a system-physical one (§15.25.1), or for a cached guest
/// paging-structure entry, through which the processor reads the guest's page tables and sets
/// their accessed and dirty bits.
pub struct LinearCached {
    pub asid: u32,
    pub frame: PhysAddr,
    pub perms: Perms,
}

/// The mappings that a processor caches for guests.
pub struct SvmTlbState {
    pub nested: Set<NestedCached>,
    pub linear: Set<LinearCached>,
}

/// Whether a processor that runs a guest in context `ctx` may cache guest-linear mapping `c`: `c`
/// has the guest's ASID, and since the guest's paging maps linear addresses only to guest-physical
/// ones, `c` reaches a frame of a page that the processor may translate some guest-physical address
/// within the walk's reach to, with at most that translation's permissions (§15.25.5, §15.25.8).
/// The guest chooses the rest. The reach is checked when `c` is filled: a guest-linear mapping
/// keeps no guest-physical address, so it stays usable whatever the reach is later. The reach is
/// that of the paging mode that the host used at VMRUN (§15.25.3), which hv doesn't change while
/// it runs; were it to change, a mapping filled under the old one would stay usable (permissive).
pub open spec fn linear_may_cache(
    mem: PhysMem,
    caps: NptCaps,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    c: LinearCached,
) -> bool {
    &&& c.asid == ctx.asid
    &&& exists|gpa: GuestPhysAddr, t: NptTranslation| #[trigger]
        npt_may_translate(mem, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)) && gpa
            >> npt_reach(caps) == 0 && frame_number(c.frame) == frame_number(npt_phys_addr(t, gpa))
            && c.perms.within(t.perms)
}

/// Whether an access of `kind` by a processor that runs a guest in context `ctx` may reach the
/// frame that contains `pa`: through the nested translation of a guest-physical address within the
/// walk's reach, by a walk or from a usable nested mapping, or through a usable guest-linear
/// mapping. Mappings with other ASIDs aren't usable until the processor runs a guest with them.
/// `kind` is the access to `pa` itself: the nested walk's own reads of nested entries, and its
/// writes of their accessed and dirty bits, are `npt_walk_may_read`'s and `npt_walk_may_write`'s.
pub open spec fn svm_may_access(
    mem: PhysMem,
    caps: NptCaps,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    pa: PhysAddr,
    kind: AccessKind,
) -> bool {
    &&& ctx.asid != 0
    &&& {
        ||| exists|gpa: GuestPhysAddr, t: NptTranslation| #[trigger]
            npt_may_translate(mem, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)) && gpa
                >> npt_reach(caps) == 0 && t.perms.allows(kind) && frame_number(
                npt_phys_addr(t, gpa),
            ) == frame_number(pa)
        ||| exists|c: LinearCached| #[trigger]
            tlb.linear.contains(c) && c.asid == ctx.asid && c.perms.allows(kind) && frame_number(
                c.frame,
            ) == frame_number(pa)
    }
}

/// Whether `post` is `pre` with one mapping added that a processor that runs a guest in context
/// `ctx` may cache; it may do so at any time while it runs the guest (§5.5.3).
pub open spec fn svm_tlb_fill(
    mem: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    pre: SvmTlbState,
    post: SvmTlbState,
) -> bool {
    ||| exists|c: NestedCached| #[trigger]
        npt_may_cache(mem, caps, pre.nested, ctx, c) && post == SvmTlbState {
            nested: pre.nested.insert(c),
            ..pre
        }
    ||| exists|c: LinearCached| #[trigger]
        linear_may_cache(mem, caps, pre, ctx, c) && post == SvmTlbState {
            linear: pre.linear.insert(c),
            ..pre
        }
}

/// Whether `post` keeps only mappings that `pre` caches: a processor may drop any cached mapping at
/// any time, as the flushes that the model leaves out also do.
pub open spec fn svm_tlb_evicts(pre: SvmTlbState, post: SvmTlbState) -> bool {
    post.nested.subset_of(pre.nested) && post.linear.subset_of(pre.linear)
}

/// Whether `post` can follow `pre` through a VMRUN whose VMCB holds TLB_CONTROL `tlb_control`,
/// `entered` saying whether it passed its checks and entered the guest (§15.16.1, Table 15-9): 01h
/// flushes every ASID's mappings, global or not, and the cached paging-structure entries with
/// them; 00h flushes nothing. `post` is the state at the flush, before the guest makes any
/// translation, the delivery of an injected event included. VMRUN reads TLB_CONTROL but doesn't
/// change it. *Strict:* a VMRUN that its checks refuse (VMEXIT_INVALID) isn't counted on to flush:
/// the #VMEXIT for failed consistency checks comes before the TLB_CONTROL command in VMRUN's
/// pseudocode (Vol. 3), and one that its event injection causes (§15.20), as when the guest's mode
/// makes the event impossible, may come after it, so the model allows either as an eviction.
/// Neither VMRUN nor #VMEXIT flushes otherwise, though both load CR0, CR3, CR4, and EFER (§15.16),
/// so a #VMEXIT, like VMRUN with 00h, may only evict mappings (`svm_tlb_evicts`). The relation
/// holds for no other TLB_CONTROL: 03h and 07h, flushes by ASID, are outside the model
/// (`vmrun::vmcb_modeled`).
pub open spec fn vmrun_tlb(
    pre: SvmTlbState,
    post: SvmTlbState,
    tlb_control: u8,
    entered: bool,
) -> bool {
    &&& tlb_control <= 1
    &&& svm_tlb_evicts(pre, post)
    &&& forall|c: NestedCached| #[trigger]
        post.nested.contains(c) ==> !(entered && tlb_control == 1)
    &&& forall|c: LinearCached| #[trigger]
        post.linear.contains(c) ==> !(entered && tlb_control == 1)
}

} // verus!
