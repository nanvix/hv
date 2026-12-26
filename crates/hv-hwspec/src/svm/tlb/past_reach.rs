// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A processor that tags the nested mappings that it caches with all of a guest-physical address's
//! bits, those beyond the nested walk's reach too. By `svm::npt`'s reading, the processor faults at
//! an address beyond the reach, or walks for the address's bits within it, and the APM doesn't say
//! which bits it then keeps in its tags. `svm::tlb`'s model knows only the bits within the reach.
//!
//! The lemmas show that the model covers such a processor. Let the model cache the same mappings,
//! with only the bits within the reach in each prefix (`stands_for`). Then the model allows each
//! nested mapping that the processor may add (`lemma_fill_covered`), each translation that it may
//! use (`lemma_translation_covered`), and so each guest-linear mapping and each access
//! (`lemma_linear_covered`, `lemma_access_covered`), and each write of its nested walks
//! (`lemma_walk_write_covered`).
//!
//! `stands_for` also holds after the steps that remove mappings, and each mapping keeps its ASID.
//! An eviction takes mappings from the processor alone. A flush takes them from the model's cache
//! too (`vmrun_tlb`), and `stands_for` holds after it because TLB_CONTROL 01h, the only flush that
//! the model counts on, empties the processor's cache whatever bits its tags have. A flush by
//! address wouldn't do: it could drop a mapping under one tag and leave the same one under another.

use vstd::prelude::*;

use super::proofs::lemma_npt_reaches;
use super::*;
use crate::svm::npt::proofs::{
    lemma_entry_addr_within, lemma_npt_phys_within, lemma_npt_walk_within, lemma_walk_from_within,
    lemma_walk_reads_within,
};

verus! {

/// Nested mapping `c` with only the bits of its prefix that are within the nested walk's reach.
pub open spec fn cut(caps: NptCaps, c: NestedCached) -> NestedCached {
    NestedCached {
        prefix: c.prefix & mask((npt_reach(caps) - level_shift(c.level) - 1) as u64, 0),
        ..c
    }
}

/// Whether the model's `cache` holds, `cut` to the reach, every nested mapping that the processor
/// caches in `raw`.
pub open spec fn stands_for(
    caps: NptCaps,
    raw: Set<NestedCached>,
    cache: Set<NestedCached>,
) -> bool {
    forall|c: NestedCached| #[trigger]
        raw.contains(c) ==> 1 <= c.level <= npt_levels(caps) && cache.contains(cut(caps, c))
}

/// `npt_may_cache` for the processor, which walks for `gpa` whether or not it's within the reach.
pub open spec fn raw_may_cache(
    mem: PhysMem,
    caps: NptCaps,
    raw: Set<NestedCached>,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    c: NestedCached,
) -> bool {
    &&& ctx.asid != 0 && c.asid == ctx.asid
    &&& {
        ||| npt_walk_reaches(mem, caps, gpa, npt_levels(caps), ctx.ncr3, Perms::all(), c)
        ||| exists|d: NestedCached| #[trigger]
            raw.contains(d) && nested_usable(d, ctx.asid, gpa) && !npt_is_leaf(d.entry, d.level)
                && npt_walk_reaches(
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

/// `npt_may_translate` for the processor, which translates `gpa` whether or not it's within the
/// reach.
pub open spec fn raw_may_translate(
    mem: PhysMem,
    caps: NptCaps,
    raw: Set<NestedCached>,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    r: NptResult,
) -> bool {
    &&& ctx.asid != 0
    &&& {
        ||| r == npt_walk(mem, caps, ctx.ncr3, gpa)
        ||| exists|c: NestedCached| #[trigger]
            raw.contains(c) && nested_usable(c, ctx.asid, gpa) && r == npt_resume_from(
                mem,
                caps,
                c,
                gpa,
            )
    }
}

/// A mapping that covers `gpa`, cut to the reach, covers `gpa`'s bits within the reach.
proof fn lemma_cut(caps: NptCaps, gpa: GuestPhysAddr, c: NestedCached)
    requires
        1 <= c.level <= npt_levels(caps),
        c.prefix == gpa >> level_shift(c.level),
    ensures
        cut(caps, c).prefix == npt_within(caps, gpa) >> level_shift(c.level),
{
    let r = npt_reach(caps);
    let s = level_shift(c.level);
    let n = (r - s) as u64;
    let m = mask((r - 1) as u64, 0);
    let k = mask((r - s - 1) as u64, 0);
    assert(m == (u64::MAX >> ((64 - r) as u64)) & (u64::MAX << 0u64));
    assert(k == (u64::MAX >> ((64 - n) as u64)) & (u64::MAX << 0u64));
    assert((gpa >> s) & k == (gpa & m) >> s) by (bit_vector)
        requires
            r == 48 || r == 57,
            s == 12 || s == 21 || s == 30 || s == 39 || s == 48,
            s < r,
            n == r - s,
            m == (u64::MAX >> ((64 - r) as u64)) & (u64::MAX << 0u64),
            k == (u64::MAX >> ((64 - n) as u64)) & (u64::MAX << 0u64),
    ;
}

/// A nested walk for `gpa` that reaches `c` reaches it, cut to the reach, for `gpa`'s bits within
/// the reach.
proof fn lemma_reaches_within(
    mem: PhysMem,
    caps: NptCaps,
    gpa: GuestPhysAddr,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    c: NestedCached,
)
    requires
        level <= npt_levels(caps),
        npt_walk_reaches(mem, caps, gpa, level, table, perms, c),
    ensures
        1 <= c.level <= npt_levels(caps),
        npt_walk_reaches(mem, caps, npt_within(caps, gpa), level, table, perms, cut(caps, c)),
    decreases level,
{
    lemma_npt_reaches(mem, caps, gpa, level, table, perms, c);
    lemma_cut(caps, gpa, c);
    lemma_entry_addr_within(caps, gpa, level, table);
    if level > c.level {
        let entry = mem(entry_addr(table, gpa, level));
        let next = entry & mask(51, 12);
        let perms = perms.and(npt_entry_perms(caps, entry));
        lemma_reaches_within(mem, caps, gpa, (level - 1) as nat, next, perms, c);
    }
}

/// A mapping that's usable for `gpa`, cut to the reach, is usable for `gpa`'s bits within the
/// reach, with the same outcome.
proof fn lemma_resume_within(
    mem: PhysMem,
    caps: NptCaps,
    asid: u32,
    gpa: GuestPhysAddr,
    c: NestedCached,
)
    requires
        1 <= c.level <= npt_levels(caps),
        nested_usable(c, asid, gpa),
    ensures
        nested_usable(cut(caps, c), asid, npt_within(caps, gpa)),
        npt_resume_from(mem, caps, cut(caps, c), npt_within(caps, gpa)) == npt_resume_from(
            mem,
            caps,
            c,
            gpa,
        ),
{
    lemma_cut(caps, gpa, c);
    if !npt_is_leaf(c.entry, c.level) {
        let next = c.entry & mask(51, 12);
        lemma_walk_from_within(mem, caps, gpa, (c.level - 1) as nat, next, c.perms);
    }
}

/// What the processor may cache for any address, the model may cache, cut to the reach, for the
/// address's bits within it, and the model's cache goes on standing for the processor's.
pub proof fn lemma_fill_covered(
    mem: PhysMem,
    caps: NptCaps,
    raw: Set<NestedCached>,
    cache: Set<NestedCached>,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    c: NestedCached,
)
    requires
        stands_for(caps, raw, cache),
        raw_may_cache(mem, caps, raw, ctx, gpa, c),
    ensures
        npt_may_cache(mem, caps, cache, ctx, cut(caps, c)),
        stands_for(caps, raw.insert(c), cache.insert(cut(caps, c))),
{
    let within = npt_within(caps, gpa);
    let kept = cut(caps, c);
    lemma_npt_walk_within(mem, caps, ctx.ncr3, gpa);
    if npt_walk_reaches(mem, caps, gpa, npt_levels(caps), ctx.ncr3, Perms::all(), c) {
        lemma_reaches_within(mem, caps, gpa, npt_levels(caps), ctx.ncr3, Perms::all(), c);
    } else {
        let d = choose|d: NestedCached| #[trigger]
            raw.contains(d) && nested_usable(d, ctx.asid, gpa) && !npt_is_leaf(d.entry, d.level)
                && npt_walk_reaches(
                mem,
                caps,
                gpa,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
                c,
            );
        let next = d.entry & mask(51, 12);
        lemma_resume_within(mem, caps, ctx.asid, gpa, d);
        lemma_reaches_within(mem, caps, gpa, (d.level - 1) as nat, next, d.perms, c);
        lemma_may_cache_below(mem, caps, cache, ctx, within, cut(caps, d), kept);
    }
}

/// The model may cache `c`, which a walk of `gpa` that resumes below cached entry `d` reaches.
proof fn lemma_may_cache_below(
    mem: PhysMem,
    caps: NptCaps,
    cache: Set<NestedCached>,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    d: NestedCached,
    c: NestedCached,
)
    requires
        ctx.asid != 0,
        c.asid == ctx.asid,
        gpa >> npt_reach(caps) == 0,
        cache.contains(d),
        nested_usable(d, ctx.asid, gpa),
        !npt_is_leaf(d.entry, d.level),
        npt_walk_reaches(mem, caps, gpa, (d.level - 1) as nat, d.entry & mask(51, 12), d.perms, c),
    ensures
        npt_may_cache(mem, caps, cache, ctx, c),
{
    if !npt_may_cache(mem, caps, cache, ctx, c) {
        assert(!npt_walk_reaches(mem, caps, gpa, npt_levels(caps), ctx.ncr3, Perms::all(), c));
        assert(!(cache.contains(d) && nested_usable(d, ctx.asid, gpa) && !npt_is_leaf(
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
        )));
    }
}

/// What the processor may translate any address to, the model may translate the address's bits
/// within the reach to, and both reach the same system-physical address.
pub proof fn lemma_translation_covered(
    mem: PhysMem,
    caps: NptCaps,
    raw: Set<NestedCached>,
    cache: Set<NestedCached>,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    r: NptResult,
)
    requires
        stands_for(caps, raw, cache),
        raw_may_translate(mem, caps, raw, ctx, gpa, r),
    ensures
        npt_may_translate(mem, caps, cache, ctx, npt_within(caps, gpa), r),
        r matches NptResult::Translated(t) ==> npt_phys_addr(t, npt_within(caps, gpa))
            == npt_phys_addr(t, gpa),
{
    lemma_npt_walk_within(mem, caps, ctx.ncr3, gpa);
    if r != npt_walk(mem, caps, ctx.ncr3, gpa) {
        let c = choose|c: NestedCached| #[trigger]
            raw.contains(c) && nested_usable(c, ctx.asid, gpa) && r == npt_resume_from(
                mem,
                caps,
                c,
                gpa,
            );
        lemma_resume_within(mem, caps, ctx.asid, gpa, c);
        assert(cache.contains(cut(caps, c)));
    }
    if let NptResult::Translated(t) = r {
        lemma_npt_phys_within(caps, t, gpa);
    }
}

/// A guest-linear mapping that the processor may cache from a translation of any address, the model
/// may cache.
pub proof fn lemma_linear_covered(
    mem: PhysMem,
    caps: NptCaps,
    raw: Set<NestedCached>,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    t: NptTranslation,
    c: LinearCached,
)
    requires
        stands_for(caps, raw, tlb.nested),
        raw_may_translate(mem, caps, raw, ctx, gpa, NptResult::Translated(t)),
        c.asid == ctx.asid,
        frame_number(c.frame) == frame_number(npt_phys_addr(t, gpa)),
        c.perms.within(t.perms),
    ensures
        linear_may_cache(mem, caps, tlb, ctx, c),
{
    lemma_translation_covered(mem, caps, raw, tlb.nested, ctx, gpa, NptResult::Translated(t));
}

/// What an access of `kind` may reach through the processor's translation of any address,
/// `svm_may_access` allows.
pub proof fn lemma_access_covered(
    mem: PhysMem,
    caps: NptCaps,
    raw: Set<NestedCached>,
    tlb: SvmTlbState,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    t: NptTranslation,
    kind: AccessKind,
)
    requires
        stands_for(caps, raw, tlb.nested),
        raw_may_translate(mem, caps, raw, ctx, gpa, NptResult::Translated(t)),
        t.perms.allows(kind),
    ensures
        svm_may_access(mem, caps, tlb, ctx, npt_phys_addr(t, gpa), kind),
{
    lemma_translation_covered(mem, caps, raw, tlb.nested, ctx, gpa, NptResult::Translated(t));
}

/// What the processor's nested walks for any address may write, from N_CR3 or below what it cached,
/// the model's may.
pub proof fn lemma_walk_write_covered(
    mem: PhysMem,
    caps: NptCaps,
    raw: Set<NestedCached>,
    cache: Set<NestedCached>,
    ctx: SvmTlbContext,
    gpa: GuestPhysAddr,
    a: PhysAddr,
    at: nat,
    v: u64,
)
    requires
        stands_for(caps, raw, cache),
        npt_walk_may_read(mem, caps, raw, ctx, gpa, a, at),
        npt_ad_update(mem(a), at, v),
    ensures
        npt_walk_may_write(mem, caps, cache, ctx, a, v),
{
    let within = npt_within(caps, gpa);
    lemma_npt_walk_within(mem, caps, ctx.ncr3, gpa);
    if npt_walk_reads(mem, caps, gpa, npt_levels(caps), ctx.ncr3, a, at) {
        assert(npt_walk_reads(mem, caps, within, npt_levels(caps), ctx.ncr3, a, at));
    } else {
        let c = choose|c: NestedCached| #[trigger]
            raw.contains(c) && nested_usable(c, ctx.asid, gpa) && !npt_is_leaf(c.entry, c.level)
                && npt_walk_reads(
                mem,
                caps,
                gpa,
                (c.level - 1) as nat,
                c.entry & mask(51, 12),
                a,
                at,
            );
        let next = c.entry & mask(51, 12);
        lemma_resume_within(mem, caps, ctx.asid, gpa, c);
        lemma_walk_reads_within(mem, caps, gpa, (c.level - 1) as nat, next, a, at);
        assert(cache.contains(cut(caps, c)));
    }
    assert(npt_walk_may_read(mem, caps, cache, ctx, within, a, at));
}

} // verus!
