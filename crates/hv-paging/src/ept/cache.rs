// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a processor may cache and translate of an EPT of hv's while hv changes its tables (T4's
//! O1), against hv-hwspec's model of cached translation information (`tlb`).
//!
//! hv writes the tables one entry at a time. Each write leaves a memory, and the history `h` holds
//! them in order. A processor may read any memory of the history: a walk reads memory as it is
//! then, but a guest-physical mapping that it cached stays until an invalidation removes it. A
//! paging-structure entry, a link, also lets later walks resume below it, reading memory as it is
//! when they do.
//!
//! `tlb_ok` says what a processor caches since it flushed the EPT when memory `fi` was current,
//! now that memory `n` is:
//! - every mapping was read from a memory from `fi` to `n`;
//! - every link is still on a walk of memory `n`, or references a table in `dead`, which hv
//!   dropped and which reads not present;
//! - every combined mapping reaches a frame that a memory from `fi` to `n` translates some address
//!   to.
//!
//! Then whatever the processor may translate is what one of those memories translates
//! (`lemma_translate`), alike in any physical memory that holds memory `n` and reads the tables in
//! `dead` as not present (`lemma_translate_kept`), and evictions and INVEPT keep `tlb_ok`
//! (`lemma_evict`, `lemma_invept`). So do fills (`lemma_fill`), and hv's changes, which keep what
//! `step_ok` says, once `dead` takes the tables that they drop (`lemma_step`, and `lemma_steps` for
//! a call's changes), which read as not present (`lemma_dropped`). A dropped table leaves `dead`
//! once no memory since the processor's flush links it (`lemma_release`). A disciplined history's
//! memories have well-formed walks (`lemma_walks`), as these lemmas need. Fills read physical
//! memory, which must hold the current memory and read the tables in `dead` as not present; writes
//! to frames that hold none of those tables keep both (`lemma_mem_kept`).

use vstd::prelude::*;

use hv_hwspec::addr::{Perms, PhysAddr, PhysMem, frame_number};
use hv_hwspec::bits::mask;
use hv_hwspec::ept::{
    EptCaps, EptResult, EptTranslation, ept_entry_perms, ept_is_leaf, ept_levels, ept_phys_addr,
    ept_present, ept_walk, eptrta,
};
use hv_hwspec::table::{entry_addr, table_index};
use hv_hwspec::tlb::proofs::{
    lemma_fresh_cached_mapping, lemma_prefix_above, lemma_reaches, root_reaches,
};
use hv_hwspec::tlb::{
    CombinedCached, GuestPhysCached, InveptType, TlbContext, TlbState, combined_may_cache,
    ept_may_cache, ept_may_translate, ept_walk_reaches, invept, resume_from, tlb_evicts, tlb_fill,
    usable_for,
};

pub use crate::cache::written_within;

use super::Ept;
use super::proofs::{
    lemma_reaches_agree, lemma_reaches_covered, lemma_reaches_table, lemma_read,
    lemma_walk_from_agree, lemma_walk_mem,
};
use super::spec::{interp, walk_result};
use crate::format::{Entry, Format, MAX_PHYS};
use crate::table::proofs::{lemma_index, lemma_kept_or_dropped};
use crate::table::spec::{
    agrees, disciplined, empty_table, keeps_or_drops, step_ok, unvisited, visits, walk, walk_wf,
};

verus! {

/// Whether `eptp` locates a 4-level EPT, and `caps` lets hardware walk hv's tables with pages up
/// to `max_leaf` and frames below `max_phys`.
pub open spec fn eptp_ok(eptp: u64, caps: EptCaps, max_leaf: nat, max_phys: u64) -> bool {
    &&& ept_levels(eptp) == 4
    &&& 13 <= caps.maxphyaddr <= 52
    &&& max_phys <= 1u64 << caps.maxphyaddr
    &&& max_leaf <= 1 || caps.page_2m
    &&& max_leaf <= 2 || caps.page_1g
}

/// Whether every walk of memory `mem` from the EPT root that `eptp` locates reads only
/// well-formed entries of tables in it.
pub open spec fn walks_ok(
    mem: Map<u64, Seq<u64>>,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
) -> bool {
    forall|gpa: u64| #[trigger] walk_wf::<Ept>(mem, eptrta(eptp), 4, gpa, max_leaf, max_phys)
}

/// Whether a processor may have cached `c` from memory `mem` of hv's tables: a walk from the root
/// reaches it in physical memory that holds them.
pub open spec fn read_from(
    mem: Map<u64, Seq<u64>>,
    caps: EptCaps,
    eptp: u64,
    c: GuestPhysCached,
) -> bool {
    exists|pm: PhysMem| #[trigger] agrees(pm, mem) && root_reaches(pm, caps, eptp, c)
}

/// The table that a cached paging-structure entry references.
pub open spec fn target(c: GuestPhysCached) -> PhysAddr {
    c.entry & mask(51, 12)
}

/// Whether physical memory `pm` reads every entry of every table in `dead` as not present.
pub open spec fn dead_ok(pm: PhysMem, dead: Set<u64>) -> bool {
    forall|t: u64, gpa: u64, level: nat|
        dead.contains(t) ==> !ept_present(#[trigger] pm(entry_addr(t, gpa, level)))
}

/// Whether memory `mem` of hv's tables translates `gpa` to `t`: a walk from the root that `eptp`
/// locates finds the page, and `gpa` is within the 48 bits that 4-level EPT translates.
pub open spec fn translated(
    mem: Map<u64, Seq<u64>>,
    eptp: u64,
    gpa: u64,
    t: EptTranslation,
) -> bool {
    &&& gpa & mask(51, 48) == 0
    &&& walk_result(walk::<Ept>(mem, eptrta(eptp), 4, gpa)) == EptResult::Translated(t)
}

/// Whether a processor that walks memory `m` from the root that `eptp` locates translates `gpa`,
/// a guest-physical address below 2^52 as they architecturally are, to `t`: `translated`, by a walk
/// that reads only entries that a 4-level EPT with pages up to 1 GiB, below 2^52, can hold.
pub open spec fn walked(m: Map<u64, Seq<u64>>, eptp: u64, gpa: u64, t: EptTranslation) -> bool {
    &&& gpa < 0x10_0000_0000_0000
    &&& translated(m, eptp, gpa, t)
    &&& exists|max_leaf: nat, max_phys: u64|
        max_leaf <= 3 && max_phys <= MAX_PHYS && #[trigger] walk_wf::<Ept>(
            m,
            eptrta(eptp),
            4,
            gpa,
            max_leaf,
            max_phys,
        )
}

/// Whether what `tlb` caches with the EPTRTA of `eptp` is what a processor may cache of hv's EPT,
/// whose memories are `h`, at memory `n`, if it flushed the EPTRTA when memory `fi` was current
/// and the tables in `dead` have been dropped since: see the module's documentation.
pub open spec fn tlb_ok(
    tlb: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
) -> bool {
    &&& forall|c: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(c) && c.eptrta == eptrta(eptp) ==> {
            &&& exists|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, eptp, c)
            &&& !ept_is_leaf(c.entry, c.level) ==> read_from(h[n], caps, eptp, c) || dead.contains(
                target(c),
            )
        }
    &&& forall|c: CombinedCached| #[trigger]
        tlb.combined.contains(c) && c.eptrta == eptrta(eptp) ==> exists|
            k: int,
            gpa: u64,
            t: EptTranslation,
        |
            fi <= k <= n && #[trigger] translated(h[k], eptp, gpa, t) && frame_number(c.frame)
                == frame_number(ept_phys_addr(t, gpa)) && c.perms.within(t.perms)
}

/// What a processor may translate with a cache that `tlb_ok` describes, for `eptp`, is what some
/// memory from `fi` to `n` translates. It may walk memory `n`; resume from a mapping that it read
/// from such a memory, which translates as that memory's walk does; or resume below a link that
/// memory `n` still holds, as memory `n`'s walk does. A dropped table reads not present, so a walk
/// that resumes below it translates nothing.
pub proof fn lemma_translate(
    tlb: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    gpa: u64,
    t: EptTranslation,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        forall|k: int| fi <= k <= n ==> #[trigger] walks_ok(h[k], eptp, max_leaf, max_phys),
        tlb_ok(tlb, h, n, fi, dead, caps, eptp),
        agrees(pm, h[n]),
        dead_ok(pm, dead),
        ept_may_translate(pm, caps, tlb.guest_phys, eptp, gpa, EptResult::Translated(t)),
    ensures
        exists|k: int| fi <= k <= n && #[trigger] translated(h[k], eptp, gpa, t),
{
    let root = eptrta(eptp);
    if EptResult::Translated(t) == ept_walk(pm, caps, eptp, gpa) {
        assert(walks_ok(h[n], eptp, max_leaf, max_phys));
        assert(walk_wf::<Ept>(h[n], root, 4, gpa, max_leaf, max_phys));
        lemma_walk_mem(pm, caps, eptp, h[n], gpa, max_leaf, max_phys);
        assert(translated(h[n], eptp, gpa, t));
    } else {
        let c = choose|c: GuestPhysCached| #[trigger]
            tlb.guest_phys.contains(c) && usable_for(c, eptp, gpa) && EptResult::Translated(t)
                == resume_from(pm, caps, c, gpa);
        assert(tlb.guest_phys.contains(c));
        if ept_is_leaf(c.entry, c.level) {
            // A cached page translates as the walk of the memory that it came from.
            let k = choose|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, eptp, c);
            let pk = choose|pk: PhysMem| #[trigger]
                agrees(pk, h[k]) && root_reaches(pk, caps, eptp, c);
            let seen = choose|seen: u64|
                (ept_levels(eptp) == 5 || seen & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
                    pk,
                    caps,
                    seen,
                    ept_levels(eptp),
                    eptp,
                    Perms::all(),
                    c,
                );
            lemma_fresh_cached_mapping(pk, caps, eptp, seen, gpa, c);
            assert(walks_ok(h[k], eptp, max_leaf, max_phys));
            assert(walk_wf::<Ept>(h[k], root, 4, gpa, max_leaf, max_phys));
            lemma_walk_mem(pk, caps, eptp, h[k], gpa, max_leaf, max_phys);
            assert(translated(h[k], eptp, gpa, t));
        } else if dead.contains(target(c)) {
            // The walk below a dropped table reads an entry that isn't present.
            assert(!ept_present(pm(entry_addr(target(c), gpa, (c.level - 1) as nat))));
            assert(resume_from(pm, caps, c, gpa) == EptResult::Violation);
        } else {
            // The link is on a walk of memory `n`, so resuming below it is that walk.
            let pn = choose|pn: PhysMem| #[trigger]
                agrees(pn, h[n]) && root_reaches(pn, caps, eptp, c);
            let seen = choose|seen: u64|
                (ept_levels(eptp) == 5 || seen & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
                    pn,
                    caps,
                    seen,
                    ept_levels(eptp),
                    eptp,
                    Perms::all(),
                    c,
                );
            lemma_reaches(pn, caps, seen, 4, eptp, Perms::all(), c);
            lemma_reaches_covered(pn, caps, seen, gpa, 4, eptp, Perms::all(), c);
            lemma_fresh_cached_mapping(pn, caps, eptp, seen, gpa, c);
            assert(walks_ok(h[n], eptp, max_leaf, max_phys));
            assert(walk_wf::<Ept>(h[n], root, 4, gpa, max_leaf, max_phys));
            lemma_walk_mem(pn, caps, eptp, h[n], gpa, max_leaf, max_phys);
            hv_hwspec::bits::proofs::lemma_address_masks();
            let m = caps.maxphyaddr;
            assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
                requires
                    m <= 52,
            ;
            assert(root & 0x000f_ffff_ffff_f000 == root) by (bit_vector)
                requires
                    root % 0x1000 == 0,
                    root < 0x10_0000_0000_0000,
            ;
            assert(entry_addr(eptp, gpa, 4) == entry_addr(root, gpa, 4));
            assert(ept_walk_reaches(pn, caps, gpa, 4, root, Perms::all(), c));
            lemma_reaches_table(pn, caps, h[n], root, 4, gpa, Perms::all(), c, max_leaf, max_phys);
            lemma_walk_from_agree(
                pm,
                pn,
                caps,
                h[n],
                target(c),
                (c.level - 1) as nat,
                gpa,
                c.perms,
                max_leaf,
                max_phys,
            );
            assert(resume_from(pm, caps, c, gpa) == resume_from(pn, caps, c, gpa));
            assert(translated(h[n], eptp, gpa, t));
        }
    }
}

/// A walk that resumes below a link that memory `n` still holds reads only memory `n`'s tables,
/// so it goes the same in any two physical memories that hold memory `n`.
proof fn lemma_resume_kept(
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    pm2: PhysMem,
    c: GuestPhysCached,
    gpa: u64,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        0 <= n < h.len(),
        walks_ok(h[n], eptp, max_leaf, max_phys),
        read_from(h[n], caps, eptp, c),
        usable_for(c, eptp, gpa),
        !ept_is_leaf(c.entry, c.level),
        agrees(pm, h[n]),
        agrees(pm2, h[n]),
    ensures
        resume_from(pm, caps, c, gpa) == resume_from(pm2, caps, c, gpa),
{
    let root = eptrta(eptp);
    let pn = choose|pn: PhysMem| #[trigger] agrees(pn, h[n]) && root_reaches(pn, caps, eptp, c);
    let seen = choose|seen: u64|
        (ept_levels(eptp) == 5 || seen & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
            pn,
            caps,
            seen,
            ept_levels(eptp),
            eptp,
            Perms::all(),
            c,
        );
    lemma_reaches(pn, caps, seen, 4, eptp, Perms::all(), c);
    lemma_reaches_covered(pn, caps, seen, gpa, 4, eptp, Perms::all(), c);
    lemma_fresh_cached_mapping(pn, caps, eptp, seen, gpa, c);
    assert(walk_wf::<Ept>(h[n], root, 4, gpa, max_leaf, max_phys));
    lemma_walk_mem(pn, caps, eptp, h[n], gpa, max_leaf, max_phys);
    hv_hwspec::bits::proofs::lemma_address_masks();
    let m = caps.maxphyaddr;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
    assert(root & 0x000f_ffff_ffff_f000 == root) by (bit_vector)
        requires
            root % 0x1000 == 0,
            root < 0x10_0000_0000_0000,
    ;
    assert(entry_addr(eptp, gpa, 4) == entry_addr(root, gpa, 4));
    assert(ept_walk_reaches(pn, caps, gpa, 4, root, Perms::all(), c));
    lemma_reaches_table(pn, caps, h[n], root, 4, gpa, Perms::all(), c, max_leaf, max_phys);
    let (t, l) = (target(c), (c.level - 1) as nat);
    lemma_walk_from_agree(pm, pn, caps, h[n], t, l, gpa, c.perms, max_leaf, max_phys);
    lemma_walk_from_agree(pm2, pn, caps, h[n], t, l, gpa, c.perms, max_leaf, max_phys);
}

/// What a processor with a cache that `tlb_ok` describes may translate reads physical memory only
/// through hv's tables: a translation that it may make in physical memory `pm2`, it may make in
/// any `pm` that holds the same memory `n` and reads the same dropped tables as not present. Its
/// walk reads memory `n`, a cached page reads no memory, a walk below a link that memory `n` holds
/// reads memory `n` (`lemma_resume_kept`), and one below a dropped table translates nothing.
pub proof fn lemma_translate_kept(
    tlb: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    pm2: PhysMem,
    gpa: u64,
    t: EptTranslation,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        walks_ok(h[n], eptp, max_leaf, max_phys),
        tlb_ok(tlb, h, n, fi, dead, caps, eptp),
        agrees(pm, h[n]),
        agrees(pm2, h[n]),
        dead_ok(pm2, dead),
        ept_may_translate(pm2, caps, tlb.guest_phys, eptp, gpa, EptResult::Translated(t)),
    ensures
        ept_may_translate(pm, caps, tlb.guest_phys, eptp, gpa, EptResult::Translated(t)),
{
    if EptResult::Translated(t) == ept_walk(pm2, caps, eptp, gpa) {
        assert(walk_wf::<Ept>(h[n], eptrta(eptp), 4, gpa, max_leaf, max_phys));
        lemma_walk_mem(pm, caps, eptp, h[n], gpa, max_leaf, max_phys);
        lemma_walk_mem(pm2, caps, eptp, h[n], gpa, max_leaf, max_phys);
    } else {
        let c = choose|c: GuestPhysCached| #[trigger]
            tlb.guest_phys.contains(c) && usable_for(c, eptp, gpa) && EptResult::Translated(t)
                == resume_from(pm2, caps, c, gpa);
        assert(tlb.guest_phys.contains(c));
        if !ept_is_leaf(c.entry, c.level) {
            if dead.contains(target(c)) {
                assert(!ept_present(pm2(entry_addr(target(c), gpa, (c.level - 1) as nat))));
                assert(resume_from(pm2, caps, c, gpa) == EptResult::Violation);
            } else {
                lemma_resume_kept(h, n, caps, eptp, max_leaf, max_phys, pm, pm2, c, gpa);
            }
        }
        assert(EptResult::Translated(t) == resume_from(pm, caps, c, gpa));
    }
}

/// Evictions and invalidations only remove mappings, so they keep `tlb_ok`.
pub proof fn lemma_evict(
    pre: TlbState,
    post: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
)
    requires
        tlb_evicts(pre, post),
        tlb_ok(pre, h, n, fi, dead, caps, eptp),
    ensures
        tlb_ok(post, h, n, fi, dead, caps, eptp),
{
    assert(forall|c: GuestPhysCached| #[trigger]
        post.guest_phys.contains(c) ==> pre.guest_phys.contains(c));
    assert(forall|c: CombinedCached| #[trigger]
        post.combined.contains(c) ==> pre.combined.contains(c));
}

/// After INVEPT for `eptp`, a processor caches nothing with its EPTRTA, so `tlb_ok` holds from
/// any memory on.
pub proof fn lemma_invept(
    pre: TlbState,
    post: TlbState,
    kind: InveptType,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
)
    requires
        invept(pre, post, kind, eptp),
    ensures
        tlb_ok(post, h, n, fi, dead, caps, eptp),
{
}

/// The root that `eptp` locates, in hv's walks: its address, within the bits that a 4-level walk
/// reads, so that a walk from `eptp` reads the entries that a walk from the root reads.
proof fn lemma_root(
    eptp: u64,
    caps: EptCaps,
    mem: Map<u64, Seq<u64>>,
    gpa: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        walk_wf::<Ept>(mem, eptrta(eptp), 4, gpa, max_leaf, max_phys),
    ensures
        entry_addr(eptp, gpa, 4) == entry_addr(eptrta(eptp), gpa, 4),
{
    let root = eptrta(eptp);
    hv_hwspec::bits::proofs::lemma_address_masks();
    let m = caps.maxphyaddr;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
    assert(root & 0x000f_ffff_ffff_f000 == root) by (bit_vector)
        requires
            root % 0x1000 == 0,
            root < 0x10_0000_0000_0000,
    ;
}

/// A walk that reaches cached link `d` for `gpa`, and that reaches cached mapping `c` below `d`,
/// reaches `c` from where it started.
proof fn lemma_reaches_below(
    pm: PhysMem,
    caps: EptCaps,
    gpa: u64,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    d: GuestPhysCached,
    c: GuestPhysCached,
)
    requires
        ept_walk_reaches(pm, caps, gpa, level, table, perms, d),
        !ept_is_leaf(d.entry, d.level),
        ept_walk_reaches(pm, caps, gpa, (d.level - 1) as nat, target(d), d.perms, c),
    ensures
        ept_walk_reaches(pm, caps, gpa, level, table, perms, c),
    decreases level,
{
    lemma_reaches(pm, caps, gpa, level, table, perms, d);
    lemma_reaches(pm, caps, gpa, (d.level - 1) as nat, target(d), d.perms, c);
    if level > d.level {
        let entry = pm(entry_addr(table, gpa, level));
        lemma_reaches_below(
            pm,
            caps,
            gpa,
            (level - 1) as nat,
            entry & mask(51, 12),
            perms.and(ept_entry_perms(entry)),
            d,
            c,
        );
    }
}

/// With a cache that `tlb_ok` describes, a processor running with `eptp` may cache only mappings
/// that a walk of memory `n` from the root reaches: a walk of physical memory reaches them there,
/// and so does one that resumes below a link that memory `n` still holds. One that resumes below a
/// dropped table reaches nothing.
proof fn lemma_fill_reaches(
    pre: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    c: GuestPhysCached,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        walks_ok(h[n], eptp, max_leaf, max_phys),
        tlb_ok(pre, h, n, fi, dead, caps, eptp),
        agrees(pm, h[n]),
        dead_ok(pm, dead),
        ept_may_cache(pm, caps, pre.guest_phys, eptp, c),
    ensures
        root_reaches(pm, caps, eptp, c),
{
    let root = eptrta(eptp);
    if !exists|gpa: u64|
        (ept_levels(eptp) == 5 || gpa & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
            pm,
            caps,
            gpa,
            ept_levels(eptp),
            eptp,
            Perms::all(),
            c,
        ) {
        let (gpa, d) = choose|gpa: u64, d: GuestPhysCached|
            #![trigger pre.guest_phys.contains(d), usable_for(d, eptp, gpa)]
            pre.guest_phys.contains(d) && usable_for(d, eptp, gpa) && !ept_is_leaf(d.entry, d.level)
                && ept_walk_reaches(
                pm,
                caps,
                gpa,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
                c,
            );
        assert(pre.guest_phys.contains(d));
        if dead.contains(target(d)) {
            assert(!ept_present(pm(entry_addr(target(d), gpa, (d.level - 1) as nat))));
        } else {
            let pd = choose|pd: PhysMem| #[trigger]
                agrees(pd, h[n]) && root_reaches(pd, caps, eptp, d);
            let seen = choose|seen: u64|
                (ept_levels(eptp) == 5 || seen & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
                    pd,
                    caps,
                    seen,
                    ept_levels(eptp),
                    eptp,
                    Perms::all(),
                    d,
                );
            assert(walk_wf::<Ept>(h[n], root, 4, seen, max_leaf, max_phys));
            assert(walk_wf::<Ept>(h[n], root, 4, gpa, max_leaf, max_phys));
            lemma_root(eptp, caps, h[n], seen, max_leaf, max_phys);
            lemma_root(eptp, caps, h[n], gpa, max_leaf, max_phys);
            assert(ept_walk_reaches(pd, caps, seen, 4, root, Perms::all(), d));
            lemma_reaches_agree(
                pd,
                pm,
                caps,
                h[n],
                root,
                4,
                seen,
                Perms::all(),
                d,
                max_leaf,
                max_phys,
            );
            lemma_reaches(pm, caps, seen, 4, root, Perms::all(), d);
            lemma_reaches_covered(pm, caps, seen, gpa, 4, root, Perms::all(), d);
            lemma_reaches_below(pm, caps, gpa, 4, root, Perms::all(), d, c);
            assert(ept_walk_reaches(pm, caps, gpa, 4, eptp, Perms::all(), c));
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

/// A fill keeps `tlb_ok`: a processor that runs with `eptp` caches a mapping that a walk of the
/// current memory reaches, or a combined mapping of a translation that a memory since its flush
/// gives (`lemma_translate`). One that runs with another EPTRTA caches nothing with this one.
pub proof fn lemma_fill(
    pre: TlbState,
    post: TlbState,
    ctx: TlbContext,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        forall|k: int| fi <= k <= n ==> #[trigger] walks_ok(h[k], eptp, max_leaf, max_phys),
        tlb_ok(pre, h, n, fi, dead, caps, eptp),
        agrees(pm, h[n]),
        dead_ok(pm, dead),
        ctx.eptp == eptp || eptrta(ctx.eptp) != eptrta(eptp),
        tlb_fill(pm, caps, ctx, pre, post),
    ensures
        tlb_ok(post, h, n, fi, dead, caps, eptp),
{
    assert(walks_ok(h[n], eptp, max_leaf, max_phys));
    if exists|c: GuestPhysCached| #[trigger]
        ept_may_cache(pm, caps, pre.guest_phys, ctx.eptp, c) && post == (TlbState {
            guest_phys: pre.guest_phys.insert(c),
            ..pre
        }) {
        let c = choose|c: GuestPhysCached| #[trigger]
            ept_may_cache(pm, caps, pre.guest_phys, ctx.eptp, c) && post == (TlbState {
                guest_phys: pre.guest_phys.insert(c),
                ..pre
            });
        if c.eptrta == eptrta(eptp) {
            lemma_fill_reaches(pre, h, n, fi, dead, caps, eptp, max_leaf, max_phys, pm, c);
            assert(read_from(h[n], caps, eptp, c));
        }
        assert forall|e: GuestPhysCached| #[trigger]
            post.guest_phys.contains(e) && e.eptrta == eptrta(eptp) implies {
            &&& exists|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, eptp, e)
            &&& !ept_is_leaf(e.entry, e.level) ==> read_from(h[n], caps, eptp, e) || dead.contains(
                target(e),
            )
        } by {
            if e == c {
                assert(read_from(h[n], caps, eptp, e));
            } else {
                assert(pre.guest_phys.contains(e));
            }
        }
    } else {
        let cc = choose|cc: CombinedCached| #[trigger]
            combined_may_cache(pm, caps, pre, ctx, cc) && post == (TlbState {
                combined: pre.combined.insert(cc),
                ..pre
            });
        assert forall|e: CombinedCached| #[trigger]
            post.combined.contains(e) && e.eptrta == eptrta(eptp) implies exists|
            k: int,
            gpa: u64,
            t: EptTranslation,
        |
            fi <= k <= n && #[trigger] translated(h[k], eptp, gpa, t) && frame_number(e.frame)
                == frame_number(ept_phys_addr(t, gpa)) && e.perms.within(t.perms) by {
            if e == cc {
                let (gpa, t) = choose|gpa: u64, t: EptTranslation| #[trigger]
                    ept_may_translate(
                        pm,
                        caps,
                        pre.guest_phys,
                        ctx.eptp,
                        gpa,
                        EptResult::Translated(t),
                    ) && frame_number(cc.frame) == frame_number(ept_phys_addr(t, gpa))
                        && cc.perms.within(t.perms);
                lemma_translate(pre, h, n, fi, dead, caps, eptp, max_leaf, max_phys, pm, gpa, t);
                let k = choose|k: int| fi <= k <= n && #[trigger] translated(h[k], eptp, gpa, t);
                assert(translated(h[k], eptp, gpa, t));
            } else {
                assert(pre.combined.contains(e));
            }
        }
    }
}

/// A walk of `gpa` from `table` in memory `m` that reaches cached link `c` reaches it in memory
/// `m2` too, if the change from `m` to `m2` keeps the tables that the walk reads. Otherwise the
/// change dropped the table that `c` references: the walk visits it in `m`, and no walk from `root`
/// reaches it in `m2`.
proof fn lemma_link_kept(
    pm: PhysMem,
    pm2: PhysMem,
    caps: EptCaps,
    m: Map<u64, Seq<u64>>,
    m2: Map<u64, Seq<u64>>,
    root: u64,
    levels: nat,
    table: u64,
    level: nat,
    gpa: u64,
    perms: Perms,
    c: GuestPhysCached,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Ept>(m, table, level, gpa, max_leaf, max_phys),
        agrees(pm, m),
        agrees(pm2, m2),
        13 <= caps.maxphyaddr <= 52,
        max_phys <= 1u64 << caps.maxphyaddr,
        max_leaf <= 1 || caps.page_2m,
        max_leaf <= 2 || caps.page_1g,
        keeps_or_drops::<Ept>(m, m2, root, levels, table, level, gpa),
        ept_walk_reaches(pm, caps, gpa, level, table, perms, c),
        !ept_is_leaf(c.entry, c.level),
    ensures
        ept_walk_reaches(pm2, caps, gpa, level, table, perms, c) || visits::<Ept>(
            m,
            table,
            level,
            gpa,
            target(c),
        ) && unvisited::<Ept>(m2, root, levels, target(c)),
    decreases level,
{
    lemma_reaches(pm, caps, gpa, level, table, perms, c);
    lemma_read(pm, caps, m, table, level, gpa, max_leaf, max_phys);
    let i = table_index(gpa, level);
    let e = m[table][i as int];
    if let Entry::Table { addr } = interp(e, level) {
        if m2.contains_key(table) && m2[table][i as int] == e && keeps_or_drops::<Ept>(
            m,
            m2,
            root,
            levels,
            addr,
            (level - 1) as nat,
            gpa,
        ) {
            // The change keeps the entry, which physical memory holds after it too.
            let mp = caps.maxphyaddr;
            assert(1u64 << mp <= 0x10_0000_0000_0000u64) by (bit_vector)
                requires
                    mp <= 52,
            ;
            crate::table::proofs::lemma_index(gpa, level);
            crate::x64::proofs::lemma_entry_addr(table, gpa, level);
            assert(pm2(entry_addr(table, gpa, level)) == e);
            if level > c.level {
                let below = perms.and(ept_entry_perms(e));
                lemma_link_kept(
                    pm,
                    pm2,
                    caps,
                    m,
                    m2,
                    root,
                    levels,
                    addr,
                    (level - 1) as nat,
                    gpa,
                    below,
                    c,
                    max_leaf,
                    max_phys,
                );
            }
        } else if level > c.level {
            // A dropped table is empty, but the walk reads a present entry in it.
            assert(ept_walk_reaches(
                pm,
                caps,
                gpa,
                (level - 1) as nat,
                addr,
                perms.and(ept_entry_perms(e)),
                c,
            ));
            lemma_read(pm, caps, m, addr, (level - 1) as nat, gpa, max_leaf, max_phys);
            crate::table::proofs::lemma_index(gpa, (level - 1) as nat);
            assert(!(interp(
                m[addr][table_index(gpa, (level - 1) as nat) as int],
                (level - 1) as nat,
            ) is Absent));
        } else {
            assert(visits::<Ept>(m, addr, (level - 1) as nat, gpa, target(c)));
        }
    }
}

/// hv's change from memory `n` to memory `n + 1`, which keeps what `step_ok` says, keeps `tlb_ok`
/// once `dead2` takes the tables that the change drops: each link that it keeps is still on a
/// walk, and each other one references a dropped table. `pm2` is physical memory after the change.
pub proof fn lemma_step(
    tlb: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    dead2: Set<u64>,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    pm2: PhysMem,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        0 <= fi <= n,
        n + 1 < h.len(),
        walks_ok(h[n], eptp, max_leaf, max_phys),
        step_ok::<Ept>(h, n, eptrta(eptp), 4, max_leaf, max_phys),
        tlb_ok(tlb, h, n, fi, dead, caps, eptp),
        agrees(pm2, h[n + 1]),
        dead <= dead2,
        forall|gpa: u64, t: u64| #[trigger]
            visits::<Ept>(h[n], eptrta(eptp), 4, gpa, t) && unvisited::<Ept>(
                h[n + 1],
                eptrta(eptp),
                4,
                t,
            ) ==> dead2.contains(t),
    ensures
        tlb_ok(tlb, h, n + 1, fi, dead2, caps, eptp),
{
    let root = eptrta(eptp);
    reveal(step_ok);
    assert forall|c: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(c) && c.eptrta == eptrta(eptp) implies {
        &&& exists|k: int| fi <= k <= n + 1 && #[trigger] read_from(h[k], caps, eptp, c)
        &&& !ept_is_leaf(c.entry, c.level) ==> read_from(h[n + 1], caps, eptp, c) || dead2.contains(
            target(c),
        )
    } by {
        let k = choose|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, eptp, c);
        assert(read_from(h[k], caps, eptp, c));
        if !ept_is_leaf(c.entry, c.level) && !dead.contains(target(c)) {
            let pn = choose|pn: PhysMem| #[trigger]
                agrees(pn, h[n]) && root_reaches(pn, caps, eptp, c);
            let seen = choose|seen: u64|
                (ept_levels(eptp) == 5 || seen & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
                    pn,
                    caps,
                    seen,
                    ept_levels(eptp),
                    eptp,
                    Perms::all(),
                    c,
                );
            assert(walk_wf::<Ept>(h[n], root, 4, seen, max_leaf, max_phys));
            lemma_root(eptp, caps, h[n], seen, max_leaf, max_phys);
            assert(ept_walk_reaches(pn, caps, seen, 4, root, Perms::all(), c));
            assert(keeps_or_drops::<Ept>(h[n], h[n + 1], root, 4, root, 4, seen));
            lemma_link_kept(
                pn,
                pm2,
                caps,
                h[n],
                h[n + 1],
                root,
                4,
                root,
                4,
                seen,
                Perms::all(),
                c,
                max_leaf,
                max_phys,
            );
            if ept_walk_reaches(pm2, caps, seen, 4, root, Perms::all(), c) {
                assert(ept_walk_reaches(pm2, caps, seen, 4, eptp, Perms::all(), c));
                assert(root_reaches(pm2, caps, eptp, c));
                assert(read_from(h[n + 1], caps, eptp, c));
            } else {
                assert(dead2.contains(target(c)));
            }
        }
    }
    assert forall|e: CombinedCached| #[trigger]
        tlb.combined.contains(e) && e.eptrta == eptrta(eptp) implies exists|
        k: int,
        gpa: u64,
        t: EptTranslation,
    |
        fi <= k <= n + 1 && #[trigger] translated(h[k], eptp, gpa, t) && frame_number(e.frame)
            == frame_number(ept_phys_addr(t, gpa)) && e.perms.within(t.perms) by {
        let (k, gpa, t) = choose|k: int, gpa: u64, t: EptTranslation|
            fi <= k <= n && #[trigger] translated(h[k], eptp, gpa, t) && frame_number(e.frame)
                == frame_number(ept_phys_addr(t, gpa)) && e.perms.within(t.perms);
        assert(translated(h[k], eptp, gpa, t));
    }
}

/// Once no memory since a processor's flush has a walk that reaches table `t`, the processor
/// caches no link to `t`, so `t` can leave `dead`.
pub proof fn lemma_release(
    tlb: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    t: u64,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        forall|k: int| fi <= k <= n ==> #[trigger] walks_ok(h[k], eptp, max_leaf, max_phys),
        tlb_ok(tlb, h, n, fi, dead, caps, eptp),
        forall|k: int| fi <= k <= n ==> #[trigger] unvisited::<Ept>(h[k], eptrta(eptp), 4, t),
    ensures
        tlb_ok(tlb, h, n, fi, dead.remove(t), caps, eptp),
{
    let root = eptrta(eptp);
    assert forall|c: GuestPhysCached| #[trigger]
        tlb.guest_phys.contains(c) && c.eptrta == eptrta(eptp) && !ept_is_leaf(
            c.entry,
            c.level,
        ) implies target(c) != t by {
        let k = choose|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, eptp, c);
        let pk = choose|pk: PhysMem| #[trigger] agrees(pk, h[k]) && root_reaches(pk, caps, eptp, c);
        let seen = choose|seen: u64|
            (ept_levels(eptp) == 5 || seen & mask(51, 48) == 0) && #[trigger] ept_walk_reaches(
                pk,
                caps,
                seen,
                ept_levels(eptp),
                eptp,
                Perms::all(),
                c,
            );
        assert(walks_ok(h[k], eptp, max_leaf, max_phys));
        assert(walk_wf::<Ept>(h[k], root, 4, seen, max_leaf, max_phys));
        lemma_root(eptp, caps, h[k], seen, max_leaf, max_phys);
        assert(ept_walk_reaches(pk, caps, seen, 4, root, Perms::all(), c));
        lemma_reaches_table(pk, caps, h[k], root, 4, seen, Perms::all(), c, max_leaf, max_phys);
        assert(unvisited::<Ept>(h[k], root, 4, t));
    }
}

/// A table that hv's change from memory `n` to memory `n + 1` drops reads as not present in
/// physical memory that holds memory `n + 1`: the change leaves it as it was, empty. So `dead`
/// may take it (`lemma_step`), until something writes it, which only a change that takes frames
/// may do once the next change gives it up (`step_ok`).
pub proof fn lemma_dropped(
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    root: u64,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    gpa: u64,
    t: u64,
)
    requires
        0 <= n,
        n + 1 < h.len(),
        max_phys <= MAX_PHYS,
        walk_wf::<Ept>(h[n], root, 4, gpa, max_leaf, max_phys),
        step_ok::<Ept>(h, n, root, 4, max_leaf, max_phys),
        visits::<Ept>(h[n], root, 4, gpa, t),
        unvisited::<Ept>(h[n + 1], root, 4, t),
        agrees(pm, h[n + 1]),
    ensures
        dead_ok(pm, set![t]),
{
    reveal(step_ok);
    assert(keeps_or_drops::<Ept>(h[n], h[n + 1], root, 4, root, 4, gpa));
    lemma_kept_or_dropped::<Ept>(h[n], h[n + 1], root, 4, root, 4, gpa, t, max_leaf, max_phys);
    assert(!visits::<Ept>(h[n + 1], root, 4, gpa, t));
    let l = choose|l: nat| #[trigger] empty_table::<Ept>(h[n], t, l);
    assert(t & ((u64::MAX >> 12u64) & (u64::MAX << 12u64)) == t) by (bit_vector)
        requires
            t % 0x1000 == 0,
            t < 0x10_0000_0000_0000,
    ;
    assert(mask(51, 12) == (u64::MAX >> 12u64) & (u64::MAX << 12u64));
    assert forall|x: u64, v: u64, level: nat| set![t].contains(x) implies !ept_present(
        #[trigger] pm(entry_addr(x, v, level)),
    ) by {
        let i = table_index(v, level);
        lemma_index(v, level);
        assert(entry_addr(t, v, level) == t | (i << 3));
        assert(pm(t | (i << 3)) == h[n + 1][t][i as int]);
        assert(Ept::interp(h[n][t][i as int], l) is Absent);
    }
}

/// Writes to frames that hold no table of memory `mem` and no table in `dead` keep what fills
/// need of physical memory: it still holds `mem`, and still reads the tables in `dead` as not
/// present. A guest's or a device's write is such a write when every table is in a frame of hv's,
/// which no address space or device domain translates to (T2).
pub proof fn lemma_mem_kept(
    pm: PhysMem,
    pm2: PhysMem,
    mem: Map<u64, Seq<u64>>,
    dead: Set<u64>,
    written: spec_fn(u64) -> bool,
)
    requires
        agrees(pm, mem),
        dead_ok(pm, dead),
        written_within(pm, pm2, written),
        forall|t: u64| #[trigger] mem.contains_key(t) ==> t % 0x1000 == 0 && !written(t >> 12),
        forall|t: u64| #[trigger]
            dead.contains(t) ==> t % 0x1000 == 0 && t < MAX_PHYS && !written(t >> 12),
    ensures
        agrees(pm2, mem),
        dead_ok(pm2, dead),
{
    assert forall|t: u64, i: u64|
        #![trigger mem[t][i as int]]
        mem.contains_key(t) && i < 512 implies pm2(t | (i << 3)) == mem[t][i as int] by {
        assert((t | (i << 3)) >> 12 == t >> 12) by (bit_vector)
            requires
                t % 0x1000 == 0,
                i < 512,
        ;
        assert(pm(t | (i << 3)) == mem[t][i as int]);
    }
    assert(mask(51, 12) == (u64::MAX >> 12u64) & (u64::MAX << 12u64));
    assert forall|t: u64, gpa: u64, level: nat| dead.contains(t) implies !ept_present(
        #[trigger] pm2(entry_addr(t, gpa, level)),
    ) by {
        let i = table_index(gpa, level);
        lemma_index(gpa, level);
        assert(((t & ((u64::MAX >> 12u64) & (u64::MAX << 12u64))) | (i << 3)) >> 12 == t >> 12)
            by (bit_vector)
            requires
                t % 0x1000 == 0,
                t < 0x10_0000_0000_0000,
                i < 512,
        ;
        assert(!ept_present(pm(entry_addr(t, gpa, level))));
    }
}

/// Every memory of a history that's disciplined from `s`, from `s` on, has walks that read only
/// well-formed entries, from the root that `eptp` locates.
pub proof fn lemma_walks(
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    k: int,
)
    requires
        disciplined::<Ept>(h, s, eptrta(eptp), 4, max_leaf, max_phys),
        s <= k < h.len(),
    ensures
        walks_ok(h[k], eptp, max_leaf, max_phys),
{
    reveal(disciplined);
    if k > s {
        assert(step_ok::<Ept>(h, k - 1, eptrta(eptp), 4, max_leaf, max_phys));
        reveal(step_ok);
        assert(h[(k - 1) + 1] == h[k]);
    }
}

/// Whether hv's change from memory `k` of history `h` to memory `k + 1` drops table `t`: a walk
/// from `root` reaches it in memory `k`, and none does in memory `k + 1`. It's the table engine's
/// `dropped` for 4-level EPT, so what's stated generically over a nested format holds of it.
pub open spec fn dropped(h: Seq<Map<u64, Seq<u64>>>, k: int, root: u64, t: u64) -> bool {
    crate::table::spec::dropped::<Ept>(h, k, root, 4, t)
}

/// hv's changes from memory `n` to memory `n2` of a history that's disciplined from `s` keep
/// `tlb_ok` for a cache that nothing else changes meanwhile, once `dead2` takes the tables that
/// they drop: `lemma_step` for each of them. `pms(k)` is physical memory while memory `k` is
/// current. A processor's fills and evictions between two changes keep `tlb_ok` at the memory
/// current then (`lemma_fill`, `lemma_evict`), so `tlb_ok` holds, change after change, for what
/// it really caches.
pub proof fn lemma_steps(
    tlb: TlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    n: int,
    n2: int,
    fi: int,
    dead: Set<u64>,
    dead2: Set<u64>,
    caps: EptCaps,
    eptp: u64,
    max_leaf: nat,
    max_phys: u64,
    pms: spec_fn(int) -> PhysMem,
)
    requires
        eptp_ok(eptp, caps, max_leaf, max_phys),
        disciplined::<Ept>(h, s, eptrta(eptp), 4, max_leaf, max_phys),
        s <= n <= n2 < h.len(),
        0 <= fi <= n,
        tlb_ok(tlb, h, n, fi, dead, caps, eptp),
        forall|k: int| n < k <= n2 ==> agrees(#[trigger] pms(k), h[k]),
        dead <= dead2,
        forall|k: int, t: u64|
            n <= k < n2 && #[trigger] dropped(h, k, eptrta(eptp), t) ==> dead2.contains(t),
    ensures
        tlb_ok(tlb, h, n2, fi, dead2, caps, eptp),
    decreases n2 - n,
{
    let root = eptrta(eptp);
    if n < n2 {
        lemma_walks(h, s, eptp, max_leaf, max_phys, n);
        reveal(disciplined);
        assert(step_ok::<Ept>(h, n, root, 4, max_leaf, max_phys));
        assert forall|gpa: u64, t: u64| #[trigger]
            visits::<Ept>(h[n], root, 4, gpa, t) && unvisited::<Ept>(
                h[n + 1],
                root,
                4,
                t,
            ) implies dead2.contains(t) by {
            assert(dropped(h, n, root, t));
        }
        lemma_step(tlb, h, n, fi, dead, dead2, caps, eptp, max_leaf, max_phys, pms(n + 1));
        lemma_steps(tlb, h, s, n + 1, n2, fi, dead2, dead2, caps, eptp, max_leaf, max_phys, pms);
    } else {
        assert forall|c: GuestPhysCached| #[trigger]
            tlb.guest_phys.contains(c) && c.eptrta == root && !ept_is_leaf(
                c.entry,
                c.level,
            ) implies read_from(h[n2], caps, eptp, c) || dead2.contains(target(c)) by {}
    }
}

} // verus!
