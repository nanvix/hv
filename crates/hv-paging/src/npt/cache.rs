// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a processor may cache and translate of an NPT of hv's while hv changes its tables (T4's
//! O1), against hv-hwspec's model of what a processor caches under SVM (`svm::tlb`), as
//! `ept::cache` says of EPT's.
//!
//! A nested mapping (`NestedCached`) is the state of a nested walk after it read an entry: a leaf
//! is a nested translation, and any other entry a link, below which later walks may resume,
//! reading memory as it is when they do. A guest-linear mapping (`LinearCached`) reaches a frame
//! that a nested translation gave.
//!
//! `tlb_ok` says what a processor holds under the root that N_CR3 names, since it flushed the root
//! when memory `fi` was current, now that memory `n` is:
//! - every nested mapping was read from a memory from `fi` to `n`;
//! - every link is still on a walk of memory `n`, or references a table in `dead`, which hv
//!   dropped and which reads not present;
//! - every guest-linear mapping reaches a frame that a memory from `fi` to `n` translates some
//!   address to.
//!
//! Then whatever the processor may translate through what it holds there is what one of those
//! memories translates (`lemma_translate`), alike in any physical memory that holds memory `n` and
//! reads the tables in `dead` as not present (`lemma_translate_kept`), and evictions and fills keep
//! `tlb_ok` (`lemma_evict`, `lemma_fill`). So do hv's changes, which keep what `step_ok` says, once
//! `dead` takes the tables that they drop (`lemma_step`, and `lemma_steps` for a call's changes),
//! which read as not present (`lemma_dropped`). A dropped table leaves `dead` once no memory since
//! the flush links it (`lemma_release`). Writes to frames that hold none of those tables keep what
//! fills need of physical memory (`lemma_mem_kept`). What a processor translates through a memory
//! is what hv's walk of it finds (`walked`, `lemma_translated_walk`), and its own walks, which may
//! set accessed and dirty bits (hv-hwspec's `npt_walk_may_write`), leave hv's tables as they are
//! (`lemma_walk_write`). Which mappings are under a root is the ASID pool's to say (hv-svm's
//! `Caches::under`), so `tlb_ok` reads no tag; what a processor may use under a root it walks from
//! (`lemma_used`, `lemma_linear`) is what SVM's instance of T4's cache model reads.

use vstd::prelude::*;

use hv_hwspec::addr::{Perms, PhysAddr, PhysMem, frame_number};
use hv_hwspec::bits::mask;
use hv_hwspec::svm::npt::{
    NptCaps, NptResult, NptTranslation, npt_ad_update, npt_entry_perms, npt_is_leaf, npt_levels,
    npt_phys_addr, npt_present, npt_reach, npt_walk, npt_walk_reads,
};
use hv_hwspec::svm::tlb::proofs::{
    lemma_npt_fresh_cached_mapping, lemma_npt_reaches, npt_root_reaches,
};
use hv_hwspec::svm::tlb::{
    LinearCached, NestedCached, SvmTlbContext, SvmTlbState, linear_may_cache, nested_usable,
    npt_may_cache, npt_may_translate, npt_resume_from, npt_walk_may_read, npt_walk_may_write,
    npt_walk_reaches, svm_tlb_evicts, svm_tlb_fill,
};
use hv_hwspec::table::{entry_addr, table_index};

use super::Npt;
use super::proofs::reach::{
    lemma_reaches_agree, lemma_reaches_covered, lemma_reaches_table, lemma_read,
    lemma_walk_from_agree, lemma_walk_mem,
};
use super::proofs::{lemma_preset_from, lemma_translation};
use super::spec::{interp, perms, walk_result};
use crate::cache::{lemma_walks, walks_ok, written_within};
use crate::format::{Entry, Format, MAX_PHYS};
use crate::table::proofs::{lemma_index, lemma_kept_or_dropped, lemma_walk_leaf};
use crate::table::spec::{
    agrees, disciplined, dropped, empty_table, keeps_or_drops, step_ok, translates, unvisited,
    visits, walk, walk_wf,
};

verus! {

/// The root table that N_CR3 `ncr3` names: its bits 51:12 (APM Vol. 2 §15.25.4).
pub open spec fn ncr3_root(ncr3: u64) -> u64 {
    ncr3 & mask(51, 12)
}

/// Whether hardware walks hv's tables from N_CR3 with 4 levels, and `caps` let it walk them with
/// pages at levels up to `max_leaf` and frames below `max_phys`, as hv builds them.
pub open spec fn ncr3_ok(caps: NptCaps, max_leaf: nat, max_phys: u64) -> bool {
    &&& npt_levels(caps) == 4
    &&& 13 <= caps.phys_width <= 52
    &&& max_phys <= 1u64 << caps.phys_width
    &&& max_leaf <= 2 || caps.page_1g
    &&& caps.nxe
}

/// Whether a processor may have cached nested mapping `c` from memory `mem` of hv's tables: a
/// nested walk from N_CR3 `ncr3` reaches it in physical memory that holds them.
pub open spec fn read_from(
    mem: Map<u64, Seq<u64>>,
    caps: NptCaps,
    ncr3: u64,
    c: NestedCached,
) -> bool {
    exists|pm: PhysMem| #[trigger] agrees(pm, mem) && npt_root_reaches(pm, caps, ncr3, c)
}

/// The table that a cached link references.
pub open spec fn target(c: NestedCached) -> PhysAddr {
    c.entry & mask(51, 12)
}

/// Whether physical memory `pm` reads every entry of every table in `dead` as not present.
pub open spec fn dead_ok(pm: PhysMem, dead: Set<u64>) -> bool {
    forall|t: u64, gpa: u64, level: nat|
        dead.contains(t) ==> !npt_present(#[trigger] pm(entry_addr(t, gpa, level)))
}

/// Whether memory `mem` of hv's tables translates `gpa` to `t`: a nested walk from the root that
/// N_CR3 `ncr3` names finds the page, and `gpa` is within the 48 bits that a 4-level walk reads.
pub open spec fn translated(
    mem: Map<u64, Seq<u64>>,
    ncr3: u64,
    gpa: u64,
    t: NptTranslation,
) -> bool {
    &&& gpa < 0x1_0000_0000_0000
    &&& walk_result(walk::<Npt>(mem, ncr3_root(ncr3), 4, gpa)) == NptResult::Translated(t)
}

/// Whether a processor that walks memory `m` of hv's tables from N_CR3 `ncr3` translates `gpa`
/// to `t`: `translated`, by a walk that reads only entries that a 4-level NPT with pages up to
/// 1 GiB, below 2^52, can hold.
pub open spec fn walked(m: Map<u64, Seq<u64>>, ncr3: u64, gpa: u64, t: NptTranslation) -> bool {
    &&& translated(m, ncr3, gpa, t)
    &&& exists|max_leaf: nat, max_phys: u64|
        max_leaf <= 3 && max_phys <= MAX_PHYS && #[trigger] walk_wf::<Npt>(
            m,
            ncr3_root(ncr3),
            4,
            gpa,
            max_leaf,
            max_phys,
        )
}

/// Whether what `tlb` holds, what a processor holds under the root that N_CR3 `ncr3` names, is
/// what it may cache of hv's NPT, whose memories are `h`, at memory `n`, if it flushed the root
/// when memory `fi` was current and the tables in `dead` have been dropped since: see the module's
/// documentation.
pub open spec fn tlb_ok(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    ncr3: u64,
) -> bool {
    &&& forall|c: NestedCached| #[trigger]
        tlb.nested.contains(c) ==> {
            &&& exists|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, ncr3, c)
            &&& !npt_is_leaf(c.entry, c.level) ==> read_from(h[n], caps, ncr3, c) || dead.contains(
                target(c),
            )
        }
    &&& forall|c: LinearCached| #[trigger]
        tlb.linear.contains(c) ==> exists|k: int, gpa: u64, t: NptTranslation|
            fi <= k <= n && #[trigger] translated(h[k], ncr3, gpa, t) && frame_number(c.frame)
                == frame_number(npt_phys_addr(t, gpa)) && c.perms.within(t.perms)
}

/// A guest-physical address within a 4-level nested walk's reach is below 2^48.
pub proof fn lemma_reach(caps: NptCaps, gpa: u64)
    requires
        npt_levels(caps) == 4,
        gpa >> npt_reach(caps) == 0,
    ensures
        gpa < 0x1_0000_0000_0000,
{
    assert(npt_reach(caps) == 48);
    assert(gpa >> 48u64 == 0 ==> gpa < 0x1_0000_0000_0000) by (bit_vector);
}

/// The frames of hv's tables that hardware walks are below `MAX_PHYS`.
pub proof fn lemma_bound(caps: NptCaps, max_leaf: nat, max_phys: u64)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
    ensures
        max_phys <= MAX_PHYS,
{
    let m = caps.phys_width;
    assert(1u64 << m <= 0x10_0000_0000_0000u64) by (bit_vector)
        requires
            m <= 52,
    ;
}

/// The first entry that a nested walk from N_CR3 `ncr3` reads is the one that a walk from the root
/// table that it names reads.
proof fn lemma_root_addr(ncr3: u64, gpa: u64)
    ensures
        entry_addr(ncr3, gpa, 4) == entry_addr(ncr3_root(ncr3), gpa, 4),
{
    let root = ncr3_root(ncr3);
    hv_hwspec::bits::proofs::lemma_address_masks();
    assert(root & 0x000f_ffff_ffff_f000 == ncr3 & 0x000f_ffff_ffff_f000) by (bit_vector)
        requires
            root == ncr3 & 0x000f_ffff_ffff_f000,
    ;
    assert(entry_addr(ncr3, gpa, 4) == entry_addr(root, gpa, 4));
}

/// The walks from N_CR3 `ncr3` and from the root table that it names read the same entries, so
/// they reach the same nested mappings.
proof fn lemma_root_entry(pm: PhysMem, caps: NptCaps, ncr3: u64, gpa: u64, c: NestedCached)
    ensures
        entry_addr(ncr3, gpa, 4) == entry_addr(ncr3_root(ncr3), gpa, 4),
        npt_walk_reaches(pm, caps, gpa, 4, ncr3, Perms::all(), c) == npt_walk_reaches(
            pm,
            caps,
            gpa,
            4,
            ncr3_root(ncr3),
            Perms::all(),
            c,
        ),
{
    lemma_root_addr(ncr3, gpa);
}

/// What a processor in context `ctx`, whose N_CR3 is `ncr3`, may translate with nested mappings
/// that `tlb_ok` describes, is what some memory from `fi` to `n` translates. It may walk memory
/// `n`; resume from a nested translation that it read from such a memory, which translates as that
/// memory's walk does; or resume below a link that memory `n` still holds, as memory `n`'s walk
/// does. A dropped table reads not present, so a walk that resumes below it translates nothing.
pub proof fn lemma_translate(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    ctx: SvmTlbContext,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    gpa: u64,
    t: NptTranslation,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        forall|k: int|
            fi <= k <= n ==> #[trigger] walks_ok::<Npt>(
                h[k],
                ncr3_root(ctx.ncr3),
                max_leaf,
                max_phys,
            ),
        tlb_ok(tlb, h, n, fi, dead, caps, ctx.ncr3),
        agrees(pm, h[n]),
        dead_ok(pm, dead),
        npt_may_translate(pm, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)),
    ensures
        exists|k: int| fi <= k <= n && #[trigger] translated(h[k], ctx.ncr3, gpa, t),
{
    let ncr3 = ctx.ncr3;
    let root = ncr3_root(ncr3);
    lemma_reach(caps, gpa);
    if NptResult::Translated(t) == npt_walk(pm, caps, ncr3, gpa) {
        assert(walks_ok::<Npt>(h[n], root, max_leaf, max_phys));
        assert(walk_wf::<Npt>(h[n], root, 4, gpa, max_leaf, max_phys));
        lemma_walk_mem(pm, caps, ncr3, h[n], gpa, max_leaf, max_phys);
        assert(translated(h[n], ncr3, gpa, t));
    } else {
        let c = choose|c: NestedCached| #[trigger]
            tlb.nested.contains(c) && nested_usable(c, ctx.asid, gpa) && NptResult::Translated(t)
                == npt_resume_from(pm, caps, c, gpa);
        assert(tlb.nested.contains(c));
        if npt_is_leaf(c.entry, c.level) {
            // A cached translation translates as the walk of the memory that it came from.
            let k = choose|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, ncr3, c);
            let pk = choose|pk: PhysMem| #[trigger]
                agrees(pk, h[k]) && npt_root_reaches(pk, caps, ncr3, c);
            let seen = choose|seen: u64|
                seen >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
                    pk,
                    caps,
                    seen,
                    npt_levels(caps),
                    ncr3,
                    Perms::all(),
                    c,
                );
            lemma_npt_fresh_cached_mapping(pk, caps, ncr3, seen, gpa, c);
            assert(walks_ok::<Npt>(h[k], root, max_leaf, max_phys));
            assert(walk_wf::<Npt>(h[k], root, 4, gpa, max_leaf, max_phys));
            lemma_walk_mem(pk, caps, ncr3, h[k], gpa, max_leaf, max_phys);
            assert(translated(h[k], ncr3, gpa, t));
        } else if dead.contains(target(c)) {
            // The walk below a dropped table reads an entry that isn't present.
            assert(!npt_present(pm(entry_addr(target(c), gpa, (c.level - 1) as nat))));
            assert(npt_resume_from(pm, caps, c, gpa) == NptResult::NotPresent);
        } else {
            // The link is on a walk of memory `n`, so resuming below it is that walk.
            let pn = choose|pn: PhysMem| #[trigger]
                agrees(pn, h[n]) && npt_root_reaches(pn, caps, ncr3, c);
            let seen = choose|seen: u64|
                seen >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
                    pn,
                    caps,
                    seen,
                    npt_levels(caps),
                    ncr3,
                    Perms::all(),
                    c,
                );
            lemma_npt_reaches(pn, caps, seen, 4, ncr3, Perms::all(), c);
            lemma_reaches_covered(pn, caps, seen, gpa, 4, ncr3, Perms::all(), c);
            lemma_npt_fresh_cached_mapping(pn, caps, ncr3, seen, gpa, c);
            assert(walks_ok::<Npt>(h[n], root, max_leaf, max_phys));
            assert(walk_wf::<Npt>(h[n], root, 4, gpa, max_leaf, max_phys));
            lemma_walk_mem(pn, caps, ncr3, h[n], gpa, max_leaf, max_phys);
            lemma_root_entry(pn, caps, ncr3, gpa, c);
            assert(npt_walk_reaches(pn, caps, gpa, 4, root, Perms::all(), c));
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
            assert(npt_resume_from(pm, caps, c, gpa) == npt_resume_from(pn, caps, c, gpa));
            assert(translated(h[n], ncr3, gpa, t));
        }
    }
}

/// A nested walk that resumes below a link that memory `n` still holds reads only memory `n`'s
/// tables, so it goes the same in any two physical memories that hold memory `n`.
proof fn lemma_resume_kept(
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    caps: NptCaps,
    ncr3: u64,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    pm2: PhysMem,
    c: NestedCached,
    gpa: u64,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        0 <= n < h.len(),
        walks_ok::<Npt>(h[n], ncr3_root(ncr3), max_leaf, max_phys),
        read_from(h[n], caps, ncr3, c),
        nested_usable(c, c.asid, gpa),
        gpa >> npt_reach(caps) == 0,
        !npt_is_leaf(c.entry, c.level),
        agrees(pm, h[n]),
        agrees(pm2, h[n]),
    ensures
        npt_resume_from(pm, caps, c, gpa) == npt_resume_from(pm2, caps, c, gpa),
{
    let root = ncr3_root(ncr3);
    lemma_reach(caps, gpa);
    let pn = choose|pn: PhysMem| #[trigger] agrees(pn, h[n]) && npt_root_reaches(pn, caps, ncr3, c);
    let seen = choose|seen: u64|
        seen >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
            pn,
            caps,
            seen,
            npt_levels(caps),
            ncr3,
            Perms::all(),
            c,
        );
    lemma_npt_reaches(pn, caps, seen, 4, ncr3, Perms::all(), c);
    lemma_reaches_covered(pn, caps, seen, gpa, 4, ncr3, Perms::all(), c);
    lemma_npt_fresh_cached_mapping(pn, caps, ncr3, seen, gpa, c);
    assert(walk_wf::<Npt>(h[n], root, 4, gpa, max_leaf, max_phys));
    lemma_walk_mem(pn, caps, ncr3, h[n], gpa, max_leaf, max_phys);
    lemma_root_entry(pn, caps, ncr3, gpa, c);
    assert(npt_walk_reaches(pn, caps, gpa, 4, root, Perms::all(), c));
    lemma_reaches_table(pn, caps, h[n], root, 4, gpa, Perms::all(), c, max_leaf, max_phys);
    let (t, l) = (target(c), (c.level - 1) as nat);
    lemma_walk_from_agree(pm, pn, caps, h[n], t, l, gpa, c.perms, max_leaf, max_phys);
    lemma_walk_from_agree(pm2, pn, caps, h[n], t, l, gpa, c.perms, max_leaf, max_phys);
}

/// What a processor in context `ctx` may translate with nested mappings that `tlb_ok` describes
/// reads physical memory only through hv's tables: a translation that it may make in physical
/// memory `pm2`, it may make in any `pm` that holds the same memory `n` and reads the same dropped
/// tables as not present. Its walk reads memory `n`, a cached translation reads no memory, a walk
/// below a link that memory `n` holds reads memory `n` (`lemma_resume_kept`), and one below a
/// dropped table translates nothing.
pub proof fn lemma_translate_kept(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    ctx: SvmTlbContext,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    pm2: PhysMem,
    gpa: u64,
    t: NptTranslation,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        walks_ok::<Npt>(h[n], ncr3_root(ctx.ncr3), max_leaf, max_phys),
        tlb_ok(tlb, h, n, fi, dead, caps, ctx.ncr3),
        agrees(pm, h[n]),
        agrees(pm2, h[n]),
        dead_ok(pm2, dead),
        npt_may_translate(pm2, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)),
    ensures
        npt_may_translate(pm, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)),
{
    let ncr3 = ctx.ncr3;
    lemma_reach(caps, gpa);
    if NptResult::Translated(t) == npt_walk(pm2, caps, ncr3, gpa) {
        assert(walk_wf::<Npt>(h[n], ncr3_root(ncr3), 4, gpa, max_leaf, max_phys));
        lemma_walk_mem(pm, caps, ncr3, h[n], gpa, max_leaf, max_phys);
        lemma_walk_mem(pm2, caps, ncr3, h[n], gpa, max_leaf, max_phys);
    } else {
        let c = choose|c: NestedCached| #[trigger]
            tlb.nested.contains(c) && nested_usable(c, ctx.asid, gpa) && NptResult::Translated(t)
                == npt_resume_from(pm2, caps, c, gpa);
        assert(tlb.nested.contains(c));
        if !npt_is_leaf(c.entry, c.level) {
            if dead.contains(target(c)) {
                assert(!npt_present(pm2(entry_addr(target(c), gpa, (c.level - 1) as nat))));
                assert(npt_resume_from(pm2, caps, c, gpa) == NptResult::NotPresent);
            } else {
                lemma_resume_kept(h, n, caps, ncr3, max_leaf, max_phys, pm, pm2, c, gpa);
            }
        }
        assert(NptResult::Translated(t) == npt_resume_from(pm, caps, c, gpa));
    }
}

/// Evictions only remove mappings, so they keep `tlb_ok`.
pub proof fn lemma_evict(
    pre: SvmTlbState,
    post: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    ncr3: u64,
)
    requires
        svm_tlb_evicts(pre, post),
        tlb_ok(pre, h, n, fi, dead, caps, ncr3),
    ensures
        tlb_ok(post, h, n, fi, dead, caps, ncr3),
{
    assert(forall|c: NestedCached| #[trigger] post.nested.contains(c) ==> pre.nested.contains(c));
    assert(forall|c: LinearCached| #[trigger] post.linear.contains(c) ==> pre.linear.contains(c));
}

/// A nested walk that reaches cached link `d` for `gpa`, and that reaches nested mapping `c` below
/// `d`, reaches `c` from where it started.
proof fn lemma_reaches_below(
    pm: PhysMem,
    caps: NptCaps,
    gpa: u64,
    level: nat,
    table: PhysAddr,
    perms: Perms,
    d: NestedCached,
    c: NestedCached,
)
    requires
        npt_walk_reaches(pm, caps, gpa, level, table, perms, d),
        !npt_is_leaf(d.entry, d.level),
        npt_walk_reaches(pm, caps, gpa, (d.level - 1) as nat, target(d), d.perms, c),
    ensures
        npt_walk_reaches(pm, caps, gpa, level, table, perms, c),
    decreases level,
{
    lemma_npt_reaches(pm, caps, gpa, level, table, perms, d);
    lemma_npt_reaches(pm, caps, gpa, (d.level - 1) as nat, target(d), d.perms, c);
    if level > d.level {
        let entry = pm(entry_addr(table, gpa, level));
        lemma_reaches_below(
            pm,
            caps,
            gpa,
            (level - 1) as nat,
            entry & mask(51, 12),
            perms.and(npt_entry_perms(caps, entry)),
            d,
            c,
        );
    }
}

/// With nested mappings that `tlb_ok` describes, a processor whose N_CR3 is `ctx.ncr3` may cache
/// only nested mappings that a walk of memory `n` from N_CR3 reaches: a walk of physical memory
/// reaches them there, and so does one that resumes below a link that memory `n` still holds. One
/// that resumes below a dropped table reaches nothing.
proof fn lemma_fill_reaches(
    pre: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    ctx: SvmTlbContext,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    c: NestedCached,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        walks_ok::<Npt>(h[n], ncr3_root(ctx.ncr3), max_leaf, max_phys),
        tlb_ok(pre, h, n, fi, dead, caps, ctx.ncr3),
        agrees(pm, h[n]),
        dead_ok(pm, dead),
        npt_may_cache(pm, caps, pre.nested, ctx, c),
    ensures
        npt_root_reaches(pm, caps, ctx.ncr3, c),
{
    let ncr3 = ctx.ncr3;
    let root = ncr3_root(ncr3);
    if !npt_root_reaches(pm, caps, ncr3, c) {
        let (gpa, d) = choose|gpa: u64, d: NestedCached|
            #![trigger pre.nested.contains(d), nested_usable(d, ctx.asid, gpa)]
            gpa >> npt_reach(caps) == 0 && pre.nested.contains(d) && nested_usable(d, ctx.asid, gpa)
                && !npt_is_leaf(d.entry, d.level) && npt_walk_reaches(
                pm,
                caps,
                gpa,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                d.perms,
                c,
            );
        assert(pre.nested.contains(d));
        if dead.contains(target(d)) {
            assert(!npt_present(pm(entry_addr(target(d), gpa, (d.level - 1) as nat))));
        } else {
            let pd = choose|pd: PhysMem| #[trigger]
                agrees(pd, h[n]) && npt_root_reaches(pd, caps, ncr3, d);
            let seen = choose|seen: u64|
                seen >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
                    pd,
                    caps,
                    seen,
                    npt_levels(caps),
                    ncr3,
                    Perms::all(),
                    d,
                );
            assert(walk_wf::<Npt>(h[n], root, 4, seen, max_leaf, max_phys));
            lemma_root_entry(pd, caps, ncr3, seen, d);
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
            lemma_reaches_covered(pm, caps, seen, gpa, 4, root, Perms::all(), d);
            lemma_reaches_below(pm, caps, gpa, 4, root, Perms::all(), d, c);
            lemma_root_entry(pm, caps, ncr3, gpa, c);
            assert(npt_walk_reaches(pm, caps, gpa, npt_levels(caps), ncr3, Perms::all(), c));
        }
    }
}

/// A fill keeps `tlb_ok`, for what a processor holds under the root that `ctx.ncr3` names: a
/// nested mapping that a walk of the current memory from N_CR3 reaches, or a guest-linear mapping
/// of a translation that a memory since its flush gives (`lemma_translate`). The pool's proof
/// gives a fill under the root of the context that the processor runs with as a fill of what's
/// under it, and leaves what's under every other root as it was (hv-svm's `lemma_fill`).
pub proof fn lemma_fill(
    pre: SvmTlbState,
    post: SvmTlbState,
    ctx: SvmTlbContext,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        forall|k: int|
            fi <= k <= n ==> #[trigger] walks_ok::<Npt>(
                h[k],
                ncr3_root(ctx.ncr3),
                max_leaf,
                max_phys,
            ),
        tlb_ok(pre, h, n, fi, dead, caps, ctx.ncr3),
        agrees(pm, h[n]),
        dead_ok(pm, dead),
        svm_tlb_fill(pm, caps, ctx, pre, post),
    ensures
        tlb_ok(post, h, n, fi, dead, caps, ctx.ncr3),
{
    let ncr3 = ctx.ncr3;
    assert(walks_ok::<Npt>(h[n], ncr3_root(ncr3), max_leaf, max_phys));
    if exists|c: NestedCached| #[trigger]
        npt_may_cache(pm, caps, pre.nested, ctx, c) && post == (SvmTlbState {
            nested: pre.nested.insert(c),
            ..pre
        }) {
        let c = choose|c: NestedCached| #[trigger]
            npt_may_cache(pm, caps, pre.nested, ctx, c) && post == (SvmTlbState {
                nested: pre.nested.insert(c),
                ..pre
            });
        lemma_fill_reaches(pre, h, n, fi, dead, caps, ctx, max_leaf, max_phys, pm, c);
        assert(read_from(h[n], caps, ncr3, c));
        assert forall|e: NestedCached| #[trigger] post.nested.contains(e) implies {
            &&& exists|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, ncr3, e)
            &&& !npt_is_leaf(e.entry, e.level) ==> read_from(h[n], caps, ncr3, e) || dead.contains(
                target(e),
            )
        } by {
            if e == c {
                assert(read_from(h[n], caps, ncr3, e));
            } else {
                assert(pre.nested.contains(e));
            }
        }
    } else {
        let lc = choose|lc: LinearCached| #[trigger]
            linear_may_cache(pm, caps, pre, ctx, lc) && post == (SvmTlbState {
                linear: pre.linear.insert(lc),
                ..pre
            });
        assert forall|e: LinearCached| #[trigger] post.linear.contains(e) implies exists|
            k: int,
            gpa: u64,
            t: NptTranslation,
        |
            fi <= k <= n && #[trigger] translated(h[k], ncr3, gpa, t) && frame_number(e.frame)
                == frame_number(npt_phys_addr(t, gpa)) && e.perms.within(t.perms) by {
            if e == lc {
                let (gpa, t) = choose|gpa: u64, t: NptTranslation| #[trigger]
                    npt_may_translate(pm, caps, pre.nested, ctx, gpa, NptResult::Translated(t))
                        && gpa >> npt_reach(caps) == 0 && frame_number(lc.frame) == frame_number(
                        npt_phys_addr(t, gpa),
                    ) && lc.perms.within(t.perms);
                lemma_translate(pre, h, n, fi, dead, caps, ctx, max_leaf, max_phys, pm, gpa, t);
                let k = choose|k: int| fi <= k <= n && #[trigger] translated(h[k], ncr3, gpa, t);
                assert(translated(h[k], ncr3, gpa, t));
            } else {
                assert(pre.linear.contains(e));
            }
        }
    }
}

/// A nested walk of `gpa` from `table` in memory `m` that reaches cached link `c` reaches it in
/// memory `m2` too, if the change from `m` to `m2` keeps the tables that the walk reads. Otherwise
/// the change dropped the table that `c` references: the walk visits it in `m`, and no walk from
/// `root` reaches it in `m2`.
proof fn lemma_link_kept(
    pm: PhysMem,
    pm2: PhysMem,
    caps: NptCaps,
    m: Map<u64, Seq<u64>>,
    m2: Map<u64, Seq<u64>>,
    root: u64,
    levels: nat,
    table: u64,
    level: nat,
    gpa: u64,
    perms: Perms,
    c: NestedCached,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        walk_wf::<Npt>(m, table, level, gpa, max_leaf, max_phys),
        agrees(pm, m),
        agrees(pm2, m2),
        13 <= caps.phys_width <= 52,
        max_phys <= 1u64 << caps.phys_width,
        max_leaf <= 2 || caps.page_1g,
        caps.nxe,
        keeps_or_drops::<Npt>(m, m2, root, levels, table, level, gpa),
        npt_walk_reaches(pm, caps, gpa, level, table, perms, c),
        !npt_is_leaf(c.entry, c.level),
    ensures
        npt_walk_reaches(pm2, caps, gpa, level, table, perms, c) || visits::<Npt>(
            m,
            table,
            level,
            gpa,
            target(c),
        ) && unvisited::<Npt>(m2, root, levels, target(c)),
    decreases level,
{
    lemma_npt_reaches(pm, caps, gpa, level, table, perms, c);
    lemma_read(pm, caps, m, table, level, gpa, max_leaf, max_phys);
    let i = table_index(gpa, level);
    let e = m[table][i as int];
    if let Entry::Table { addr } = interp(e, level) {
        if m2.contains_key(table) && m2[table][i as int] == e && keeps_or_drops::<Npt>(
            m,
            m2,
            root,
            levels,
            addr,
            (level - 1) as nat,
            gpa,
        ) {
            // The change keeps the entry, which physical memory holds after it too.
            let mp = caps.phys_width;
            assert(1u64 << mp <= 0x10_0000_0000_0000u64) by (bit_vector)
                requires
                    mp <= 52,
            ;
            crate::table::proofs::lemma_index(gpa, level);
            crate::x64::proofs::lemma_entry_addr(table, gpa, level);
            assert(pm2(entry_addr(table, gpa, level)) == e);
            if level > c.level {
                let below = perms.and(npt_entry_perms(caps, e));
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
            assert(npt_walk_reaches(
                pm,
                caps,
                gpa,
                (level - 1) as nat,
                addr,
                perms.and(npt_entry_perms(caps, e)),
                c,
            ));
            lemma_read(pm, caps, m, addr, (level - 1) as nat, gpa, max_leaf, max_phys);
            crate::table::proofs::lemma_index(gpa, (level - 1) as nat);
            assert(!(interp(
                m[addr][table_index(gpa, (level - 1) as nat) as int],
                (level - 1) as nat,
            ) is Absent));
        } else {
            assert(visits::<Npt>(m, addr, (level - 1) as nat, gpa, target(c)));
        }
    }
}

/// hv's change from memory `n` to memory `n + 1`, which keeps what `step_ok` says, keeps `tlb_ok`
/// once `dead2` takes the tables that the change drops: each link that it keeps is still on a
/// walk, and each other one references a dropped table. `pm2` is physical memory after the change.
pub proof fn lemma_step(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    dead2: Set<u64>,
    caps: NptCaps,
    ncr3: u64,
    max_leaf: nat,
    max_phys: u64,
    pm2: PhysMem,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        0 <= fi <= n,
        n + 1 < h.len(),
        walks_ok::<Npt>(h[n], ncr3_root(ncr3), max_leaf, max_phys),
        step_ok::<Npt>(h, n, ncr3_root(ncr3), 4, max_leaf, max_phys),
        tlb_ok(tlb, h, n, fi, dead, caps, ncr3),
        agrees(pm2, h[n + 1]),
        dead <= dead2,
        forall|gpa: u64, t: u64| #[trigger]
            visits::<Npt>(h[n], ncr3_root(ncr3), 4, gpa, t) && unvisited::<Npt>(
                h[n + 1],
                ncr3_root(ncr3),
                4,
                t,
            ) ==> dead2.contains(t),
    ensures
        tlb_ok(tlb, h, n + 1, fi, dead2, caps, ncr3),
{
    let root = ncr3_root(ncr3);
    reveal(step_ok);
    assert forall|c: NestedCached| #[trigger] tlb.nested.contains(c) implies {
        &&& exists|k: int| fi <= k <= n + 1 && #[trigger] read_from(h[k], caps, ncr3, c)
        &&& !npt_is_leaf(c.entry, c.level) ==> read_from(h[n + 1], caps, ncr3, c) || dead2.contains(
            target(c),
        )
    } by {
        let k = choose|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, ncr3, c);
        assert(read_from(h[k], caps, ncr3, c));
        if !npt_is_leaf(c.entry, c.level) && !dead.contains(target(c)) {
            let pn = choose|pn: PhysMem| #[trigger]
                agrees(pn, h[n]) && npt_root_reaches(pn, caps, ncr3, c);
            let seen = choose|seen: u64|
                seen >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
                    pn,
                    caps,
                    seen,
                    npt_levels(caps),
                    ncr3,
                    Perms::all(),
                    c,
                );
            assert(walk_wf::<Npt>(h[n], root, 4, seen, max_leaf, max_phys));
            lemma_root_entry(pn, caps, ncr3, seen, c);
            assert(keeps_or_drops::<Npt>(h[n], h[n + 1], root, 4, root, 4, seen));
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
            if npt_walk_reaches(pm2, caps, seen, 4, root, Perms::all(), c) {
                lemma_root_entry(pm2, caps, ncr3, seen, c);
                assert(npt_root_reaches(pm2, caps, ncr3, c));
                assert(read_from(h[n + 1], caps, ncr3, c));
            } else {
                assert(dead2.contains(target(c)));
            }
        }
    }
    assert forall|e: LinearCached| #[trigger] tlb.linear.contains(e) implies exists|
        k: int,
        gpa: u64,
        t: NptTranslation,
    |
        fi <= k <= n + 1 && #[trigger] translated(h[k], ncr3, gpa, t) && frame_number(e.frame)
            == frame_number(npt_phys_addr(t, gpa)) && e.perms.within(t.perms) by {
        let (k, gpa, t) = choose|k: int, gpa: u64, t: NptTranslation|
            fi <= k <= n && #[trigger] translated(h[k], ncr3, gpa, t) && frame_number(e.frame)
                == frame_number(npt_phys_addr(t, gpa)) && e.perms.within(t.perms);
        assert(translated(h[k], ncr3, gpa, t));
    }
}

/// Once no memory since a processor's flush has a walk that reaches table `t`, the processor holds
/// no link to `t` under the root, so `t` can leave `dead`.
pub proof fn lemma_release(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    t: u64,
    caps: NptCaps,
    ncr3: u64,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        forall|k: int|
            fi <= k <= n ==> #[trigger] walks_ok::<Npt>(h[k], ncr3_root(ncr3), max_leaf, max_phys),
        tlb_ok(tlb, h, n, fi, dead, caps, ncr3),
        forall|k: int| fi <= k <= n ==> #[trigger] unvisited::<Npt>(h[k], ncr3_root(ncr3), 4, t),
    ensures
        tlb_ok(tlb, h, n, fi, dead.remove(t), caps, ncr3),
{
    let root = ncr3_root(ncr3);
    assert forall|c: NestedCached| #[trigger]
        tlb.nested.contains(c) && !npt_is_leaf(c.entry, c.level) implies target(c) != t by {
        let k = choose|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, ncr3, c);
        let pk = choose|pk: PhysMem| #[trigger]
            agrees(pk, h[k]) && npt_root_reaches(pk, caps, ncr3, c);
        let seen = choose|seen: u64|
            seen >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
                pk,
                caps,
                seen,
                npt_levels(caps),
                ncr3,
                Perms::all(),
                c,
            );
        assert(walks_ok::<Npt>(h[k], root, max_leaf, max_phys));
        assert(walk_wf::<Npt>(h[k], root, 4, seen, max_leaf, max_phys));
        lemma_root_entry(pk, caps, ncr3, seen, c);
        lemma_reaches_table(pk, caps, h[k], root, 4, seen, Perms::all(), c, max_leaf, max_phys);
        assert(unvisited::<Npt>(h[k], root, 4, t));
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
        walk_wf::<Npt>(h[n], root, 4, gpa, max_leaf, max_phys),
        step_ok::<Npt>(h, n, root, 4, max_leaf, max_phys),
        visits::<Npt>(h[n], root, 4, gpa, t),
        unvisited::<Npt>(h[n + 1], root, 4, t),
        agrees(pm, h[n + 1]),
    ensures
        dead_ok(pm, set![t]),
{
    reveal(step_ok);
    assert(keeps_or_drops::<Npt>(h[n], h[n + 1], root, 4, root, 4, gpa));
    lemma_kept_or_dropped::<Npt>(h[n], h[n + 1], root, 4, root, 4, gpa, t, max_leaf, max_phys);
    assert(!visits::<Npt>(h[n + 1], root, 4, gpa, t));
    let l = choose|l: nat| #[trigger] empty_table::<Npt>(h[n], t, l);
    assert(t & ((u64::MAX >> 12u64) & (u64::MAX << 12u64)) == t) by (bit_vector)
        requires
            t % 0x1000 == 0,
            t < 0x10_0000_0000_0000,
    ;
    assert(mask(51, 12) == (u64::MAX >> 12u64) & (u64::MAX << 12u64));
    assert forall|x: u64, v: u64, level: nat| set![t].contains(x) implies !npt_present(
        #[trigger] pm(entry_addr(x, v, level)),
    ) by {
        let i = table_index(v, level);
        lemma_index(v, level);
        assert(entry_addr(t, v, level) == t | (i << 3));
        assert(pm(t | (i << 3)) == h[n + 1][t][i as int]);
        assert(Npt::interp(h[n][t][i as int], l) is Absent);
        let e = pm(entry_addr(x, v, level));
        assert(e & (1u64 << 0u64) != 0 <==> e & 0x1 != 0) by (bit_vector);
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
    assert forall|t: u64, gpa: u64, level: nat| dead.contains(t) implies !npt_present(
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
        assert(!npt_present(pm(entry_addr(t, gpa, level))));
    }
}

/// hv's changes from memory `n` to memory `n2` of a history that's disciplined from `s` keep
/// `tlb_ok` for a cache that nothing else changes meanwhile, once `dead2` takes the tables that
/// they drop: `lemma_step` for each of them. `pms(k)` is physical memory while memory `k` is
/// current.
pub proof fn lemma_steps(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    s: int,
    n: int,
    n2: int,
    fi: int,
    dead: Set<u64>,
    dead2: Set<u64>,
    caps: NptCaps,
    ncr3: u64,
    max_leaf: nat,
    max_phys: u64,
    pms: spec_fn(int) -> PhysMem,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        disciplined::<Npt>(h, s, ncr3_root(ncr3), 4, max_leaf, max_phys),
        s <= n <= n2 < h.len(),
        0 <= fi <= n,
        tlb_ok(tlb, h, n, fi, dead, caps, ncr3),
        forall|k: int| n < k <= n2 ==> agrees(#[trigger] pms(k), h[k]),
        dead <= dead2,
        forall|k: int, t: u64|
            n <= k < n2 && #[trigger] dropped::<Npt>(h, k, ncr3_root(ncr3), 4, t)
                ==> dead2.contains(t),
    ensures
        tlb_ok(tlb, h, n2, fi, dead2, caps, ncr3),
    decreases n2 - n,
{
    let root = ncr3_root(ncr3);
    if n < n2 {
        lemma_walks::<Npt>(h, s, root, max_leaf, max_phys, n);
        reveal(disciplined);
        assert(step_ok::<Npt>(h, n, root, 4, max_leaf, max_phys));
        assert forall|gpa: u64, t: u64| #[trigger]
            visits::<Npt>(h[n], root, 4, gpa, t) && unvisited::<Npt>(
                h[n + 1],
                root,
                4,
                t,
            ) implies dead2.contains(t) by {
            assert(dropped::<Npt>(h, n, root, 4, t));
        }
        lemma_step(tlb, h, n, fi, dead, dead2, caps, ncr3, max_leaf, max_phys, pms(n + 1));
        lemma_steps(tlb, h, s, n + 1, n2, fi, dead2, dead2, caps, ncr3, max_leaf, max_phys, pms);
    } else {
        assert forall|c: NestedCached| #[trigger]
            tlb.nested.contains(c) && !npt_is_leaf(c.entry, c.level) implies read_from(
            h[n2],
            caps,
            ncr3,
            c,
        ) || dead2.contains(target(c)) by {}
    }
}

/// What a processor translates `gpa` to through memory `m` of hv's tables, `t` (`translated`), is
/// what hv's walk of `gpa` finds: the address at `gpa`'s offset in the walk's page, with the
/// page's permissions. That's NPT's step from the processor's walk to the format's, for a walk
/// that reads only well-formed entries.
pub proof fn lemma_translated_walk(
    m: Map<u64, Seq<u64>>,
    ncr3: u64,
    gpa: u64,
    t: NptTranslation,
    max_leaf: nat,
    max_phys: u64,
)
    requires
        translated(m, ncr3, gpa, t),
        walk_wf::<Npt>(m, ncr3_root(ncr3), 4, gpa, max_leaf, max_phys),
        max_leaf <= 3,
        max_phys <= MAX_PHYS,
    ensures
        walk::<Npt>(m, ncr3_root(ncr3), 4, gpa) matches Some(leaf) && translates(
            Some(leaf),
            gpa,
            npt_phys_addr(t, gpa) as int,
            leaf.attrs,
        ) && perms(leaf.attrs) == t.perms,
{
    let leaf = walk::<Npt>(m, ncr3_root(ncr3), 4, gpa)->0;
    lemma_walk_leaf::<Npt>(m, ncr3_root(ncr3), 4, gpa, max_leaf, max_phys);
    lemma_translation(leaf);
    let (a, s) = (leaf.addr, t.size.offset(gpa));
    assert(npt_phys_addr(t, gpa) == a | s);
    if leaf.level == 1 {
        assert(mask(11, 0) == (u64::MAX >> 52u64) & (u64::MAX << 0u64));
        assert(a | (gpa & ((u64::MAX >> 52u64) & (u64::MAX << 0u64))) == a + gpa % 0x1000)
            by (bit_vector)
            requires
                a % 0x1000 == 0,
                a < 0x10_0000_0000_0000,
        ;
    } else if leaf.level == 2 {
        assert(mask(20, 0) == (u64::MAX >> 43u64) & (u64::MAX << 0u64));
        assert(a | (gpa & ((u64::MAX >> 43u64) & (u64::MAX << 0u64))) == a + gpa % 0x20_0000)
            by (bit_vector)
            requires
                a % 0x20_0000 == 0,
                a < 0x10_0000_0000_0000,
        ;
    } else {
        assert(mask(29, 0) == (u64::MAX >> 34u64) & (u64::MAX << 0u64));
        assert(a | (gpa & ((u64::MAX >> 34u64) & (u64::MAX << 0u64))) == a + gpa % 0x4000_0000)
            by (bit_vector)
            requires
                a % 0x4000_0000 == 0,
                a < 0x10_0000_0000_0000,
        ;
    }
}

/// The processor's own walks leave hv's tables, and the dropped ones, as they are, while physical
/// memory holds memory `n` and reads the tables in `dead` as not present: a walk from N_CR3, or one
/// resumed below a link that memory `n` still holds, reads hv's entries, which already set the
/// accessed and dirty bits that it would set (`lemma_preset_from`), and one resumed below a dropped
/// table reads only an entry that isn't present, which no walk changes.
pub proof fn lemma_walk_write(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    ctx: SvmTlbContext,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    a: u64,
    v: u64,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        0 <= fi <= n < h.len(),
        walks_ok::<Npt>(h[n], ncr3_root(ctx.ncr3), max_leaf, max_phys),
        tlb_ok(tlb, h, n, fi, dead, caps, ctx.ncr3),
        agrees(pm, h[n]),
        dead_ok(pm, dead),
        npt_walk_may_write(pm, caps, tlb.nested, ctx, a, v),
    ensures
        v == pm(a),
{
    let ncr3 = ctx.ncr3;
    let root = ncr3_root(ncr3);
    let (gpa, at) = choose|gpa: u64, at: nat| #[trigger]
        npt_walk_may_read(pm, caps, tlb.nested, ctx, gpa, a, at) && gpa >> npt_reach(caps) == 0
            && npt_ad_update(pm(a), at, v);
    if npt_present(pm(a)) {
        assert(walks_ok::<Npt>(h[n], root, max_leaf, max_phys));
        assert(walk_wf::<Npt>(h[n], root, 4, gpa, max_leaf, max_phys));
        if npt_walk_reads(pm, caps, gpa, npt_levels(caps), ncr3, a, at) {
            lemma_root_addr(ncr3, gpa);
            assert(npt_walk_reads(pm, caps, gpa, 4, root, a, at));
            lemma_preset_from(pm, caps, h[n], root, 4, gpa, max_leaf, max_phys);
        } else {
            let d = choose|d: NestedCached| #[trigger]
                tlb.nested.contains(d) && nested_usable(d, ctx.asid, gpa) && !npt_is_leaf(
                    d.entry,
                    d.level,
                ) && npt_walk_reads(
                    pm,
                    caps,
                    gpa,
                    (d.level - 1) as nat,
                    d.entry & mask(51, 12),
                    a,
                    at,
                );
            assert(tlb.nested.contains(d));
            assert(target(d) == d.entry & mask(51, 12));
            if dead.contains(target(d)) {
                // The walk below a dropped table reads only its first entry, which isn't present.
                assert(!npt_present(pm(entry_addr(target(d), gpa, (d.level - 1) as nat))));
            } else {
                // The link is on a walk of memory `n`, so the walk below it reads hv's entries.
                let pn = choose|pn: PhysMem| #[trigger]
                    agrees(pn, h[n]) && npt_root_reaches(pn, caps, ncr3, d);
                let seen = choose|seen: u64|
                    seen >> npt_reach(caps) == 0 && #[trigger] npt_walk_reaches(
                        pn,
                        caps,
                        seen,
                        npt_levels(caps),
                        ncr3,
                        Perms::all(),
                        d,
                    );
                lemma_reaches_covered(pn, caps, seen, gpa, 4, ncr3, Perms::all(), d);
                lemma_root_entry(pn, caps, ncr3, gpa, d);
                assert(npt_walk_reaches(pn, caps, gpa, 4, root, Perms::all(), d));
                lemma_reaches_table(
                    pn,
                    caps,
                    h[n],
                    root,
                    4,
                    gpa,
                    Perms::all(),
                    d,
                    max_leaf,
                    max_phys,
                );
                lemma_preset_from(
                    pm,
                    caps,
                    h[n],
                    target(d),
                    (d.level - 1) as nat,
                    gpa,
                    max_leaf,
                    max_phys,
                );
            }
        }
        // `npt_ad_update` only sets those bits.
        let (b, f) = (pm(a), v);
        let set: u64 = if npt_is_leaf(b, at) {
            0x60
        } else {
            0x20
        };
        assert(b & set == set) by {
            assert(b & 0x20 != 0 && b & 0x40 != 0 ==> b & 0x60u64 == 0x60u64) by (bit_vector);
            assert(b & 0x20 != 0 ==> b & 0x20u64 == 0x20u64) by (bit_vector);
        }
        assert(f & !set == b & !set && b & set & !f == 0 && b & set == set ==> f == b)
            by (bit_vector);
    }
}

/// What a processor's walks may write with cached nested mappings `cache`, they may with `within`,
/// if `within` has what `cache` has under the ASID that it runs the guest with, since only those
/// are usable.
pub proof fn lemma_walk_writes_within(
    pm: PhysMem,
    caps: NptCaps,
    ctx: SvmTlbContext,
    cache: Set<NestedCached>,
    within: Set<NestedCached>,
    a: u64,
    v: u64,
)
    requires
        npt_walk_may_write(pm, caps, cache, ctx, a, v),
        forall|d: NestedCached| #[trigger]
            cache.contains(d) && d.asid == ctx.asid ==> within.contains(d),
    ensures
        npt_walk_may_write(pm, caps, within, ctx, a, v),
{
    let (gpa, at) = choose|gpa: u64, at: nat| #[trigger]
        npt_walk_may_read(pm, caps, cache, ctx, gpa, a, at) && gpa >> npt_reach(caps) == 0
            && npt_ad_update(pm(a), at, v);
    if !npt_walk_reads(pm, caps, gpa, npt_levels(caps), ctx.ncr3, a, at) {
        let d = choose|d: NestedCached| #[trigger]
            cache.contains(d) && nested_usable(d, ctx.asid, gpa) && !npt_is_leaf(d.entry, d.level)
                && npt_walk_reads(
                pm,
                caps,
                gpa,
                (d.level - 1) as nat,
                d.entry & mask(51, 12),
                a,
                at,
            );
        assert(within.contains(d));
    }
    assert(npt_walk_may_read(pm, caps, within, ctx, gpa, a, at));
}

/// What a processor in context `ctx` may translate with nested mappings that `tlb_ok` describes,
/// some memory from `fi` to `n` walks (`walked`), within the 48 bits that the walk reads.
pub proof fn lemma_used(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    ctx: SvmTlbContext,
    max_leaf: nat,
    max_phys: u64,
    pm: PhysMem,
    gpa: u64,
    t: NptTranslation,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        max_leaf <= 3,
        0 <= fi <= n < h.len(),
        forall|k: int|
            fi <= k <= n ==> #[trigger] walks_ok::<Npt>(
                h[k],
                ncr3_root(ctx.ncr3),
                max_leaf,
                max_phys,
            ),
        tlb_ok(tlb, h, n, fi, dead, caps, ctx.ncr3),
        agrees(pm, h[n]),
        dead_ok(pm, dead),
        npt_may_translate(pm, caps, tlb.nested, ctx, gpa, NptResult::Translated(t)),
    ensures
        gpa < 0x1_0000_0000_0000,
        exists|k: int| fi <= k <= n && #[trigger] walked(h[k], ctx.ncr3, gpa, t),
{
    lemma_reach(caps, gpa);
    lemma_translate(tlb, h, n, fi, dead, caps, ctx, max_leaf, max_phys, pm, gpa, t);
    let k = choose|k: int| fi <= k <= n && #[trigger] translated(h[k], ctx.ncr3, gpa, t);
    lemma_bound(caps, max_leaf, max_phys);
    assert(walks_ok::<Npt>(h[k], ncr3_root(ctx.ncr3), max_leaf, max_phys));
    assert(walk_wf::<Npt>(h[k], ncr3_root(ctx.ncr3), 4, gpa, max_leaf, max_phys));
    assert(walked(h[k], ctx.ncr3, gpa, t));
}

/// Each guest-linear mapping that `tlb_ok` describes reaches the frame of a translation that some
/// memory from `fi` to `n` walks (`walked`), with permissions within it.
pub proof fn lemma_linear(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    ncr3: u64,
    max_leaf: nat,
    max_phys: u64,
    c: LinearCached,
)
    requires
        ncr3_ok(caps, max_leaf, max_phys),
        max_leaf <= 3,
        forall|k: int|
            fi <= k <= n ==> #[trigger] walks_ok::<Npt>(h[k], ncr3_root(ncr3), max_leaf, max_phys),
        tlb_ok(tlb, h, n, fi, dead, caps, ncr3),
        tlb.linear.contains(c),
    ensures
        exists|k: int, gpa: u64, t: NptTranslation|
            fi <= k <= n && #[trigger] walked(h[k], ncr3, gpa, t) && frame_number(c.frame)
                == frame_number(npt_phys_addr(t, gpa)) && c.perms.within(t.perms),
{
    let (k, gpa, t) = choose|k: int, gpa: u64, t: NptTranslation|
        fi <= k <= n && #[trigger] translated(h[k], ncr3, gpa, t) && frame_number(c.frame)
            == frame_number(npt_phys_addr(t, gpa)) && c.perms.within(t.perms);
    lemma_bound(caps, max_leaf, max_phys);
    assert(walks_ok::<Npt>(h[k], ncr3_root(ncr3), max_leaf, max_phys));
    assert(walk_wf::<Npt>(h[k], ncr3_root(ncr3), 4, gpa, max_leaf, max_phys));
    assert(walked(h[k], ncr3, gpa, t));
}

/// `tlb_ok` reads only the memories up to `n`, so a history that extends `h` from there keeps it.
pub proof fn lemma_prefix(
    tlb: SvmTlbState,
    h: Seq<Map<u64, Seq<u64>>>,
    h2: Seq<Map<u64, Seq<u64>>>,
    n: int,
    fi: int,
    dead: Set<u64>,
    caps: NptCaps,
    ncr3: u64,
)
    requires
        tlb_ok(tlb, h, n, fi, dead, caps, ncr3),
        0 <= fi,
        forall|k: int| 0 <= k <= n ==> #[trigger] h2[k] == h[k],
    ensures
        tlb_ok(tlb, h2, n, fi, dead, caps, ncr3),
{
    assert forall|c: NestedCached| #[trigger] tlb.nested.contains(c) implies {
        &&& exists|k: int| fi <= k <= n && #[trigger] read_from(h2[k], caps, ncr3, c)
        &&& !npt_is_leaf(c.entry, c.level) ==> read_from(h2[n], caps, ncr3, c) || dead.contains(
            target(c),
        )
    } by {
        let k = choose|k: int| fi <= k <= n && #[trigger] read_from(h[k], caps, ncr3, c);
        assert(h2[k] == h[k]);
        assert(h2[n] == h[n]);
    }
    assert forall|c: LinearCached| #[trigger] tlb.linear.contains(c) implies exists|
        k: int,
        gpa: u64,
        t: NptTranslation,
    |
        fi <= k <= n && #[trigger] translated(h2[k], ncr3, gpa, t) && frame_number(c.frame)
            == frame_number(npt_phys_addr(t, gpa)) && c.perms.within(t.perms) by {
        let (k, gpa, t) = choose|k: int, gpa: u64, t: NptTranslation|
            fi <= k <= n && #[trigger] translated(h[k], ncr3, gpa, t) && frame_number(c.frame)
                == frame_number(npt_phys_addr(t, gpa)) && c.perms.within(t.perms);
        assert(h2[k] == h[k]);
        assert(translated(h2[k], ncr3, gpa, t));
    }
}

/// `dead_ok` holds table by table.
pub proof fn lemma_dead_ok_each(pm: PhysMem, dead: Set<u64>)
    ensures
        dead_ok(pm, dead) <==> forall|t: u64| #[trigger] dead.contains(t) ==> dead_ok(pm, set![t]),
{
    if dead_ok(pm, dead) {
        assert forall|t: u64| #[trigger] dead.contains(t) implies dead_ok(pm, set![t]) by {
            assert forall|t2: u64, gpa: u64, level: nat| set![t].contains(t2) implies !npt_present(
                #[trigger] pm(entry_addr(t2, gpa, level)),
            ) by {
                assert(t2 == t);
            }
        }
    }
    if forall|t: u64| #[trigger] dead.contains(t) ==> dead_ok(pm, set![t]) {
        assert forall|t: u64, gpa: u64, level: nat| dead.contains(t) implies !npt_present(
            #[trigger] pm(entry_addr(t, gpa, level)),
        ) by {
            assert(dead_ok(pm, set![t]));
            assert(set![t].contains(t));
        }
    }
}

} // verus!
