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
//! memories translates (`lemma_translate`), and evictions and fills keep `tlb_ok` (`lemma_evict`,
//! `lemma_fill`). Which mappings are under a root is the ASID pool's to say (hv-svm's
//! `Caches::under`), so `tlb_ok` reads no tag.

use vstd::prelude::*;

use hv_hwspec::addr::{Perms, PhysAddr, PhysMem, frame_number};
use hv_hwspec::bits::mask;
use hv_hwspec::svm::npt::{
    NptCaps, NptResult, NptTranslation, npt_entry_perms, npt_is_leaf, npt_levels, npt_phys_addr,
    npt_present, npt_reach, npt_walk,
};
use hv_hwspec::svm::tlb::proofs::{
    lemma_npt_fresh_cached_mapping, lemma_npt_reaches, npt_root_reaches,
};
use hv_hwspec::svm::tlb::{
    LinearCached, NestedCached, SvmTlbContext, SvmTlbState, linear_may_cache, nested_usable,
    npt_may_cache, npt_may_translate, npt_resume_from, npt_walk_reaches, svm_tlb_evicts,
    svm_tlb_fill,
};
use hv_hwspec::table::entry_addr;

use super::Npt;
use super::proofs::reach::{
    lemma_reaches_agree, lemma_reaches_covered, lemma_reaches_table, lemma_walk_from_agree,
    lemma_walk_mem,
};
use super::spec::walk_result;
use crate::cache::walks_ok;
use crate::table::spec::{agrees, walk, walk_wf};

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
proof fn lemma_reach(caps: NptCaps, gpa: u64)
    requires
        npt_levels(caps) == 4,
        gpa >> npt_reach(caps) == 0,
    ensures
        gpa < 0x1_0000_0000_0000,
{
    assert(npt_reach(caps) == 48);
    assert(gpa >> 48u64 == 0 ==> gpa < 0x1_0000_0000_0000) by (bit_vector);
}

/// The first entry that a nested walk from N_CR3 `ncr3` reads is the one that a walk from the root
/// table that it names reads, so the walks from both reach the same nested mappings.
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
    let root = ncr3_root(ncr3);
    hv_hwspec::bits::proofs::lemma_address_masks();
    assert(root & 0x000f_ffff_ffff_f000 == ncr3 & 0x000f_ffff_ffff_f000) by (bit_vector)
        requires
            root == ncr3 & 0x000f_ffff_ffff_f000,
    ;
    assert(entry_addr(ncr3, gpa, 4) == entry_addr(root, gpa, 4));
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

} // verus!
