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
//! (`lemma_translate`), and evictions and INVEPT keep `tlb_ok` (`lemma_evict`, `lemma_invept`).

use vstd::prelude::*;

use hv_hwspec::addr::{Perms, PhysAddr, PhysMem, frame_number};
use hv_hwspec::bits::mask;
use hv_hwspec::ept::{
    EptCaps, EptResult, EptTranslation, ept_is_leaf, ept_levels, ept_phys_addr, ept_present,
    ept_walk, eptrta,
};
use hv_hwspec::table::entry_addr;
use hv_hwspec::tlb::proofs::{lemma_fresh_cached_mapping, lemma_reaches, root_reaches};
use hv_hwspec::tlb::{
    CombinedCached, GuestPhysCached, InveptType, TlbState, ept_may_translate, ept_walk_reaches,
    invept, resume_from, tlb_evicts, usable_for,
};

use super::Ept;
use super::proofs::{
    lemma_reaches_covered, lemma_reaches_table, lemma_walk_from_agree, lemma_walk_mem,
};
use super::spec::walk_result;
use crate::table::spec::{agrees, walk, walk_wf};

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

} // verus!
