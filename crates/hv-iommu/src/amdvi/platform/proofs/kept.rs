// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas: hides, reveals, and drains keep what hv-hwspec's `amdvi` reads of each IOMMU
//! (`AmdVi::lemma_regs_kept`); hides and reveals keep each IOMMU's caches holding only what hv
//! allows, through each of their writes to the domain's tables (`AmdVi::lemma_cache_kept` and
//! `AmdVi::lemma_write`): every DeviceID keeps its entry, a walk keeps reaching the page directory
//! entries that it reached, and an entry at which a walk faulted is harmless, since hv writes
//! absent entries as zero.

use vstd::prelude::*;

use super::lemma_like_refl;
use crate::amdvi::cache::{cache_ok, same_dtes, tables_ok, translation_ok};
use crate::amdvi::dte::DOMAIN;
use crate::amdvi::dte::proofs::lemma_entry;
use crate::amdvi::io_table::AmdIo;
use crate::amdvi::mmio::Bus;
use crate::amdvi::platform::AmdVi;
use crate::amdvi::platform::spec::regs_of;
use crate::amdvi::queue::spec::kept;
use crate::domain::Domain;
use hv_hwspec::addr::{DmaAddr, Perms, PhysMem};
use hv_hwspec::amdvi::cache::proofs::{
    lemma_well_formed_faults_harmless, lemma_well_formed_not_open, no_cache, nonpresent_inert,
    pde_harmless, tables_well_formed, walk_well_formed,
};
use hv_hwspec::amdvi::cache::{
    AmdViCache, DteCached, PdeCached, TranslationCached, dte_may_cache, dte_may_use, may_walk_open,
    pde_faults, pde_may_cache, pde_reaches, translation_may_cache, walk_faults_at,
};
use hv_hwspec::amdvi::{AmdViRegs, Dte, dte, dte_mode, dte_perms, dte_unmodeled};
use hv_hwspec::bits::mask;
use hv_paging::mem::{FrameAlloc, TableMem};
use hv_paging::table::proofs::lemma_agrees_submap;
use hv_paging::table::spec::agrees;

verus! {

impl<B: Bus, M: TableMem, A: FrameAlloc> AmdVi<B, M, A> {
    /// What hv-hwspec's `amdvi` may read of IOMMU `i` (`regs_of`) is the same for `new`, this
    /// AMD-Vi after hides, reveals, and drains: they change only the IOMMU's command buffer tail
    /// and which commands hv handed it and which finished (`queue::spec::kept`), none of which
    /// `regs_of` reads.
    pub proof fn lemma_regs_kept(&self, new: &Self, i: int, regs: AmdViRegs)
        requires
            self.kept_by(new),
            0 <= i < self.units().len(),
        ensures
            new.units().len() == self.units().len(),
            regs_of(new.units()[i], regs) == regs_of(self.units()[i], regs),
    {
        assert(kept(self.units@[i].regs.hw(), new.units@[i].regs.hw()));
    }

    /// The entry that IOMMU `i`, with registers `regs`, may use for DeviceID `j` with nothing
    /// cached, in physical memory `pm`, which holds `memory()`, is hv's: Mode 4, the domain's root,
    /// and no bit outside the model, with well-formed tables whose absent entries are inert.
    proof fn lemma_used(&self, pm: PhysMem, i: int, regs: AmdViRegs, j: u16, d: Dte)
        requires
            self.wf(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            dte_may_use(pm, regs, no_cache(), j, d),
        ensures
            dte(pm, regs, j) == Some(d),
            dte_mode(d) == 4 && d.lo & mask(51, 12) == self.domain.spec_root() && !dte_unmodeled(d),
            regs.hats_levels >= 4,
            agrees(pm, self.domain.contents()),
            tables_well_formed(pm, regs, d),
            nonpresent_inert(pm, regs, d),
    {
        self.lemma_dtes(pm, i, regs);
        assert(!no_cache().dtes.contains(DteCached { device_id: j, dte: d }));
        lemma_entry(self.domain.spec_root(), self.sysmgt@[j as int] as u64);
        self.domain.lemma_tables_ok(pm, regs, d);
    }

    /// Physical memory `pm`, which holds this AMD-Vi's tables, and `pn`, which holds those of
    /// `new`, this AMD-Vi after hides, reveals, and drains, give IOMMU `i`, with registers `regs`,
    /// the same entry for every DeviceID: those keep the device table and the domain's root.
    proof fn lemma_same_dtes(&self, new: &Self, i: int, pm: PhysMem, pn: PhysMem, regs: AmdViRegs)
        requires
            self.wf(),
            new.wf(),
            self.kept_by(new),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            agrees(pn, new.memory()),
        ensures
            same_dtes(pm, pn, regs),
    {
        self.lemma_regs_kept(new, i, regs);
        self.lemma_dtes(pm, i, regs);
        new.lemma_dtes(pn, i, regs);
    }

    /// A page directory entry that IOMMU `i`, with registers `regs`, may cache with nothing else
    /// cached, from physical memory `pm`, which holds this AMD-Vi's tables, it may cache so from
    /// memory `pn`, which holds those of `new`, this AMD-Vi after hides and reveals, unless it's
    /// harmless (`pde_harmless`). A walk that reached it reaches it still
    /// (`Domain::lemma_reaches`). One that faulted at it faulted at an absent entry, which hv
    /// writes as zero (hwspec's `lemma_well_formed_faults_harmless`): the leaf of a hidden frame,
    /// which a reveal may since have replaced, for one. No walk through hv's tables is open.
    proof fn lemma_pde_kept(
        &self,
        new: &Self,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        regs: AmdViRegs,
        c: PdeCached,
    )
        requires
            self.wf(),
            new.wf(),
            self.kept_by(new),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            agrees(pn, new.memory()),
            same_dtes(pm, pn, regs),
            pde_may_cache(pm, regs, no_cache(), c),
        ensures
            pde_may_cache(pn, regs, no_cache(), c) || pde_harmless(c),
    {
        let nc = no_cache();
        assert(forall|p: PdeCached| !#[trigger] nc.pdes.contains(p));
        assert(forall|e: TranslationCached| !#[trigger] nc.translations.contains(e));
        let (j, d, a) = choose|j: u16, d: Dte, a: DmaAddr|
            #![trigger dte_may_use(pm, regs, nc, j, d), pde_reaches(pm, regs, nc, d, a, c)]
            #![trigger dte_may_use(pm, regs, nc, j, d), pde_faults(pm, regs, nc, d, a, c)]
            #![trigger dte_may_use(pm, regs, nc, j, d), may_walk_open(pm, regs, nc, d, a)]
            dte_may_use(pm, regs, nc, j, d) && {
                ||| pde_reaches(pm, regs, nc, d, a, c)
                ||| pde_faults(pm, regs, nc, d, a, c)
                ||| may_walk_open(pm, regs, nc, d, a)
            };
        self.lemma_used(pm, i, regs, j, d);
        let root = d.lo & mask(51, 12);
        if pde_reaches(pm, regs, nc, d, a, c) {
            new.lemma_agrees(pn);
            self.domain.lemma_reaches(&new.domain, pm, pn, regs, a, c);
            assert(dte_may_use(pn, regs, nc, j, d) && pde_reaches(pn, regs, nc, d, a, c));
        } else if pde_faults(pm, regs, nc, d, a, c) {
            lemma_well_formed_faults_harmless(pm, regs, d);
            assert(walk_faults_at(pm, regs, a, dte_mode(d) as nat, root, Perms::all(), c));
        } else {
            assert(walk_well_formed(pm, regs, a, dte_mode(d) as nat, root));
            lemma_well_formed_not_open(pm, regs, a, 4, root, dte_perms(d));
            lemma_well_formed_not_open(pm, regs, a, 4, root, Perms::all());
        }
    }

    /// Hides and reveals keep IOMMU `i`'s caches holding only what hv allows: when `new` is this
    /// AMD-Vi after them, caches that did so, for registers `regs`, in physical memory `pm`, which
    /// holds this AMD-Vi's tables, do so in memory `pn`, which holds `new`'s. Every DeviceID keeps
    /// its entry, so the cached translations still come from memories with the entries in memory,
    /// and the cached page directory entries are ones that a walk reaches, or harmless ones.
    pub proof fn lemma_cache_kept(
        &self,
        new: &Self,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        allowed: Set<nat>,
    )
        requires
            self.wf(),
            new.wf(),
            self.kept_by(new),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.memory()),
            agrees(pn, new.memory()),
            cache_ok(pm, regs, cache, allowed),
        ensures
            cache_ok(pn, regs, cache, allowed),
    {
        self.lemma_same_dtes(new, i, pm, pn, regs);
        assert forall|c: DteCached| #[trigger] cache.dtes.contains(c) implies dte_may_cache(
            pn,
            regs,
            c,
        ) by {
            assert(dte(pm, regs, c.device_id) == dte(pn, regs, c.device_id));
        }
        assert forall|c: PdeCached| #[trigger]
            cache.pdes.contains(c) && c.domain == DOMAIN as u64 implies pde_may_cache(
            pn,
            regs,
            no_cache(),
            c,
        ) || pde_harmless(c) by {
            if !pde_harmless(c) {
                self.lemma_pde_kept(new, i, pm, pn, regs, c);
            }
        }
        assert forall|e: TranslationCached| #[trigger]
            cache.translations.contains(e) && e.domain == DOMAIN as u64 implies translation_ok(
            pn,
            regs,
            e,
            allowed,
        ) by {
            let m = choose|m: PhysMem| #[trigger]
                translation_may_cache(m, regs, no_cache(), e) && same_dtes(m, pm, regs)
                    && tables_ok(m, regs, allowed);
            assert(same_dtes(m, pn, regs));
        }
    }

    /// Each write of hides and reveals keeps IOMMU `i`'s caches holding only what hv allows, if
    /// the allowed frames include those that this AMD-Vi or `new`, this AMD-Vi after them, maps.
    /// Change `k` of `new`'s history took the domain's tables from memory `pm` to memory `pn`,
    /// both of which hold the device table: caches that held only what hv allows, for registers
    /// `regs`, in `pm` do so in `pn`, which holds tables like hv's, through which DMA reaches only
    /// allowed frames. A reveal's write turns present a leaf that the caches may hold as the entry
    /// at which a walk faulted, which grants nothing and leads no walk further (`lemma_pde_kept`).
    pub proof fn lemma_write(
        &self,
        new: &Self,
        k: int,
        i: int,
        pm: PhysMem,
        pn: PhysMem,
        regs: AmdViRegs,
        cache: AmdViCache,
        allowed: Set<nat>,
    )
        requires
            self.wf(),
            self.written(new),
            self.history().len() <= k < new.history().len(),
            0 <= i < self.units().len(),
            regs_of(self.units()[i], regs),
            agrees(pm, self.dev_tab_contents()),
            agrees(pm, self.before(new, k)),
            agrees(pn, self.dev_tab_contents()),
            agrees(pn, new.history()[k]),
            self.mapped() + new.mapped() <= allowed,
            cache_ok(pm, regs, cache, allowed),
        ensures
            cache_ok(pn, regs, cache, allowed),
            tables_ok(pn, regs, allowed),
    {
        assert(self.domain.written_at(&new.domain, k));
        let (d, e) = choose|d: Domain<AmdIo, M, A>, e: Domain<AmdIo, M, A>| #[trigger]
            self.domain.write_by(&new.domain, k, d, e);
        lemma_agrees_submap(pm, self.before(new, k), d.contents());
        lemma_agrees_submap(pn, new.history()[k], e.contents());
        lemma_agrees_union(pm, self.dev_tab.contents(), d.contents());
        lemma_agrees_union(pn, self.dev_tab.contents(), e.contents());
        // `wf` asks that the stale frames be hidden ones, and `d` may not hide them; `cache_ok`
        // takes the allowed frames as a parameter, so emptying the stale ones drops nothing.
        let before = AmdVi { domain: d, stale: Ghost(Set::empty()), ..*self };
        let after = AmdVi { domain: e, ..before };
        lemma_like_refl(self.units@);
        before.lemma_cache_kept(&after, i, pm, pn, regs, cache, allowed);
        after.lemma_memory(pn, i, regs, allowed);
    }
}

/// Physical memory that holds the frames of `a` and those of `b`, with their entries, holds those
/// of their union.
proof fn lemma_agrees_union(pm: PhysMem, a: Map<u64, Seq<u64>>, b: Map<u64, Seq<u64>>)
    requires
        agrees(pm, a),
        agrees(pm, b),
    ensures
        agrees(pm, a.union_prefer_right(b)),
{
    let u = a.union_prefer_right(b);
    assert forall|t: u64, i: u64|
        #![trigger u[t][i as int]]
        u.contains_key(t) && i < 512 implies pm(t | (i << 3)) == u[t][i as int] by {
        if b.contains_key(t) {
            assert(u[t][i as int] == b[t][i as int]);
        } else {
            assert(u[t][i as int] == a[t][i as int]);
        }
    }
}

} // verus!
