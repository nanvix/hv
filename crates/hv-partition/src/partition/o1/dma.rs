// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where devices' writes land, between calls (T4's O1, and the IOMMUs' own tables).
//!
//! A device's write reaches only a frame that its IOMMU's walks and caches allow (the port's
//! `dma_reaches`, as the vendor's hardware model has it). While physical memory holds the IOMMUs'
//! tables and each IOMMU's caches are within bounds (`dma_ok`), that's a frame that the root's
//! identity domain translates to itself, or a stale one (the port's `lemma_dma_reach`). Between
//! calls no drain is pending, so no frame is stale, and no domain translates to one of hv's frames
//! (T2). So a device's write reaches no frame of hv's (`lemma_device_write`). Every table, each
//! EPT's and the IOMMUs', is in one of hv's frames (`lemma_tables_hv`, `lemma_iommu_tables_hv`), so
//! devices' writes keep what physical memory holds of every table (`lemma_devices_writes`). DMA
//! that an IOMMU admitted and that is still in flight writes none of hv's RAM either
//! (`lemma_pending_write`), so the pool takes no frame that such DMA may still write (#932).

use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
use hv_hwspec::iommu::IommuModel;
use hv_paging::table::spec::agrees;
use hv_spec::invariant::inv;
use hv_spec::prim::*;
use hv_spec::state::State;
use hv_spec::theorems::proofs::lemma_inv_t2;
use vstd::prelude::*;

use super::hold::units::pending_ok;
use super::*;

verus! {

/// Whether physical memory `pm2` differs from `pm` only where devices may write through the IOMMUs
/// of `iommu`, by what each IOMMU `i` walks in `pm` and caches, `caches(i)`.
pub open spec fn devices_wrote<I: Iommu>(
    iommu: I,
    pm: PhysMem,
    pm2: PhysMem,
    caches: spec_fn(nat) -> I::Cache,
) -> bool {
    forall|a: PhysAddr| #[trigger]
        pm2(a) != pm(a) ==> exists|i: nat|
            i < iommu.units() && #[trigger] I::Model::dma_reaches(
                pm,
                iommu.unit_caps(i),
                caches(i),
                a,
            )
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Between calls, every table of the IOMMUs is in one of hv's frames: in their reserve, which
    /// the table's invariant keeps in hv's own memory.
    pub proof fn lemma_iommu_tables_hv(&self, st: State, t: u64)
        requires
            self.refines(st),
            self.domain().memory().contains_key(t),
        ensures
            t % 4096 == 0,
            st.hv_owned((t / 4096) as nat),
    {
        self.domain().lemma_tables();
        let f = (t / 4096) as nat;
        assert(self.domain().tables().contains(f));
        assert(self.domain().reserve().contains(f));
    }

    /// Between calls, DMA through IOMMU `i`, which caches `cache`, reaches a frame that isn't one
    /// of hv's, while physical memory `pm` holds the IOMMUs' tables. The root's identity domain
    /// translates the frame to itself (`lemma_dma_reach`, with no stale frame while no drain is
    /// pending), and no domain translates to one of hv's frames (T2).
    pub proof fn lemma_device_write(
        &self,
        st: State,
        pm: PhysMem,
        i: nat,
        cache: I::Cache,
        a: PhysAddr,
    )
        requires
            self.runs(st),
            inv(st),
            agrees(pm, self.domain().memory()),
            i < self.domain().units(),
            self.domain().dma_ok(pm, i, cache),
            I::Model::dma_reaches(pm, self.domain().unit_caps(i), cache, a),
        ensures
            !st.hv_owned(frame_number(a) as nat),
    {
        self.domain().lemma_dma_reach(pm, i, cache, a);
        let f = frame_number(a) as nat;
        assert(self.domain().stale().is_empty());
        assert(!self.domain().stale().contains(f));
        assert(st.domains.dom() == set![ROOT_DOMAIN]);
        assert(st.domains.contains_key(ROOT_DOMAIN));
        assert(st.domains[ROOT_DOMAIN].map == self.domain().view());
        lemma_inv_t2(st);
        assert(!st.hv_owned(st.domains[ROOT_DOMAIN].map[f].frame));
    }

    /// Between calls, devices' writes keep what physical memory holds of every table, each EPT's,
    /// as a processor of cache model `C` reads it, and the IOMMUs': each reaches a frame that isn't
    /// one of hv's (`lemma_device_write`).
    pub proof fn lemma_devices_writes<C: CacheModel>(
        &self,
        st: State,
        pm: PhysMem,
        pm2: PhysMem,
        caches: spec_fn(nat) -> I::Cache,
    )
        requires
            self.runs(st),
            inv(st),
            self.mem_ok::<C>(pm),
            agrees(pm, self.domain().memory()),
            forall|i: nat|
                i < self.domain().units() ==> #[trigger] self.domain().dma_ok(pm, i, caches(i)),
            devices_wrote(self.domain(), pm, pm2, caches),
        ensures
            self.mem_ok::<C>(pm2),
            agrees(pm2, self.domain().memory()),
    {
        assert forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) implies !st.hv_owned(
            frame_number(a) as nat,
        ) by {
            let i = choose|i: nat|
                i < self.domain().units() && #[trigger] I::Model::dma_reaches(
                    pm,
                    self.domain().unit_caps(i),
                    caches(i),
                    a,
                );
            self.lemma_device_write(st, pm, i, caches(i), a);
        }
        self.lemma_unowned_writes::<C>(self.unrun(st), pm, pm2);
    }

    /// Between calls, a request that IOMMU `i` admitted and that is still in flight (`p`, one of
    /// `pending`, which `pending_ok` bounds) writes no frame of hv's that is RAM (`ram`), such as the
    /// pool's: one that isn't RAM, such as an IOMMU's registers, the drain needn't cover. No
    /// drain is pending, so no frame is stale, and the root's identity domain translates no
    /// frame to one of hv's (T2): so the pool takes a frame that a hide took from the domain only
    /// once the drain's invalidation has drained the DMA that the IOMMUs admitted to it (#932).
    pub proof fn lemma_pending_write(
        &self,
        st: State,
        i: nat,
        ram: Set<Frame>,
        pending: Set<<I::Model as IommuModel>::Pending>,
        p: <I::Model as IommuModel>::Pending,
    )
        requires
            self.runs(st),
            inv(st),
            pending_ok(self.domain(), None, i, ram, pending),
            pending.contains(p),
        ensures
            ram.contains(I::Model::pending_frame(p)) ==> !st.hv_owned(I::Model::pending_frame(p)),
    {
        let f = I::Model::pending_frame(p);
        assert(self.domain().stale().is_empty());
        if ram.contains(f) && st.hv_owned(f) {
            assert(self.domain().view().contains_key(f));
            assert(st.domains.contains_key(ROOT_DOMAIN));
            assert(st.domains[ROOT_DOMAIN].map == self.domain().view());
            lemma_inv_t2(st);
            assert(st.domains[ROOT_DOMAIN].map[f].frame == f);
        }
    }
}

} // verus!
