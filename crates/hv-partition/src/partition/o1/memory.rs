// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What physical memory holds of every table that hardware walks, between calls: each EPT's
//! current memory (`mem_ok`, for T4's O1) and the IOMMUs' tables (what hv-iommu's DMA lemmas read).
//!
//! Every one of those tables is in one of hv's frames: a child's EPT tables in its pool frames,
//! the root's EPT tables and the IOMMUs' tables in their reserves, which `Partitions::new` checks
//! are in hv's own memory. Between calls no table is dropped and unreleased. So writes to frames
//! that aren't hv's keep what physical memory holds of every table (`lemma_unowned_writes`):
//! guests' writes (`lemma_guest_write`) and devices' writes (`lemma_device_write`) are such
//! writes.

use hv_hwspec::addr::{PhysAddr, PhysMem, frame_number};
use hv_paging::ept::cache::{dead_ok, lemma_mem_kept, written_within};
use hv_paging::table::spec::agrees;
use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::super::spec::pends;
use super::*;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// Between calls, writes to frames that aren't hv's keep what physical memory holds of every
    /// table: each EPT's current memory, with no table dropped and unreleased, and the IOMMUs'
    /// tables.
    pub proof fn lemma_unowned_writes(&self, st: State, pm: PhysMem, pm2: PhysMem)
        requires
            self.refines(st),
            self.mem_ok(pm),
            agrees(pm, self.domain().memory()),
            forall|a: PhysAddr| #[trigger] pm2(a) != pm(a) ==> !st.hv_owned(frame_number(a) as nat),
        ensures
            self.mem_ok(pm2),
            agrees(pm2, self.domain().memory()),
    {
        let written = |f: u64| !st.hv_owned(f as nat);
        assert(written_within(pm, pm2, written));
        assert forall|f: Frame| !#[trigger] self.quarantine@.contains_key(f) by {
            if self.quarantine@.contains_key(f) {
                assert(pends(self.pending, self.quarantine@[f]));
            }
        }
        assert forall|p: PartitionId| #[trigger] self.ept_partition(p) implies agrees(
            pm2,
            self.ept_history(p).last(),
        ) && dead_ok(pm2, self.dead()(p)) by {
            assert forall|t: u64| !#[trigger] self.dead()(p).contains(t) by {
                assert(!self.quarantine@.contains_key((t / 4096) as nat));
            }
            assert forall|t: u64| #[trigger] self.ept_history(p).last().contains_key(t) implies t
                % 0x1000 == 0 && !written(t >> 12) by {
                self.lemma_tables_hv(st, p, t);
                assert(t >> 12 == t / 4096) by (bit_vector);
            }
            lemma_mem_kept(pm, pm2, self.ept_history(p).last(), self.dead()(p), written);
        }
        assert forall|t: u64| #[trigger] self.domain().memory().contains_key(t) implies t % 0x1000
            == 0 && !written(t >> 12) by {
            self.lemma_iommu_tables_hv(st, t);
            assert(t >> 12 == t / 4096) by (bit_vector);
        }
        lemma_mem_kept(pm, pm2, self.domain().memory(), Set::empty(), written);
    }
}

} // verus!
