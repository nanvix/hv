// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::hypercall::interrupt::delivered;
use hv_spec::prim::PartitionId;
use hv_spec::state::{Partition, Receipt, State};
use vstd::prelude::*;

use crate::partition::Partitions;
use crate::partition::vp::proofs::lemma_vps_changed;
use crate::partition::vp::spec::only_vps;
use crate::ports::interrupt::Receipts;
use crate::ports::interrupt::finalized::{Scanned, refreshed};
use crate::ports::interrupt::spec::framed;
use crate::ports::spec::stage_b;
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown, Vps};

verus! {

pub(super) proof fn lemma_child<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    t: Partitions<A, S, E, I, V>,
    s: State,
    p: PartitionId,
)
    requires
        t.refines(s),
        s.is_child(p),
        s.partitions[p].apic,
    ensures
        t.live(p),
        p <= u16::MAX,
        t.vps.wf(),
        t.child(p).phase@ == s.partitions[p].phase,
        t.vps.phase(p) == Some(s.partitions[p].phase),
        t.vps.vps(p) == s.partitions[p].vps,
        forall|i: nat| #[trigger]
            s.partitions[p].vps.contains_key(i) ==> stage_b(s.partitions[p].vps[i]),
{
    assert(s.partitions[p] == t.child_view(p));
    assert forall|i: nat| #[trigger] s.partitions[p].vps.contains_key(i) implies stage_b(
        s.partitions[p].vps[i],
    ) by {
        assert(stage_b(t.vps.vps(p)[i]) == t.child(p).apic);
    }
}

/// The port already applied `took`. Delivery keeps the run state of every VP, and even a fixed
/// receipt's APIC write keeps the registers that identify a stage B VP.
pub(super) proof fn lemma_delivered<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    took: Receipts,
)
    requires
        before.refines(pre),
        pre.is_child(p),
        pre.partitions[p].apic,
        after == (Partitions { vps: after.vps, ..before }),
        only_vps(before.vps, after.vps, p),
        after.vps.vps(p) == delivered(pre.partitions[p], p, took).vps,
    ensures
        after.refines(pre.with_partition(p, delivered(pre.partitions[p], p, took))),
        crate::partition::o1::call::kept(after, before),
{
    lemma_child(before, pre, p);
    reveal(delivered);
    assert(after.vps.vps(p).dom() =~= before.vps.vps(p).dom());
    assert forall|i: nat| #[trigger] after.vps.vps(p).contains_key(i) implies {
        &&& after.vps.vps(p)[i].run == before.vps.vps(p)[i].run
        &&& stage_b(after.vps.vps(p)[i]) == stage_b(before.vps.vps(p)[i])
    } by {
        assert(stage_b(pre.partitions[p].vps[i]));
        if took.contains_key(i) {
            match took[i].1 {
                Receipt::Fixed { .. } => {},
                Receipt::Pend => {},
                Receipt::Dropped => {},
            }
        }
    }
    lemma_vps_changed(before, after, pre, p);
}

/// The port's finalized scan of child `p`, `s`, changed only the views of the VPs that it held: their
/// registers and pending events, keeping them stage B (`ports::interrupt::finalized::refreshed`).
/// So the table refines `pre` with the child's new views, and keeps itself.
pub(super) proof fn lemma_refreshed<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    p: PartitionId,
    s: Scanned,
)
    requires
        before.refines(pre),
        pre.is_child(p),
        pre.partitions[p].apic,
        after == (Partitions { vps: after.vps, ..before }),
        after.vps.wf(),
        framed(&before.vps, &after.vps, p),
        refreshed(before.vps.vps(p), after.vps.vps(p), p, s),
    ensures
        after.refines(
            pre.with_partition(p, Partition { vps: after.vps.vps(p), ..pre.partitions[p] }),
        ),
        crate::partition::o1::call::kept(after, before),
{
    lemma_child(before, pre, p);
    assert forall|i: nat| #[trigger] after.vps.vps(p).contains_key(i) implies {
        &&& after.vps.vps(p)[i].run == before.vps.vps(p)[i].run
        &&& stage_b(after.vps.vps(p)[i]) == stage_b(before.vps.vps(p)[i])
    } by {
        assert(stage_b(pre.partitions[p].vps[i]));
    }
    lemma_vps_changed(before, after, pre, p);
}

} // verus!
