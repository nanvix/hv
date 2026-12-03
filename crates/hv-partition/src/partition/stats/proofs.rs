// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::prim::*;
use hv_spec::state::State;
use vstd::prelude::*;

use super::*;
use crate::partition::spec::tsc_offset_of;
use crate::ports::spec::pool_of;

verus! {

/// A change of the children's counts alone, as `count` makes, keeps the table's refinement: the
/// same slots hold children, with the same phases, address spaces, and TSC offsets, and the VP
/// directory is the same.
pub(in crate::partition) proof fn lemma_counted<
    A: AddressSpace,
    S: Shootdown,
    E: RootEpt,
    I: Iommu,
    V: Vps,
>(before: Partitions<A, S, E, I, V>, after: Partitions<A, S, E, I, V>, s: State)
    requires
        before.refines_reps(s),
        after.frames == before.frames,
        after.root == before.root,
        after.cpus == before.cpus,
        after.pending == before.pending,
        after.vps == before.vps,
        after.quarantine == before.quarantine,
        after.history == before.history,
        after.from == before.from,
        after.root_flushed == before.root_flushed,
        after.children@.len() == before.children@.len(),
        forall|q: int|
            0 <= q < before.children@.len() ==> (#[trigger] after.children@[q] is Some
                <==> before.children@[q] is Some),
        forall|q: int|
            0 <= q < before.children@.len() && before.children@[q] is Some ==> {
                &&& (#[trigger] after.children@[q])->0.phase == before.children@[q]->0.phase
                &&& after.children@[q]->0.space == before.children@[q]->0.space
                &&& after.children@[q]->0.tsc_offset == before.children@[q]->0.tsc_offset
            },
    ensures
        after.refines_reps(s),
{
    assert(after.children@[0] is Some <==> before.children@[0] is Some);
    assert forall|q: PartitionId| #[trigger] after.live(q) == before.live(q) by {
        if 0 < q < before.children@.len() {
            assert(after.children@[q as int] is Some <==> before.children@[q as int] is Some);
        }
    }
    assert forall|q: PartitionId| before.live(q) implies {
        &&& (#[trigger] after.child(q)).phase == before.child(q).phase
        &&& after.child(q).space == before.child(q).space
        &&& after.child(q).tsc_offset == before.child(q).tsc_offset
    } by {
        assert(before.children@[q as int] is Some);
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
        assert(after.live(q) == before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.child(q).space.tables().disjoint(before.vps.metadata(q)));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.vps.tsc_offset(q)
        == tsc_offset_of(after.child(q).tsc_offset) by {
        assert(before.vps.tsc_offset(q) == tsc_offset_of(before.child(q).tsc_offset));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
        assert(after.live(q) == before.live(q));
    }
    assert forall|q: PartitionId| #[trigger]
        after.cpus.generation(q) is Some <==> (q == ROOT || after.live(q)) by {
        assert(before.cpus.generation(q) is Some <==> (q == ROOT || before.live(q)));
        assert(after.live(q) == before.live(q));
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] s.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(s.partitions.contains_key(q) <==> before.live(q));
        assert(after.live(q) == before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies s.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        assert(s.partitions[q] == before.child_view(q));
    }
    crate::partition::proofs::lemma_caches_kept(before, after);
}

} // verus!
