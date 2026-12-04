// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T4 for the caches that hv's CPUs really hold (§4.5), assembled where the partition table keeps
//! what it needs: hv-shootdown's protocol state, part of which only the table's calls change
//! (`Shootdown::ops`, `gens`, `last`), the coverage of every partition's EPT (`covers`), and
//! paging-ept's `lemma_caches`, which turns them into hv-spec's invariant for the CPUs' caches.

use hv_shootdown::protocol::{Phase, ShootdownProtocol};
use hv_shootdown::refinement::proofs::lemma_caches;
use hv_shootdown::refinement::{abs_cpu, covered, holds, protocol_ok};
use hv_spec::invariant::inv_tlbs;
use hv_spec::prim::*;
use hv_spec::state::{IotlbEntry, State, TlbEntry};
use vstd::prelude::*;

use super::spec::*;
use super::*;

verus! {

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps> Partitions<A, S, E, I, V> {
    /// The fields of shootdown protocol state `s` that only the table's calls change, under its
    /// lock, are the table's: what each identifier is doing, its generation, and the last
    /// generation.
    pub open(super) spec fn agrees(&self, s: ShootdownProtocol::State) -> bool {
        &&& s.ops == self.cpus.ops()
        &&& s.gens == self.cpus.gens()
        &&& s.last == self.cpus.last()
    }

    /// The caches that the CPUs really hold are `reads`, as far as T4 needs, while the table refines
    /// `st`, for state `s` of hv-shootdown's protocol: its invariant holds and its fields that the
    /// table's lock holds are the table's, hv-spec's CPUs are the protocol's, each in the partition
    /// that it runs, the IOTLBs cache only current translations, and every CPU reads each
    /// partition's EPT only from the memories from the one at which a generation that it flushed
    /// began (O1). These are `lemma_t4`'s premises; hv-hypercall's `Model::caches` is that some `s`
    /// meets them.
    pub open spec fn caches_from(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        reads: spec_fn(CpuId) -> Set<TlbEntry>,
    ) -> bool {
        &&& protocol_ok(s)
        &&& self.agrees(s)
        &&& forall|c: CpuId| #[trigger]
            st.cpus.contains_key(c) ==> {
                &&& s.local.contains_key(c)
                &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
            }
        &&& forall|e: IotlbEntry| #[trigger] st.iotlb.contains(e) ==> st.iotlb_current(e)
        &&& forall|c: CpuId, e: TlbEntry|
            st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) ==> exists|t: nat, k: int|
                #![trigger s.local[c].tlb.contains((e.partition, t)), self.memories(e.partition)[k]]
                {
                    &&& s.local[c].tlb.contains((e.partition, t))
                    &&& self.start(e.partition, t) <= k < self.memories(e.partition).len()
                    &&& holds(self.memories(e.partition)[k], e.gfn, e.mapping)
                }
    }

    /// T4 between calls, for the caches that the CPUs really hold, `reads`: hv-spec's invariant
    /// for the CPUs' caches holds of `st`, which the table refines, and what each CPU really
    /// caches is within what hv-spec's CPU caches. It holds of any state `s` of the shootdown
    /// protocol whose invariant holds and whose fields that only the table's calls change are the
    /// table's, when hv-spec's CPUs are the protocol's, each in the partition that it runs, the
    /// IOTLBs cache only current translations, and every CPU reads each partition's EPT only from
    /// the memories from the one at which a generation that it flushed began (O1).
    pub proof fn lemma_t4(
        &self,
        st: State,
        s: ShootdownProtocol::State,
        reads: spec_fn(CpuId) -> Set<TlbEntry>,
    )
        requires
            self.refines(st),
            protocol_ok(s),
            self.agrees(s),
            forall|c: CpuId| #[trigger]
                st.cpus.contains_key(c) ==> {
                    &&& s.local.contains_key(c)
                    &&& st.cpus[c] == abs_cpu(s, self.history(), c, st.cpus[c].mode)
                    &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
                },
            forall|e: IotlbEntry| #[trigger] st.iotlb.contains(e) ==> st.iotlb_current(e),
            forall|c: CpuId, e: TlbEntry|
                st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) ==> exists|
                    t: nat,
                    k: int,
                |
                    #![trigger s.local[c].tlb.contains((e.partition, t)), self.memories(e.partition)[k]]
                    {
                        &&& s.local[c].tlb.contains((e.partition, t))
                        &&& self.start(e.partition, t) <= k < self.memories(e.partition).len()
                        &&& holds(self.memories(e.partition)[k], e.gfn, e.mapping)
                    },
        ensures
            inv_tlbs(st),
            forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> reads(c) <= st.cpus[c].tlb,
    {
        self.cpus.lemma_view();
        let h = self.history();
        let mems = |p: PartitionId| self.memories(p);
        let from = |p: PartitionId, t: nat| self.start(p, t);
        // Between calls, no unmap is in progress, and no retirement is.
        assert forall|p: nat| #[trigger] s.ops.contains_key(p) implies s.ops[p] is Live
            || s.ops[p] is Free by {
            assert(!self.cpus.pending(p));
        }
        // The protocol's live identifiers are the partitions: the root and the children.
        assert forall|p: PartitionId| #[trigger]
            st.partitions.contains_key(p) <==> s.ops.contains_key(p) && s.ops[p] is Live by {
            if s.ops.contains_key(p) && s.ops[p] is Live {
                assert(self.cpus.generation(p) is Some);
            }
        }
        assert forall|p: PartitionId| #[trigger] st.partitions.contains_key(p) implies {
            &&& st.partitions[p].ept_gen == s.gens[p]
            &&& h.contains_key((p, s.gens[p]))
            &&& h[(p, s.gens[p])] == st.aspace(p)
        } by {
            self.lemma_covered(st, p, 0);
        }
        // Each pair in a CPU's TLB is of a live partition, at a generation up to the partition's,
        // whose EPT is covered from where that generation began.
        assert forall|c: CpuId, p: PartitionId, t: nat|
            st.cpus.contains_key(c) && #[trigger] s.local[c].tlb.contains((p, t)) implies covered(
            mems(p),
            from(p, t),
            h,
            p,
            t,
            s.gens[p],
        ) by {
            assert(s.local[c].ok(s.gens, s.last));
            assert(s.ops.contains_key(p));
            if s.ops[p] is Free {
                assert(s.local[c].clean(p));
            }
            self.lemma_covered(st, p, t);
        }
        lemma_caches(s, h, st, mems, from, reads);
    }

    /// `lemma_t4` for some state of the protocol that meets its premises: hv-hypercall's
    /// `Model::lemma_t4`.
    pub proof fn lemma_t4_caches(&self, st: State, reads: spec_fn(CpuId) -> Set<TlbEntry>)
        requires
            self.refines(st),
            exists|s: ShootdownProtocol::State| self.caches_from(st, s, reads),
        ensures
            inv_tlbs(st),
            forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> reads(c) <= st.cpus[c].tlb,
    {
        let s = choose|s: ShootdownProtocol::State| self.caches_from(st, s, reads);
        self.lemma_t4(st, s, reads);
    }
}

} // verus!
