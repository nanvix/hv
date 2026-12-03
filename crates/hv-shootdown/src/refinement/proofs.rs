// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The protocol's invariant gives hv-spec's invariant for the CPUs' caches.

use vstd::prelude::*;

use hv_spec::invariant::inv_tlbs;
use hv_spec::state::{IotlbEntry, State};

use super::*;
use crate::protocol::Phase;
use crate::protocol::proofs::{lemma_free, lemma_stale};

verus! {

broadcast use {
    vstd::set_lib::range_set_properties,
    Set::lemma_map_contains,
    Set::lemma_flatten_contains,
};

/// A translation that CPU `c` may cache comes from some generation `u` of its partition `p`,
/// between the generation `t` of one of the CPU's pairs and p's current one.
proof fn lemma_source(s: ShootdownProtocol::State, h: History, c: CpuId, e: TlbEntry) -> (r: (
    nat,
    nat,
))
    requires
        abs_tlb(s, h, c).contains(e),
    ensures
        s.local[c].tlb.contains((e.partition, r.0)),
        r.0 <= r.1 <= s.gens[e.partition],
        h[(e.partition, r.1)].contains_key(e.gfn),
        e.mapping == h[(e.partition, r.1)][e.gfn],
{
    let pair = choose|pair: (nat, nat)| #[trigger]
        s.local[c].tlb.contains(pair) && since(h, pair.0, pair.1, s.gens[pair.0]).contains(e);
    let (p, t) = pair;
    let u = choose|u: nat| #[trigger]
        Set::<nat>::range(t, s.gens[p] + 1).contains(u) && held(h, p, u).contains(e);
    (t, u)
}

/// With no unmap or retirement in progress, an hv-spec state whose CPUs are the protocol's keeps
/// hv-spec's invariant for caches, given that each CPU is inside the partition that it runs, the
/// history holds the live partitions' address spaces at their generations, and the IOTLBs hold
/// current translations only.
pub proof fn lemma_inv_tlbs(s: ShootdownProtocol::State, h: History, st: State)
    requires
        s.invariant(),
        forall|p: nat| #[trigger] s.ops.contains_key(p) ==> s.ops[p] is Live || s.ops[p] is Free,
        st.last_gen == s.last,
        forall|p: PartitionId| #[trigger]
            st.partitions.contains_key(p) <==> s.ops.contains_key(p) && s.ops[p] is Live,
        forall|p: PartitionId| #[trigger]
            st.partitions.contains_key(p) ==> {
                &&& st.partitions[p].ept_gen == s.gens[p]
                &&& h.contains_key((p, s.gens[p]))
                &&& h[(p, s.gens[p])] == st.aspace(p)
            },
        forall|c: CpuId| #[trigger]
            st.cpus.contains_key(c) ==> {
                &&& s.local.contains_key(c)
                &&& st.cpus[c] == abs_cpu(s, h, c, st.cpus[c].mode)
                &&& s.local[c].phase == (Phase::Inside { p: st.running(c).partition })
            },
        forall|e: IotlbEntry| #[trigger] st.iotlb.contains(e) ==> st.iotlb_current(e),
    ensures
        inv_tlbs(st),
{
    assert forall|p: PartitionId| #[trigger]
        st.partitions.contains_key(p) implies st.partitions[p].ept_gen <= st.last_gen by {
        assert(s.gens.contains_key(p));
    }
    assert forall|c: CpuId, p: PartitionId|
        st.cpus.contains_key(c) implies #[trigger] st.cpus[c].flushed_gen(p) <= st.last_gen by {
        assert(s.local[c].ok(s.gens, s.last));
    }
    assert forall|c: CpuId, e: TlbEntry|
        st.cpus.contains_key(c) && #[trigger] st.cpus[c].tlb.contains(e) implies {
        &&& st.partitions.contains_key(e.partition)
        &&& !st.tlb_current(e) ==> {
            &&& st.running(c).partition != e.partition
            &&& st.partitions.contains_key(e.partition) ==> st.cpus[c].flushed_gen(e.partition)
                < st.partitions[e.partition].ept_gen
        }
    } by {
        let p = e.partition;
        let (t, u) = lemma_source(s, h, c, e);
        assert(s.local[c].ok(s.gens, s.last));
        assert(s.ops.contains_key(p));
        if s.ops[p] is Free {
            lemma_free(s, c, p);
        }
        if !st.tlb_current(e) {
            assert(st.partitions.contains_key(p));
            if u == s.gens[p] {
                assert(h[(p, u)] == st.aspace(p));
                assert(st.aspace(p).contains_key(e.gfn));
                assert(st.aspace(p)[e.gfn] == e.mapping);
                assert(st.tlb_current(e));
            }
            lemma_stale(s, c, p, t);
        }
    }
}

} // verus!
