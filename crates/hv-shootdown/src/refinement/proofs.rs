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
/// current translations only: each CPU's clauses (`lemma_cpu_tlbs`), put together
/// (`lemma_inv_tlbs_cpus`).
pub proof fn lemma_inv_tlbs(s: ShootdownProtocol::State, h: History, st: State)
    requires
        protocol_ok(s),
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
    assert forall|c: CpuId| #[trigger] st.cpus.contains_key(c) implies cpu_tlbs_ok(st, c) by {
        lemma_cpu_tlbs(s, h, st, c);
    }
    lemma_inv_tlbs_cpus(st);
}

/// One CPU's part of `lemma_inv_tlbs`: with no unmap or retirement in progress, hv-spec's CPU `c`
/// meets hv-spec's invariant for its cache if it's the protocol's and inside the partition that it
/// runs, whatever the other CPUs are doing.
pub proof fn lemma_cpu_tlbs(s: ShootdownProtocol::State, h: History, st: State, c: CpuId)
    requires
        protocol_ok(s),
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
        st.cpus.contains_key(c),
        s.local.contains_key(c),
        st.cpus[c] == abs_cpu(s, h, c, st.cpus[c].mode),
        s.local[c].phase == (Phase::Inside { p: st.running(c).partition }),
    ensures
        cpu_tlbs_ok(st, c),
{
    assert forall|p: PartitionId| #[trigger] st.cpus[c].flushed_gen(p) <= st.last_gen by {
        assert(s.local[c].ok(s.gens, s.last));
    }
    assert forall|e: TlbEntry| #[trigger] st.cpus[c].tlb.contains(e) implies {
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

/// hv-spec's invariant for the CPUs' caches is each CPU's clauses (`cpu_tlbs_ok`), with the
/// partitions' generations and the IOTLBs' clause.
pub proof fn lemma_inv_tlbs_cpus(st: State)
    ensures
        inv_tlbs(st) <==> {
            &&& forall|p: PartitionId| #[trigger]
                st.partitions.contains_key(p) ==> st.partitions[p].ept_gen <= st.last_gen
            &&& forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> cpu_tlbs_ok(st, c)
            &&& forall|e: IotlbEntry| #[trigger] st.iotlb.contains(e) ==> st.iotlb_current(e)
        },
{
    if inv_tlbs(st) {
        assert forall|c: CpuId| #[trigger] st.cpus.contains_key(c) implies cpu_tlbs_ok(st, c) by {
            assert forall|p: PartitionId| #[trigger] st.cpus[c].flushed_gen(p) <= st.last_gen by {}
        }
    }
    if forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> cpu_tlbs_ok(st, c) {
        assert forall|c: CpuId, p: PartitionId|
            st.cpus.contains_key(c) implies #[trigger] st.cpus[c].flushed_gen(p) <= st.last_gen by {
            assert(cpu_tlbs_ok(st, c));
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
            assert(cpu_tlbs_ok(st, c));
        }
    }
}

/// A generation's coverage starts with the memory that is current when it comes, which a CPU that
/// flushes at once still reads: if that memory translates as the address space that `h` holds at
/// the generation, every memory from it on is covered, as long as no other is written.
pub proof fn lemma_covered_start(mems: Memories, h: History, p: PartitionId, t: nat, g: nat)
    requires
        0 < mems.len(),
        mems.last() == h[(p, t)],
        t <= g,
    ensures
        covered(mems, mems.len() - 1, h, p, t, g),
{
    reveal(covered);
    assert forall|k: int, gfn: Gfn|
        mems.len() - 1 <= k < mems.len() && #[trigger] mems[k].contains_key(gfn) implies exists|
        u: nat,
    |
        t <= u <= g && #[trigger] holds(h[(p, u)], gfn, mems[k][gfn]) by {
        assert(holds(h[(p, t)], gfn, mems[k][gfn]));
    }
}

/// A translation that covered memories hold, from their first covered one on, is one that the
/// pair `(p, t)` stands for.
pub proof fn lemma_covered_since(
    mems: Memories,
    from: int,
    h: History,
    p: PartitionId,
    t: nat,
    g: nat,
    k: int,
    gfn: Gfn,
)
    requires
        covered(mems, from, h, p, t, g),
        from <= k < mems.len(),
        mems[k].contains_key(gfn),
    ensures
        since(h, p, t, g).contains(TlbEntry { partition: p, gfn, mapping: mems[k][gfn] }),
{
    reveal(covered);
    let u = choose|u: nat| t <= u <= g && #[trigger] holds(h[(p, u)], gfn, mems[k][gfn]);
    assert(held(h, p, u).contains(TlbEntry { partition: p, gfn, mapping: mems[k][gfn] }));
    assert(Set::<nat>::range(t, g + 1).contains(u));
    assert(Set::<nat>::range(t, g + 1).map(|u: nat| held(h, p, u)).contains(held(h, p, u)));
}

/// A map within generation `g` keeps the memories covered: `h` then holds the address space that
/// the map grew at `g`.
pub proof fn lemma_covered_grow(
    mems: Memories,
    next: Memories,
    from: int,
    h: History,
    p: PartitionId,
    t: nat,
    g: nat,
    after: Map<Gfn, Mapping>,
)
    requires
        covered(mems, from, h, p, t, g),
        0 <= from,
        t <= g,
        old_or_new(mems, next, h[(p, g)], after),
        h[(p, g)].submap_of(after),
    ensures
        covered(next, from, h.insert((p, g), after), p, t, g),
{
    reveal(covered);
    reveal(old_or_new);
    let grown = h.insert((p, g), after);
    assert forall|k: int, gfn: Gfn|
        from <= k < next.len() && #[trigger] next[k].contains_key(gfn) implies exists|u: nat|
        t <= u <= g && #[trigger] holds(grown[(p, u)], gfn, next[k][gfn]) by {
        let mapping = next[k][gfn];
        let u = if k < mems.len() {
            assert(next[k] == mems[k]);
            choose|u: nat| t <= u <= g && #[trigger] holds(h[(p, u)], gfn, mems[k][gfn])
        } else {
            g
        };
        if u == g && holds(h[(p, g)], gfn, mapping) {
            assert(after.contains_key(gfn));
        }
        assert(holds(grown[(p, u)], gfn, mapping));
    }
}

/// An unmap or a change of rights keeps the memories covered, when the partition's next
/// generation, `next_g`, comes once its writes are done: `h` then holds the address space that it
/// left at `next_g`, and the one before it still at `g`. Generations are global, so `next_g` is
/// the protocol's next one, which may lie more than one past `g`.
pub proof fn lemma_covered_shrink(
    mems: Memories,
    next: Memories,
    from: int,
    h: History,
    p: PartitionId,
    t: nat,
    g: nat,
    next_g: nat,
    after: Map<Gfn, Mapping>,
)
    requires
        covered(mems, from, h, p, t, g),
        0 <= from,
        t <= g < next_g,
        old_or_new(mems, next, h[(p, g)], after),
    ensures
        covered(next, from, h.insert((p, next_g), after), p, t, next_g),
{
    reveal(covered);
    reveal(old_or_new);
    let shrunk = h.insert((p, next_g), after);
    assert forall|k: int, gfn: Gfn|
        from <= k < next.len() && #[trigger] next[k].contains_key(gfn) implies exists|u: nat|
        t <= u <= next_g && #[trigger] holds(shrunk[(p, u)], gfn, next[k][gfn]) by {
        let mapping = next[k][gfn];
        let u = if k < mems.len() {
            assert(next[k] == mems[k]);
            choose|u: nat| t <= u <= g && #[trigger] holds(h[(p, u)], gfn, mems[k][gfn])
        } else if holds(h[(p, g)], gfn, mapping) {
            g
        } else {
            next_g
        };
        assert(holds(shrunk[(p, u)], gfn, mapping));
    }
}

/// Two calls in a row, from address space `a` through `b` to `c`, go from old to new as one when
/// every translation of `b` is one of `a` or every one is one of `c`: as when a run of unmaps
/// only shrinks the address space, or a run of maps only grows it.
pub proof fn lemma_old_or_new_chain(
    m0: Memories,
    m1: Memories,
    m2: Memories,
    a: Map<Gfn, Mapping>,
    b: Map<Gfn, Mapping>,
    c: Map<Gfn, Mapping>,
)
    requires
        old_or_new(m0, m1, a, b),
        old_or_new(m1, m2, b, c),
        b.submap_of(a) || b.submap_of(c),
    ensures
        old_or_new(m0, m2, a, c),
{
    reveal(old_or_new);
    assert forall|k: int, g: Gfn|
        m0.len() <= k < m2.len() && #[trigger] m2[k].contains_key(g) implies holds(a, g, m2[k][g])
        || holds(c, g, m2[k][g]) by {
        if k < m1.len() {
            assert(m2[k] == m1[k]);
        }
        if holds(b, g, m2[k][g]) {
            if b.submap_of(a) {
                assert(a.contains_key(g));
            } else {
                assert(c.contains_key(g));
            }
        }
    }
}

/// Memories covered for the pair `(p, t0)` are covered for any older pair `(p, t)` too: a CPU that
/// flushed earlier may cache all that a later flush allows.
pub proof fn lemma_covered_earlier(
    mems: Memories,
    from: int,
    h: History,
    p: PartitionId,
    t: nat,
    t0: nat,
    g: nat,
)
    requires
        covered(mems, from, h, p, t0, g),
        t <= t0,
    ensures
        covered(mems, from, h, p, t, g),
{
    reveal(covered);
    assert forall|k: int, gfn: Gfn|
        from <= k < mems.len() && #[trigger] mems[k].contains_key(gfn) implies exists|u: nat|
        t <= u <= g && #[trigger] holds(h[(p, u)], gfn, mems[k][gfn]) by {
        let u = choose|u: nat| t0 <= u <= g && #[trigger] holds(h[(p, u)], gfn, mems[k][gfn]);
        assert(holds(h[(p, u)], gfn, mems[k][gfn]));
    }
}

/// Changing another partition's history keeps the memories of `q` covered.
pub proof fn lemma_covered_other(
    mems: Memories,
    from: int,
    h: History,
    q: PartitionId,
    t: nat,
    g: nat,
    p: PartitionId,
    u: nat,
    a: Map<Gfn, Mapping>,
)
    requires
        covered(mems, from, h, q, t, g),
        p != q,
    ensures
        covered(mems, from, h.insert((p, u), a), q, t, g),
{
    reveal(covered);
    let other = h.insert((p, u), a);
    assert forall|k: int, gfn: Gfn|
        from <= k < mems.len() && #[trigger] mems[k].contains_key(gfn) implies exists|v: nat|
        t <= v <= g && #[trigger] holds(other[(q, v)], gfn, mems[k][gfn]) by {
        let v = choose|v: nat| t <= v <= g && #[trigger] holds(h[(q, v)], gfn, mems[k][gfn]);
        assert(other[(q, v)] == h[(q, v)]);
    }
}

/// What CPU `c` reads from the partitions' EPTs is among the translations that its pairs stand for,
/// if, for each pair `(p, t)`, it reads `p`'s memories only from `from(p, t)` on, the memory that
/// was current when generation `t` came, and those memories are covered.
pub proof fn lemma_reads_within(
    s: ShootdownProtocol::State,
    h: History,
    c: CpuId,
    mems: spec_fn(PartitionId) -> Memories,
    from: spec_fn(PartitionId, nat) -> int,
    reads: Set<TlbEntry>,
)
    requires
        forall|p: PartitionId, t: nat| #[trigger]
            s.local[c].tlb.contains((p, t)) ==> covered(mems(p), from(p, t), h, p, t, s.gens[p]),
        forall|e: TlbEntry| #[trigger]
            reads.contains(e) ==> exists|t: nat, k: int|
                #![trigger s.local[c].tlb.contains((e.partition, t)), mems(e.partition)[k]]
                {
                    &&& s.local[c].tlb.contains((e.partition, t))
                    &&& from(e.partition, t) <= k < mems(e.partition).len()
                    &&& holds(mems(e.partition)[k], e.gfn, e.mapping)
                },
    ensures
        reads <= abs_tlb(s, h, c),
{
    assert forall|e: TlbEntry| #[trigger] reads.contains(e) implies abs_tlb(s, h, c).contains(
        e,
    ) by {
        let (t, k) = choose|t: nat, k: int|
            #![trigger s.local[c].tlb.contains((e.partition, t)), mems(e.partition)[k]]
            {
                &&& s.local[c].tlb.contains((e.partition, t))
                &&& from(e.partition, t) <= k < mems(e.partition).len()
                &&& holds(mems(e.partition)[k], e.gfn, e.mapping)
            };
        let p = e.partition;
        lemma_covered_since(mems(p), from(p, t), h, p, t, s.gens[p], k, e.gfn);
        assert(e == TlbEntry { partition: p, gfn: e.gfn, mapping: mems(p)[k][e.gfn] });
        assert(s.local[c].tlb.map(|e: (nat, nat)| since(h, e.0, e.1, s.gens[e.0])).contains(
            since(h, p, t, s.gens[p]),
        ));
    }
}

/// T4 for the caches that CPUs really hold. With no unmap or retirement in progress, suppose:
/// - every CPU reads each partition's EPT only from memories that are covered for one of its
///   pairs, from the memory that was current when that pair's generation came;
/// - hv-spec's CPUs are the protocol's.
/// Then hv-spec's invariant for the CPUs' caches holds, and what each CPU really caches, `reads`,
/// is within what its pairs stand for: every stale translation that it holds is of a partition
/// that it doesn't run, and it flushes it before it runs that partition again.
pub proof fn lemma_caches(
    s: ShootdownProtocol::State,
    h: History,
    st: State,
    mems: spec_fn(PartitionId) -> Memories,
    from: spec_fn(PartitionId, nat) -> int,
    reads: spec_fn(CpuId) -> Set<TlbEntry>,
)
    requires
        protocol_ok(s),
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
        forall|c: CpuId, p: PartitionId, t: nat|
            st.cpus.contains_key(c) && #[trigger] s.local[c].tlb.contains((p, t)) ==> covered(
                mems(p),
                from(p, t),
                h,
                p,
                t,
                s.gens[p],
            ),
        forall|c: CpuId, e: TlbEntry|
            st.cpus.contains_key(c) && #[trigger] reads(c).contains(e) ==> exists|t: nat, k: int|
                #![trigger s.local[c].tlb.contains((e.partition, t)), mems(e.partition)[k]]
                {
                    &&& s.local[c].tlb.contains((e.partition, t))
                    &&& from(e.partition, t) <= k < mems(e.partition).len()
                    &&& holds(mems(e.partition)[k], e.gfn, e.mapping)
                },
    ensures
        inv_tlbs(st),
        forall|c: CpuId| #[trigger] st.cpus.contains_key(c) ==> reads(c) <= st.cpus[c].tlb,
{
    lemma_inv_tlbs(s, h, st);
    assert forall|c: CpuId| #[trigger] st.cpus.contains_key(c) implies reads(c)
        <= st.cpus[c].tlb by {
        lemma_reads_within(s, h, c, mems, from, reads(c));
    }
}

/// The protocol's state when hv starts meets the protocol's invariant: every CPU is idle, so it
/// runs and caches nothing, and the root's generation, the only one issued, is the last.
pub proof fn lemma_start_state(cpus: nat, ids: nat)
    requires
        1 <= ids,
    ensures
        protocol_ok(start_state(cpus, ids)),
{
    let s = start_state(cpus, ids);
    assert(s.gens.dom() =~= s.ops.dom());
    assert(s.closed.dom() =~= s.ops.dom());
    assert(s.shapes());
    assert(s.generations());
    assert(s.closing());
    assert forall|c: nat| #[trigger] s.local.contains_key(c) implies s.local[c].ok(s.gens, s.last)
        && s.word[c] == s.local[c].word() by {}
    assert(s.locals());
    assert(s.freshness());
    assert(s.retirement());
}

} // verus!
