// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How the protocol stands for hv-spec's CPUs (T4). A pair of partition `p` and generation `t` in
//! a CPU's TLB stands for every translation that the CPU may have read from p's EPT since it
//! flushed `p` at `t`: those that p's address space held in generation `t` or any later one, up
//! to p's current generation. An address space only grows within a generation, since unmapping
//! and narrowing rights take a new one, so the translations of p's current generation are
//! current. With no unmap or retirement in progress, the protocol's invariant then gives hv-spec's
//! invariant for the CPUs' caches (`inv_tlbs`), CPU by CPU (`cpu_tlbs_ok`): for each CPU that is
//! inside the partition that it runs, whatever the other CPUs are doing.
//!
//! The pairs stand for all that the CPU may really read once p's EPT memories are `covered`: the
//! memory that is current when generation `t` comes, and every one that hv writes after it, holds
//! only translations of generations `t` and later. That holds when the current memory translates
//! as the address space does (`proofs::lemma_covered_start`), each call goes through memories that
//! translate as before or after it (`old_or_new`), a map keeps its generation, and an unmap or a
//! change of rights takes a new generation only once its writes are done
//! (`proofs::lemma_covered_grow`, `proofs::lemma_covered_shrink`).

pub mod proofs;

use vstd::prelude::*;

use hv_spec::prim::{CpuId, Gfn, Mapping, PartitionId};
use hv_spec::state::{Cpu, CpuMode, State, TlbEntry};

use crate::protocol::{Local, Op, ShootdownProtocol, Word};

verus! {

/// The protocol's invariant, for other crates: the state machine's own `invariant` exists only
/// where hv-shootdown itself is verified, so callers outside it state this one, which is the same.
pub open spec fn protocol_ok(s: ShootdownProtocol::State) -> bool {
    s.invariant()
}

/// The protocol's state when hv starts, on CPUs 0 to `cpus - 1` with the partition identifiers 0
/// to `ids - 1`: the root's identifier, 0, is live with the first generation, which is the last
/// one issued, and the others are free; no CPU dispatches a partition, has flushed one, or caches
/// a translation (`Local::idle`), and no purge round has been issued. `lemma_start_state` gives it
/// the invariant.
pub open spec fn start_state(cpus: nat, ids: nat) -> ShootdownProtocol::State {
    let cs = Set::<nat>::range(0, cpus);
    let ps = Set::<nat>::range(0, ids);
    ShootdownProtocol::State {
        cpus: cs,
        last: 1,
        rounds: 0,
        gens: Map::new(
            ps,
            |p: nat|
                if p == 0 {
                    1nat
                } else {
                    0nat
                },
        ),
        closed: Map::new(ps, |p: nat| p != 0),
        word: Map::new(cs, |c: nat| Word { partition: None, flushed: 0 }),
        purged: Map::new(cs, |c: nat| 0nat),
        local: Map::new(cs, |c: nat| Local::idle()),
        ops: Map::new(
            ps,
            |p: nat|
                if p == 0 {
                    Op::Live { generation: 1 }
                } else {
                    Op::Free
                },
        ),
    }
}

/// The address spaces' history: at `(p, t)`, the translations that partition `p`'s EPT held
/// during generation `t`.
pub type History = Map<(PartitionId, nat), Map<Gfn, Mapping>>;

/// The translations of partition `p` that its EPT held in generation `t`.
pub open spec fn held(h: History, p: PartitionId, t: nat) -> Set<TlbEntry> {
    h[(p, t)].dom().map(|g: Gfn| TlbEntry { partition: p, gfn: g, mapping: h[(p, t)][g] })
}

/// The translations that a CPU may cache under the pair `(p, t)`: those that p's EPT held from
/// generation `t` to `g`, p's current one.
pub open spec fn since(h: History, p: PartitionId, t: nat, g: nat) -> Set<TlbEntry> {
    Set::<nat>::range(t, g + 1).map(|u: nat| held(h, p, u)).flatten()
}

/// The translations that CPU `c` may cache, by the pairs in its TLB.
pub open spec fn abs_tlb(s: ShootdownProtocol::State, h: History, c: CpuId) -> Set<TlbEntry> {
    s.local[c].tlb.map(|e: (nat, nat)| since(h, e.0, e.1, s.gens[e.0])).flatten()
}

/// What each memory of a partition's EPT translates each guest frame to: one map for each memory
/// that hv's writes to the EPT leave, in order. A CPU that walks the EPT reads one of them.
pub type Memories = Seq<Map<Gfn, Mapping>>;

/// Whether address space `a` translates guest frame `g` with `mapping`.
pub open spec fn holds(a: Map<Gfn, Mapping>, g: Gfn, mapping: Mapping) -> bool {
    a.contains_key(g) && a[g] == mapping
}

/// Whether memories `new` extend `old` with memories whose every translation is one that address
/// space `before` or `after` holds: what a CPU may read from the EPT while a call changes the
/// address space from `before` to `after`. It's opaque, so that the contracts that state it don't
/// burden their callers' proofs; the lemmas below reveal it.
#[verifier::opaque]
pub open spec fn old_or_new(
    old: Memories,
    new: Memories,
    before: Map<Gfn, Mapping>,
    after: Map<Gfn, Mapping>,
) -> bool {
    &&& old.len() <= new.len()
    &&& forall|k: int| 0 <= k < old.len() ==> #[trigger] new[k] == old[k]
    &&& forall|k: int, g: Gfn|
        old.len() <= k < new.len() && #[trigger] new[k].contains_key(g) ==> holds(
            before,
            g,
            new[k][g],
        ) || holds(after, g, new[k][g])
}

/// Whether every translation that memories `mems` hold from index `from` on is one that partition
/// `p`'s address space held in a generation from `t` to `g`: they're in `since(h, p, t, g)`. That's
/// what a CPU that flushed `p` at `t` may cache of `p`, if memory `from` was current when
/// generation `t` came. It's opaque, as `old_or_new` is.
#[verifier::opaque]
pub open spec fn covered(
    mems: Memories,
    from: int,
    h: History,
    p: PartitionId,
    t: nat,
    g: nat,
) -> bool {
    forall|k: int, gfn: Gfn|
        from <= k < mems.len() && #[trigger] mems[k].contains_key(gfn) ==> exists|u: nat|
            t <= u <= g && #[trigger] holds(h[(p, u)], gfn, mems[k][gfn])
}

/// CPU `c`, in `mode`, as hv-spec sees it.
pub open spec fn abs_cpu(s: ShootdownProtocol::State, h: History, c: CpuId, mode: CpuMode) -> Cpu {
    Cpu { mode, flushed: s.local[c].flushed, tlb: abs_tlb(s, h, c) }
}

/// hv-spec's invariant for CPU `c`'s cache, `inv_tlbs`'s clauses for one CPU: it has flushed no
/// generation past the last one issued, it caches translations only of live partitions, and it
/// holds a stale one only of a partition that it doesn't run and whose generation it's behind on.
/// No clause reads another CPU, so each CPU's can come from its own source
/// (`proofs::lemma_inv_tlbs_cpus`).
pub open spec fn cpu_tlbs_ok(st: State, c: CpuId) -> bool {
    &&& forall|p: PartitionId| #[trigger] st.cpus[c].flushed_gen(p) <= st.last_gen
    &&& forall|e: TlbEntry| #[trigger]
        st.cpus[c].tlb.contains(e) ==> st.partitions.contains_key(e.partition)
    &&& forall|e: TlbEntry| #[trigger]
        st.cpus[c].tlb.contains(e) && !st.tlb_current(e) ==> {
            &&& st.running(c).partition != e.partition
            &&& st.partitions.contains_key(e.partition) ==> st.cpus[c].flushed_gen(e.partition)
                < st.partitions[e.partition].ept_gen
        }
}

} // verus!
