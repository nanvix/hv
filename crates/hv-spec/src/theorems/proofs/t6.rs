// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 over the model. What child `p` observes is its view (`observe`): every step keeps two
//! states that `p` can't tell apart so (`view::observed::lemma_t6_view`), every step that `p`
//! doesn't take part in keeps its view (`view::unobserved::lemma_unobserved`), and what hv returns
//! for a call on `p`'s behalf reads no other partition's registers (`returned`), nor does what a
//! finalized AssertVirtualInterrupt's scan of `p`'s VPs returns (`scan`). Beneath them, the
//! model's transitions keep other partitions' registers where they are (`lemma_regs_kept`): two
//! states that differ only in the registers of VPs outside `p`, which is what
//! `erase_foreign_regs` forgets, still do after the same step, for the steps outside hv's
//! handlers, exits and injection (`exits`), simple calls (`calls`), and rep calls (`reps`).
use vstd::prelude::*;

use super::super::*;
use crate::env::{ipi_event, pend, received};
use crate::exit::proofs::flush_shaped;
use crate::invariant::*;
use crate::state::proofs::lemma_running;

pub mod calls;
pub mod exits;
pub mod reps;
pub mod returned;
pub mod scan;
pub mod view;

verus! {

/// VPs `a` and `b` agree: they're equal, or, for VPs outside the observer (`foreign`), equal but
/// for their registers.
pub open spec fn vp_agree(a: Vp, b: Vp, foreign: bool) -> bool {
    if foreign {
        Vp { regs: b.regs, ..a } == b
    } else {
        a == b
    }
}

/// Partitions `a` and `b` agree: equal but for their VPs, which agree one by one, and, outside the
/// observer, their hypercall pages and remote flushes, which are registers too or set from them.
pub open spec fn part_agree(a: Partition, b: Partition, foreign: bool) -> bool {
    &&& if foreign {
        Partition {
            vps: b.vps,
            hypercall_page: b.hypercall_page,
            stale: b.stale,
            flushes: b.flushes,
            ..a
        } == b
    } else {
        Partition { vps: b.vps, ..a } == b
    }
    &&& a.vps.dom() == b.vps.dom()
    &&& forall|i: VpIndex| #[trigger]
        a.vps.contains_key(i) ==> vp_agree(a.vps[i], b.vps[i], foreign)
}

/// States `s1` and `s2` agree for child `p`: equal but for the registers of the partitions other
/// than `p`.
pub open spec fn agree(s1: State, s2: State, p: PartitionId) -> bool {
    &&& State { partitions: s2.partitions, ..s1 } == s2
    &&& s1.partitions.dom() == s2.partitions.dom()
    &&& forall|q: PartitionId| #[trigger]
        s1.partitions.contains_key(q) ==> part_agree(s1.partitions[q], s2.partitions[q], q != p)
}

/// States agree exactly when erasing the registers of the VPs outside `p` makes them equal.
pub proof fn lemma_erase_agree(s1: State, s2: State, p: PartitionId)
    ensures
        erase_foreign_regs(s1, p) == erase_foreign_regs(s2, p) <==> agree(s1, s2, p),
{
    let (e1, e2) = (erase_foreign_regs(s1, p), erase_foreign_regs(s2, p));
    if e1 == e2 {
        assert(s1.partitions.dom() == e1.partitions.dom());
        assert forall|q: PartitionId| #[trigger] s1.partitions.contains_key(q) implies part_agree(
            s1.partitions[q],
            s2.partitions[q],
            q != p,
        ) by {
            let (a, b) = (s1.partitions[q], s2.partitions[q]);
            assert(e1.partitions[q] == e2.partitions[q]);
            if q != p {
                assert(erase_regs(a) == erase_regs(b));
                assert(erase_regs(a).vps.dom() == a.vps.dom());
                assert forall|i: VpIndex| #[trigger] a.vps.contains_key(i) implies vp_agree(
                    a.vps[i],
                    b.vps[i],
                    true,
                ) by {
                    assert(erase_regs(a).vps[i] == erase_regs(b).vps[i]);
                }
            }
        }
    }
    if agree(s1, s2, p) {
        assert forall|q: PartitionId| #[trigger]
            s1.partitions.contains_key(q) implies e1.partitions[q] == e2.partitions[q] by {
            let (a, b) = (s1.partitions[q], s2.partitions[q]);
            if q == p {
                assert(a.vps =~= b.vps);
            } else {
                assert(erase_regs(a).vps =~= erase_regs(b).vps);
            }
        }
        assert(e1.partitions =~= e2.partitions);
    }
}

/// Agreeing states hold the same VPs, and VPs that agree.
pub proof fn lemma_agree_vp(s1: State, s2: State, p: PartitionId, v: VpRef)
    requires
        agree(s1, s2, p),
        s1.has_vp(v),
    ensures
        s2.has_vp(v),
        vp_agree(s1.vp(v), s2.vp(v), v.partition != p),
{
    assert(part_agree(s1.partitions[v.partition], s2.partitions[v.partition], v.partition != p));
}

/// Agreeing states hold the same partitions, which agree.
pub proof fn lemma_agree_part(s1: State, s2: State, p: PartitionId, q: PartitionId)
    requires
        agree(s1, s2, p),
        s1.partitions.contains_key(q),
    ensures
        s2.partitions.contains_key(q),
        part_agree(s1.partitions[q], s2.partitions[q], q != p),
        s1.aspace(q) == s2.aspace(q),
{
}

/// Replacing a VP with VPs that agree keeps states agreeing.
pub proof fn lemma_agree_with_vp(s1: State, s2: State, p: PartitionId, v: VpRef, a: Vp, b: Vp)
    requires
        agree(s1, s2, p),
        s1.partitions.contains_key(v.partition),
        vp_agree(a, b, v.partition != p),
    ensures
        agree(s1.with_vp(v, a), s2.with_vp(v, b), p),
{
    let (t1, t2) = (s1.with_vp(v, a), s2.with_vp(v, b));
    assert(t1.partitions.dom() =~= t2.partitions.dom());
    assert forall|q: PartitionId| #[trigger] t1.partitions.contains_key(q) implies part_agree(
        t1.partitions[q],
        t2.partitions[q],
        q != p,
    ) by {
        if q == v.partition {
            let (x, y) = (s1.partitions[q], s2.partitions[q]);
            assert(part_agree(x, y, q != p));
            assert(t1.partitions[q].vps.dom() =~= t2.partitions[q].vps.dom());
            assert forall|i: VpIndex| #[trigger]
                t1.partitions[q].vps.contains_key(i) implies vp_agree(
                t1.partitions[q].vps[i],
                t2.partitions[q].vps[i],
                q != p,
            ) by {
                if i != v.index {
                    assert(x.vps.contains_key(i));
                }
            }
        }
    }
}

/// Replacing a VP's registers keeps states agreeing, if the VP is outside `p` or both states get
/// the same registers.
pub proof fn lemma_agree_regs(s1: State, s2: State, p: PartitionId, v: VpRef, r1: Regs, r2: Regs)
    requires
        agree(s1, s2, p),
        s1.has_vp(v),
        v.partition == p ==> r1 == r2,
    ensures
        agree(
            s1.with_vp(v, Vp { regs: r1, ..s1.vp(v) }),
            s2.with_vp(v, Vp { regs: r2, ..s2.vp(v) }),
            p,
        ),
{
    lemma_agree_vp(s1, s2, p, v);
    lemma_agree_with_vp(s1, s2, p, v, Vp { regs: r1, ..s1.vp(v) }, Vp { regs: r2, ..s2.vp(v) });
}

/// Replacing a partition with partitions that agree keeps states agreeing.
pub proof fn lemma_agree_with_partition(
    s1: State,
    s2: State,
    p: PartitionId,
    q: PartitionId,
    a: Partition,
    b: Partition,
)
    requires
        agree(s1, s2, p),
        part_agree(a, b, q != p),
    ensures
        agree(s1.with_partition(q, a), s2.with_partition(q, b), p),
{
    assert(s1.with_partition(q, a).partitions.dom() =~= s2.with_partition(q, b).partitions.dom());
}

/// Changing the fields other than the partitions alike keeps states agreeing.
pub proof fn lemma_agree_fields(s1: State, s2: State, p: PartitionId, t1: State, t2: State)
    requires
        agree(s1, s2, p),
        t1.partitions == s1.partitions,
        t2.partitions == s2.partitions,
        (State { partitions: t2.partitions, ..t1 }) == t2,
    ensures
        agree(t1, t2, p),
{
}

/// Steps that change only a partition's remote flush marks, its waits, and its VPs' registers
/// keep states agreeing, if they leave `p`'s partition alike.
pub proof fn lemma_agree_flush_shaped(
    s1: State,
    s2: State,
    p: PartitionId,
    q: PartitionId,
    t1: State,
    t2: State,
)
    requires
        agree(s1, s2, p),
        s1.partitions.contains_key(q),
        flush_shaped(s1, t1, q),
        flush_shaped(s2, t2, q),
        q == p ==> t1.partitions[q] == t2.partitions[q],
    ensures
        agree(t1, t2, p),
{
    lemma_agree_part(s1, s2, p, q);
    let (a, b) = (t1.partitions[q], t2.partitions[q]);
    if q != p {
        let (x, y) = (s1.partitions[q], s2.partitions[q]);
        assert forall|i: VpIndex| #[trigger] a.vps.contains_key(i) implies vp_agree(
            a.vps[i],
            b.vps[i],
            true,
        ) by {
            assert(x.vps.contains_key(i));
            assert(vp_agree(x.vps[i], y.vps[i], true));
        }
    }
    lemma_agree_with_partition(s1, s2, p, q, a, b);
}

/// Invalidating a partition keeps states agreeing.
pub proof fn lemma_agree_shrunk(
    s1: State,
    s2: State,
    p: PartitionId,
    q: PartitionId,
    aspace: Map<Gfn, Mapping>,
)
    requires
        agree(s1, s2, p),
        s1.partitions.contains_key(q),
    ensures
        agree(s1.shrunk(q, aspace), s2.shrunk(q, aspace), p),
{
    let (t1, t2) = (s1.shrunk(q, aspace), s2.shrunk(q, aspace));
    lemma_agree_part(s1, s2, p, q);
    assert(t1.cpus =~= t2.cpus);
    lemma_agree_with_partition(s1, s2, p, q, t1.partitions[q], t2.partitions[q]);
    assert(t1.partitions == s1.with_partition(q, t1.partitions[q]).partitions);
    assert(t2.partitions == s2.with_partition(q, t2.partitions[q]).partitions);
}

/// A pending event at a VP keeps states agreeing.
pub proof fn lemma_agree_pend(s1: State, s2: State, p: PartitionId, v: VpRef, e: Event)
    requires
        agree(s1, s2, p),
        s1.has_vp(v),
    ensures
        agree(pend(s1, v, e), pend(s2, v, e), p),
{
    let (u1, u2) = (s1.vp(v), s2.vp(v));
    lemma_agree_vp(s1, s2, p, v);
    lemma_agree_with_vp(
        s1,
        s2,
        p,
        v,
        Vp { events: u1.events.insert(e), ..u1 },
        Vp { events: u2.events.insert(e), ..u2 },
    );
}

/// The same receipt in agreeing states updates pending sources alike. Only the receiver's own
/// registers contribute to its register update.
pub proof fn lemma_agree_received(
    s1: State,
    s2: State,
    p: PartitionId,
    v: VpRef,
    e: Event,
    receipt: Receipt,
)
    requires
        agree(s1, s2, p),
        s1.has_vp(v),
    ensures
        agree(
            s1.with_vp(v, received(s1.vp(v), v, e, receipt)),
            s2.with_vp(v, received(s2.vp(v), v, e, receipt)),
            p,
        ),
{
    lemma_agree_vp(s1, s2, p, v);
    lemma_agree_with_vp(
        s1,
        s2,
        p,
        v,
        received(s1.vp(v), v, e, receipt),
        received(s2.vp(v), v, e, receipt),
    );
}

/// T6 for the steps outside hv's handlers: the VP that runs sets only its own registers, to the
/// step's, and the other steps change caches, frames, or pending events.
pub proof fn lemma_t6_env(s1: State, s2: State, p: PartitionId, step: Step, t1: State, t2: State)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        !(step is Hypercall),
        !(step is Exit),
        !(step is Inject),
        !(step is Untake),
    ensures
        agree(t1, t2, p),
{
    match step {
        Step::Run { cpu, regs } => {
            lemma_running(s1, cpu);
            lemma_agree_regs(s1, s2, p, s1.running(cpu), regs, regs);
        },
        Step::TlbFill { cpu, gfn } => {
            lemma_running(s1, cpu);
            lemma_agree_part(s1, s2, p, s1.running(cpu).partition);
            lemma_agree_fields(s1, s2, p, t1, t2);
        },
        Step::DeviceInterrupt { route } => {
            let source = IrqSource::Device { device: route.device };
            lemma_agree_pend(s1, s2, p, route.target, Event { source, vector: route.vector });
        },
        Step::PlatformNmi { cpu } => {
            let r = VpRef { partition: ROOT, index: cpu };
            assert(s1.partitions[ROOT].vps.contains_key(cpu));
            lemma_agree_pend(s1, s2, p, r, Event { source: IrqSource::Platform, vector: 2 });
        },
        Step::Ipi { cpu, target, kind, receipt } => {
            lemma_agree_received(s1, s2, p, target, ipi_event(s1.running(cpu), kind), receipt);
        },
        Step::InterruptVisit { vp, take, .. } => {
            if let Some((vector, receipt)) = take {
                lemma_agree_received(
                    s1,
                    s2,
                    p,
                    vp,
                    Event { source: IrqSource::Vmm, vector },
                    receipt,
                );
            }
        },
        Step::InterruptReturn { cpu, .. } => {
            let r = VpRef { partition: ROOT, index: cpu };
            lemma_agree_regs(s1, s2, p, r, t1.vp(r).regs, t2.vp(r).regs);
        },
        Step::Expire { vp, apic, deadline, count } => {
            lemma_agree_vp(s1, s2, p, vp);
            lemma_agree_with_vp(
                s1,
                s2,
                p,
                vp,
                crate::exit::expired(s1.vp(vp), vp, apic, deadline, count),
                crate::exit::expired(s2.vp(vp), vp, apic, deadline, count),
            );
        },
        Step::Invalidate { partition } => {
            lemma_agree_shrunk(s1, s2, p, partition, s1.aspace(partition));
            lemma_agree_part(s1, s2, p, partition);
        },
        _ => lemma_agree_fields(s1, s2, p, t1, t2),
    }
}

/// Every step keeps states agreeing for a child.
pub proof fn lemma_t6_step(s1: State, s2: State, p: PartitionId, step: Step, t1: State, t2: State)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
    ensures
        agree(t1, t2, p),
{
    match step {
        Step::Hypercall { cpu, call, outcome, len } => {
            reps::lemma_t6_hypercall(s1, s2, p, cpu, call, outcome, len, t1, t2);
        },
        Step::Exit { .. } | Step::Inject { .. } | Step::Untake { .. } => exits::lemma_t6_exit(
            s1,
            s2,
            p,
            step,
            t1,
            t2,
        ),
        _ => lemma_t6_env(s1, s2, p, step, t1, t2),
    }
}

/// The model's transitions keep other partitions' registers where they are: two states that differ
/// only in the registers of VPs outside child `p` still do after the same step. This was T6's
/// first statement. hv can't meet its premise, since its choices for other partitions depend on
/// their registers: whether and what it injects into another partition's VP depends on that VP's
/// interruptibility, and the event then leaves that VP's pending events, so the two runs differ
/// beyond registers without `p` seeing any of it. T6 is stated over `p`'s view instead.
pub proof fn lemma_regs_kept(p: PartitionId, s1: State, s2: State, step: Step, t1: State, t2: State)
    requires
        p != ROOT,
        inv(s1),
        inv(s2),
        erase_foreign_regs(s1, p) == erase_foreign_regs(s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
    ensures
        erase_foreign_regs(t1, p) == erase_foreign_regs(t2, p),
{
    lemma_erase_agree(s1, s2, p);
    lemma_t6_step(s1, s2, p, step, t1, t2);
    lemma_erase_agree(t1, t2, p);
}

/// T6 holds for every step of the model: from states that a child can't tell apart, the same
/// step leads to states that it can't tell apart.
pub proof fn lemma_t6(p: PartitionId, s1: State, s2: State, step: Step, t1: State, t2: State)
    ensures
        t6_cpu_state_isolation(p, s1, s2, step, t1, t2),
{
    if p != ROOT && inv(s1) && inv(s2) && observe(s1, p) == observe(s2, p) && next(s1, t1, step)
        && next(s2, t2, step) {
        view::observed::lemma_t6_view(s1, s2, step, t1, t2, p);
    }
}

/// T6 holds for every step that a child doesn't take part in: it keeps the child's view.
pub proof fn lemma_t6_unobserved(p: PartitionId, s: State, step: Step, t: State)
    ensures
        t6_unobserved(p, s, step, t),
{
    if p != ROOT && inv(s) && next(s, t, step) && !observed(s, step, p) {
        view::unobserved::lemma_unobserved(s, step, t, p);
    }
}

} // verus!
