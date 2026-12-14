// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 over child `p`'s view: a hypercall acts alike on states that `p` can't tell apart
//! (`lemma_observed_call`). One on `p`'s behalf changes `p`'s partition, its domains, the routes
//! to its VPs, and the CPU that DispatchVp hands to one of its VPs, as the call and `p`'s view
//! say; every other one keeps `p`'s view (`unobserved`).
use vstd::prelude::*;

use super::alike::*;
use super::unobserved::*;
use super::*;
use crate::hypercall::memory;
use crate::hypercall::rep;

verus! {

/// A rep acts alike on states that `p` can't tell apart: one that names `p` changes its address
/// space, its large pages, and its domains as the rep and `p`'s view say, and one that doesn't keeps
/// `p`'s view.
pub proof fn lemma_observed_rep(s1: State, s2: State, r: Rep, out: Output, p: PartitionId)
    requires
        p != ROOT,
        inv(s1),
        inv(s2),
        keeps_view(s1, s2, p),
        rep::rep_ok(s1, r, out),
        rep::rep_ok(s2, r, out),
    ensures
        keeps_view(rep::rep_effect(s1, r, out), rep::rep_effect(s2, r, out), p),
{
    let (t1, t2) = (rep::rep_effect(s1, r, out), rep::rep_effect(s2, r, out));
    if !rep_names(r, p) {
        lemma_unobserved_rep(s1, r, out, p);
        lemma_unobserved_rep(s2, r, out, p);
        lemma_keeps_view_both(s1, s2, t1, t2, p);
    } else {
        assert(s1.partitions.contains_key(p));
        let (a1, a2) = (s1.partitions[p], s2.partitions[p]);
        assert(a2 == Partition { ept_gen: a2.ept_gen, ..a1 });
        match r {
            Rep::MapGpa { partition, gfn, frame, perms, large } => {
                let (u1, u2) = (
                    s1.with_partition(p, t1.partitions[p]),
                    s2.with_partition(p, t2.partitions[p]),
                );
                lemma_view_with_partition(s1, s2, p, t1.partitions[p], t2.partitions[p]);
                lemma_keeps_view_caches(u1, t1, p);
                lemma_keeps_view_caches(u2, t2, p);
                lemma_keeps_view_both(u1, u2, t1, t2, p);
            },
            Rep::UnmapGpa { partition, gfn, large } => {
                assert(s2.aspace(p) == s1.aspace(p));
                let unmaps = if large {
                    memory::maps_any(s1, p, gfn)
                } else {
                    memory::unmap_valid(s1, p, gfn)
                };
                assert(unmaps == if large {
                    memory::maps_any(s2, p, gfn)
                } else {
                    memory::unmap_valid(s2, p, gfn)
                });
                if unmaps {
                    let a = t1.aspace(p);
                    let (h1, h2) = (s1.shrunk(p, a), s2.shrunk(p, a));
                    lemma_view_shrunk(s1, s2, p, a);
                    assert(t1.domains.dom() =~= s1.domains.dom());
                    assert(t2.domains.dom() =~= s2.domains.dom());
                    if large {
                        let page = memory::large_page(gfn);
                        assert(t1 == memory::unmap_large(s1, p, gfn));
                        assert(t2 == memory::unmap_large(s2, p, gfn));
                        assert forall|d: DomainId| #[trigger]
                            domain_of(s1, d, p) implies t2.domains[d] == t1.domains[d] by {
                            assert(s2.domains[d] == s1.domains[d]);
                            assert(domain_of(s2, d, p));
                            assert(t1.domains[d] == Domain {
                                map: s1.domains[d].map.remove_keys(page),
                                ..s1.domains[d]
                            });
                            assert(t2.domains[d] == Domain {
                                map: s2.domains[d].map.remove_keys(page),
                                ..s2.domains[d]
                            });
                        }
                        let (k1, k2) = (
                            h1.with_partition(p, t1.partitions[p]),
                            h2.with_partition(p, t2.partitions[p]),
                        );
                        lemma_view_with_partition(h1, h2, p, t1.partitions[p], t2.partitions[p]);
                        lemma_view_domains(s1, s2, k1, k2, t1, t2, p);
                    } else {
                        assert(t1 == memory::unmap(s1, p, gfn));
                        assert(t2 == memory::unmap(s2, p, gfn));
                        assert forall|d: DomainId| #[trigger]
                            domain_of(s1, d, p) implies t2.domains[d] == t1.domains[d] by {
                            assert(s2.domains[d] == s1.domains[d]);
                            assert(domain_of(s2, d, p));
                            assert(t1.domains[d] == Domain {
                                map: s1.domains[d].map.remove(gfn),
                                ..s1.domains[d]
                            });
                            assert(t2.domains[d] == Domain {
                                map: s2.domains[d].map.remove(gfn),
                                ..s2.domains[d]
                            });
                        }
                        lemma_view_domains(s1, s2, h1, h2, t1, t2, p);
                    }
                }
            },
            Rep::ProtectGpa { partition, gfn, perms, large } => {
                assert(s2.aspace(p) == s1.aspace(p));
                let a = t1.aspace(p);
                let (h1, h2) = (s1.shrunk(p, a), s2.shrunk(p, a));
                lemma_view_shrunk(s1, s2, p, a);
                assert(t1.domains.dom() =~= s1.domains.dom());
                assert(t2.domains.dom() =~= s2.domains.dom());
                assert forall|d: DomainId| #[trigger] domain_of(s1, d, p) implies t2.domains[d]
                    == t1.domains[d] by {
                    assert(s2.domains[d] == s1.domains[d]);
                    assert(domain_of(s2, d, p));
                    if large {
                        assert(t1.domains[d] == Domain {
                            map: memory::restrict_page(s1.domains[d].map, gfn, perms),
                            ..s1.domains[d]
                        });
                        assert(t2.domains[d] == Domain {
                            map: memory::restrict_page(s2.domains[d].map, gfn, perms),
                            ..s2.domains[d]
                        });
                    } else {
                        assert(t1.domains[d] == Domain {
                            map: memory::restrict_rights(s1.domains[d].map, gfn, perms),
                            ..s1.domains[d]
                        });
                        assert(t2.domains[d] == Domain {
                            map: memory::restrict_rights(s2.domains[d].map, gfn, perms),
                            ..s2.domains[d]
                        });
                    }
                }
                lemma_view_domains(s1, s2, h1, h2, t1, t2, p);
            },
            _ => {},
        }
    }
}

/// Reps `from` to `to` (excluded) act alike on states that `p` can't tell apart.
pub proof fn lemma_observed_reps(
    s1: State,
    s2: State,
    reps: Seq<Rep>,
    outs: Seq<Output>,
    from: nat,
    to: nat,
    p: PartitionId,
)
    requires
        p != ROOT,
        inv(s1),
        inv(s2),
        keeps_view(s1, s2, p),
        rep::reps_succeed(s1, reps, outs, from, to),
        rep::reps_succeed(s2, reps, outs, from, to),
    ensures
        keeps_view(
            rep::after_reps(s1, reps, outs, from, to),
            rep::after_reps(s2, reps, outs, from, to),
            p,
        ),
    decreases to - from,
{
    if from < to {
        let (r, o) = (reps[from as int], outs[0]);
        lemma_observed_rep(s1, s2, r, o, p);
        rep::proofs::lemma_rep(s1, r, o);
        rep::proofs::lemma_rep(s2, r, o);
        lemma_observed_reps(
            rep::rep_effect(s1, r, o),
            rep::rep_effect(s2, r, o),
            reps,
            outs.drop_first(),
            from + 1,
            to,
            p,
        );
    }
}

/// Applying the latches of a VP of `p` acts alike on states that `p` can't tell apart: the VP,
/// which decides what they do, is part of `p`'s view.
proof fn lemma_view_latches(s1: State, s2: State, p: PartitionId, v: VpRef)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        v.partition == p,
        s1.partitions.contains_key(p),
    ensures
        keeps_view(
            crate::hypercall::vp::apply_latches(s1, v),
            crate::hypercall::vp::apply_latches(s2, v),
            p,
        ),
{
    if s1.partitions[p].apic {
        reveal(crate::hypercall::vp::init_applied);
        let vp = crate::hypercall::vp::sipi_applied(crate::hypercall::vp::init_applied(s1, v));
        assert(s2.vp(v) == s1.vp(v));
        assert(crate::hypercall::vp::init_applied(s2, v) == crate::hypercall::vp::init_applied(
            s1,
            v,
        ));
        lemma_view_with_vp(s1, s2, p, v, vp);
    }
}

/// DispatchVp of a VP of `p` acts alike on states that `p` can't tell apart: it takes the VMM's
/// inputs into the VP and applies its latches, and then hands `cpu` to the VP
/// (`lemma_observed_enter`), or returns at once (`lemma_observed_return`). It takes only the facts
/// that it uses of the call's validity, which it would otherwise unfold, and each end has a lemma of
/// its own, so that each proof stays small.
proof fn lemma_observed_dispatch(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        s1.partitions.contains_key(p),
        call is DispatchVp,
        call->DispatchVp_vp.partition == p,
    ensures
        keeps_view(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    match call {
        Call::DispatchVp { vp, dirty, event, window, .. } => {
            let (x1, x2) = (
                crate::hypercall::vp::take_inputs(s1, vp, dirty, event, window),
                crate::hypercall::vp::take_inputs(s2, vp, dirty, event, window),
            );
            assert(s2.vp(vp) == s1.vp(vp));
            lemma_view_with_vp(s1, s2, p, vp, x1.vp(vp));
            let (i1, i2) = (
                crate::hypercall::vp::apply_latches(x1, vp),
                crate::hypercall::vp::apply_latches(x2, vp),
            );
            lemma_view_latches(x1, x2, p, vp);
            if out is Halt && !(out->decision is Wake) {
                lemma_observed_return(i1, i2, p, cpu, vp, out->decision, len);
            } else {
                // The call enters the VP, active if it slept.
                let (e1, e2) = if out is Halt {
                    (
                        i1.with_vp(vp, Vp { activity: Activity::Active, ..i1.vp(vp) }),
                        i2.with_vp(vp, Vp { activity: Activity::Active, ..i2.vp(vp) }),
                    )
                } else {
                    (i1, i2)
                };
                if out is Halt {
                    lemma_view_with_vp(i1, i2, p, vp, e1.vp(vp));
                }
                lemma_observed_enter(e1, e2, p, cpu, vp, len);
            }
        },
        _ => {},
    }
}

/// DispatchVp's return at once, without entering VP `v` of `p`, acts alike on states that `p` can't
/// tell apart: the VP's window request clears, and the root VP, outside `p`, gets the outcome.
proof fn lemma_observed_return(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    v: VpRef,
    decision: crate::exit::Halt,
    len: nat,
)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        s1.partitions.contains_key(p),
        v.partition == p,
        !(decision is Wake),
    ensures
        keeps_view(
            crate::hypercall::vp::halt_now(s1, cpu, v, decision, len),
            crate::hypercall::vp::halt_now(s2, cpu, v, decision, len),
            p,
        ),
{
    let (t1, t2) = (
        crate::hypercall::vp::halt_now(s1, cpu, v, decision, len),
        crate::hypercall::vp::halt_now(s2, cpu, v, decision, len),
    );
    let r = VpRef { partition: ROOT, index: cpu };
    lemma_view_with_vp(s1, s2, p, v, t1.vp(v));
    let (k1, k2) = (s1.with_vp(v, t1.vp(v)), s2.with_vp(v, t2.vp(v)));
    lemma_keeps_view_vp(k1, p, r, t1.vp(r));
    lemma_keeps_view_vp(k2, p, r, t2.vp(r));
    assert(t1 == k1.with_vp(r, t1.vp(r)));
    assert(t2 == k2.with_vp(r, t2.vp(r)));
    lemma_keeps_view_both(k1, k2, t1, t2, p);
}

/// DispatchVp's entry into VP `v` of `p` acts alike on states that `p` can't tell apart: the CPU
/// drops the VP's stale translations, and runs the VP, which `p`'s view holds.
proof fn lemma_observed_enter(s1: State, s2: State, p: PartitionId, cpu: CpuId, v: VpRef, len: nat)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        s1.partitions.contains_key(p),
        v.partition == p,
    ensures
        keeps_view(
            crate::hypercall::vp::dispatch(s1, cpu, v, len),
            crate::hypercall::vp::dispatch(s2, cpu, v, len),
            p,
        ),
{
    let (t1, t2) = (
        crate::hypercall::vp::dispatch(s1, cpu, v, len),
        crate::hypercall::vp::dispatch(s2, cpu, v, len),
    );
    let (f1, f2) = (crate::exit::flush::fresh(s1, v), crate::exit::flush::fresh(s2, v));
    crate::exit::proofs::lemma_fresh_shape(s1, v);
    crate::exit::proofs::lemma_fresh_shape(s2, v);
    lemma_view_with_partition(s1, s2, p, f1.partitions[p], f2.partitions[p]);
    let (r1, r2) = (f1.with_vp(v, t1.vp(v)), f2.with_vp(v, t2.vp(v)));
    lemma_view_with_vp(f1, f2, p, v, t1.vp(v));
    lemma_view_cpu(r1, r2, p, cpu, t1.cpus[cpu], t2.cpus[cpu]);
    assert(t1 == State { cpus: r1.cpus.insert(cpu, t1.cpus[cpu]), ..r1 });
    assert(t2 == State { cpus: r2.cpus.insert(cpu, t2.cpus[cpu]), ..r2 });
}

/// AssertVirtualInterrupt in `p` acts alike on states that `p` can't tell apart: what it delivers
/// to `p`'s VPs, which `p`'s view holds, the call's output says.
proof fn lemma_observed_interrupts(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        keeps_view(s1, s2, p),
        valid(s1, call),
        call is AssertVirtualInterrupt,
        names(call, p),
    ensures
        keeps_view(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    reveal(interrupt::delivered);
    let (t1, t2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
    assert(t2.partitions[p].vps =~= t1.partitions[p].vps);
    lemma_view_with_partition(s1, s2, p, t1.partitions[p], t2.partitions[p]);
}

/// The effect of a valid simple call that names `p` or one of its VPs, or creates `p`, acts alike
/// on states that `p` can't tell apart: it changes `p`'s partition, the routes to its VPs, and the
/// CPU that DispatchVp hands to one of its VPs, as the call and `p`'s view say.
/// AssertVirtualInterrupt's has a lemma of its own (`lemma_observed_interrupts`).
pub proof fn lemma_observed_effect(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Call,
    out: Output,
    len: nat,
)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        valid(s1, call),
        valid(s2, call),
        output(s1, call, out),
        names(call, p) || (call is CreatePartition && out == (Output::Partition { id: p })),
        !(call is AssertVirtualInterrupt),
    ensures
        keeps_view(effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len), p),
{
    let (t1, t2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
    match call {
        Call::CreatePartition { .. } => {
            lemma_view_parts(s1, s2, t1, t2, p);
        },
        Call::DeletePartition { partition } => {
            assert(t1.cpus.dom() =~= s1.cpus.dom());
            assert(t2.cpus.dom() =~= s2.cpus.dom());
            assert forall|c: CpuId| #[trigger] runs_vp_of(t2, c, p) == runs_vp_of(t1, c, p) by {
                assert(runs_vp_of(s2, c, p) == runs_vp_of(s1, c, p));
            }
            assert forall|c: CpuId| #[trigger] runs_vp_of(t1, c, p) implies t2.cpus[c].mode
                == t1.cpus[c].mode by {
                assert(t1.cpus[c].mode == s1.cpus[c].mode);
                assert(runs_vp_of(s1, c, p));
                assert(runs_vp_of(s2, c, p));
                assert(t2.cpus[c].mode == s2.cpus[c].mode);
            }
            assert forall|d: DomainId| #[trigger] domain_of(t2, d, p) == domain_of(t1, d, p) by {}
            assert forall|dev: DeviceId| #[trigger]
                device_of(t2, dev, p) == device_of(t1, dev, p) by {
                if t1.devices.contains_key(dev) {
                    assert(!domain_of(t1, t1.devices[dev], p));
                }
                if t2.devices.contains_key(dev) {
                    assert(!domain_of(t2, t2.devices[dev], p));
                }
            }
            assert forall|r: IrqRoute| r.target.partition == p implies (
            #[trigger] t2.routes.contains(r) == t1.routes.contains(r)) by {
                assert(s2.routes.contains(r) == s1.routes.contains(r));
            }
        },
        Call::SetProperty { .. }
        | Call::SetMsrPolicy { .. }
        | Call::SetHypercallPolicy { .. }
        | Call::FinalizePartition { .. } => {
            lemma_view_with_partition(s1, s2, p, t1.partitions[p], t2.partitions[p]);
        },
        Call::CreateVp { vp, .. }
        | Call::SetVpCpuid { vp, .. }
        | Call::AssertInterrupt { vp, .. } => {
            assert(s2.vp(vp) == s1.vp(vp));
            lemma_view_with_vp(s1, s2, p, vp, t1.vp(vp));
        },
        Call::DeleteVp { vp } => {
            let (u1, u2) = (
                s1.with_partition(p, t1.partitions[p]),
                s2.with_partition(p, t2.partitions[p]),
            );
            lemma_view_with_partition(s1, s2, p, t1.partitions[p], t2.partitions[p]);
            assert forall|r: IrqRoute| r.target.partition == p implies (
            #[trigger] t2.routes.contains(r) == t1.routes.contains(r)) by {
                assert(u2.routes.contains(r) == u1.routes.contains(r));
            }
            assert forall|c: CpuId| #[trigger] runs_vp_of(t2, c, p) == runs_vp_of(t1, c, p) by {
                assert(runs_vp_of(u2, c, p) == runs_vp_of(u1, c, p));
            }
            assert forall|c: CpuId| #[trigger] runs_vp_of(t1, c, p) implies t2.cpus[c].mode
                == t1.cpus[c].mode by {
                assert(runs_vp_of(u1, c, p));
            }
            assert forall|d: DomainId| #[trigger] domain_of(t2, d, p) == domain_of(t1, d, p) by {
                assert(domain_of(u2, d, p) == domain_of(u1, d, p));
            }
            assert forall|d: DomainId| #[trigger] domain_of(t1, d, p) implies t2.domains[d]
                == t1.domains[d] by {
                assert(domain_of(u1, d, p));
            }
            assert forall|dev: DeviceId| #[trigger]
                device_of(t2, dev, p) == device_of(t1, dev, p) by {
                assert(device_of(u2, dev, p) == device_of(u1, dev, p));
            }
            assert forall|dev: DeviceId| #[trigger] device_of(t1, dev, p) implies t2.devices[dev]
                == t1.devices[dev] by {
                assert(device_of(u1, dev, p));
            }
        },
        Call::DispatchVp { .. } => lemma_observed_dispatch(s1, s2, p, cpu, call, out, len),
        Call::SetVpState { vp, regs, activity } => {
            assert(s2.vp(vp) == s1.vp(vp));
            let (u1, u2) = (s1.with_vp(vp, t1.vp(vp)), s2.with_vp(vp, t2.vp(vp)));
            lemma_view_with_vp(s1, s2, p, vp, t1.vp(vp));
            if regs.contains_key(crate::hypercall::vp::tsc_register()) || !regs.dom().disjoint(
                crate::hypercall::vp::page_registers(),
            ) {
                assert(t1.partitions =~= u1.partitions.insert(p, t1.partitions[p]));
                assert(t2.partitions =~= u2.partitions.insert(p, t2.partitions[p]));
                lemma_view_with_partition(u1, u2, p, t1.partitions[p], t2.partitions[p]);
            }
        },
        _ => {},
    }
}

/// A hypercall acts alike on states that `p` can't tell apart.
pub proof fn lemma_observed_call(
    s1: State,
    s2: State,
    t1: State,
    t2: State,
    p: PartitionId,
    cpu: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
)
    requires
        p != ROOT,
        inv(s1),
        inv(s2),
        keeps_view(s1, s2, p),
        hypercall(s1, t1, cpu, call, outcome, len),
        hypercall(s2, t2, cpu, call, outcome, len),
    ensures
        keeps_view(t1, t2, p),
{
    match call {
        Hypercall::Simple { call } => {
            if outcome.status == Some(Status::Success) {
                let out = outcome.out[0];
                assert(outcome.out =~= seq![out]);
                let (e1, e2) = (effect(s1, cpu, call, out, len), effect(s2, cpu, call, out, len));
                if names(call, p) || (call is CreatePartition && out == (Output::Partition {
                    id: p,
                })) {
                    if call is AssertVirtualInterrupt {
                        lemma_observed_interrupts(s1, s2, p, cpu, call, out, len);
                    } else {
                        lemma_observed_effect(s1, s2, p, cpu, call, out, len);
                    }
                } else {
                    lemma_unobserved_effect(s1, p, cpu, call, out, len);
                    lemma_unobserved_effect(s2, p, cpu, call, out, len);
                    lemma_keeps_view_both(s1, s2, e1, e2, p);
                }
                if !(call is DispatchVp) {
                    lemma_keeps_view_returned(e1, p, cpu, outcome, len);
                    lemma_keeps_view_returned(e2, p, cpu, outcome, len);
                    lemma_keeps_view_both(e1, e2, t1, t2, p);
                }
            } else {
                lemma_keeps_view_returned(s1, p, cpu, outcome, len);
                lemma_keeps_view_returned(s2, p, cpu, outcome, len);
                lemma_keeps_view_both(s1, s2, t1, t2, p);
            }
        },
        Hypercall::Rep { reps, start } => {
            let (m1, m2) = (
                rep::after_reps(s1, reps, outcome.out, start, outcome.reps),
                rep::after_reps(s2, reps, outcome.out, start, outcome.reps),
            );
            lemma_observed_reps(s1, s2, reps, outcome.out, start, outcome.reps, p);
            lemma_keeps_view_returned(m1, p, cpu, outcome, len);
            lemma_keeps_view_returned(m2, p, cpu, outcome, len);
            lemma_keeps_view_both(m1, m2, t1, t2, p);
        },
        Hypercall::Malformed { .. } => {
            lemma_keeps_view_returned(s1, p, cpu, outcome, len);
            lemma_keeps_view_returned(s2, p, cpu, outcome, len);
            lemma_keeps_view_both(s1, s2, t1, t2, p);
        },
    }
}

} // verus!
