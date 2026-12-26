// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 over child `p`'s view: every step acts alike on states that `p` can't tell apart
//! (`lemma_t6_view`). A step that `p` takes part in changes `p`'s view as the step and that view
//! say: an exit, an injection, or a run of one of its VPs, an interrupt made pending at one, or a
//! hypercall on its behalf (`calls`); every other step keeps its view (`unobserved`).
//! `lemma_t6_view` proves each kind of step in a lemma of its own: one query over every kind
//! exceeds the rlimit with a solver of its own (`-V spinoff-all`). Likewise, `lemma_observed_exit`
//! proves each kind of exit in a lemma of its own (`exits`).
use vstd::prelude::*;

use super::alike::*;
use super::calls::*;
use super::unobserved::*;
use super::*;
use crate::exit::Exit;
use exits::*;

pub mod exits;

verus! {

/// A VP of `p` that stops, returning its CPU to the root, keeps states that `p` can't tell apart
/// so.
pub proof fn lemma_view_to_root(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: crate::exit::Exit,
    info: crate::exit::ExitInfo,
)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        runs_vp_of(s1, cpu, p),
        s1.has_vp(s1.running(cpu)),
    ensures
        keeps_view(
            crate::exit::to_root(s1, cpu, exit, info),
            crate::exit::to_root(s2, cpu, exit, info),
            p,
        ),
{
    let v = s1.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    let (t1, t2) = (
        crate::exit::to_root(s1, cpu, exit, info),
        crate::exit::to_root(s2, cpu, exit, info),
    );
    assert(s2.running(cpu) == v);
    assert(s2.vp(v) == s1.vp(v));
    let (u1, u2) = (s1.with_vp(v, t1.vp(v)), s2.with_vp(v, t2.vp(v)));
    lemma_view_with_vp(s1, s2, p, v, t1.vp(v));
    let (w1, w2) = (u1.with_vp(r, t1.vp(r)), u2.with_vp(r, t2.vp(r)));
    lemma_keeps_view_vp(u1, p, r, t1.vp(r));
    lemma_keeps_view_vp(u2, p, r, t2.vp(r));
    lemma_keeps_view_both(u1, u2, w1, w2, p);
    lemma_view_cpu(w1, w2, p, cpu, t1.cpus[cpu], t2.cpus[cpu]);
    assert(t1 == State { cpus: w1.cpus.insert(cpu, t1.cpus[cpu]), ..w1 });
    assert(t2 == State { cpus: w2.cpus.insert(cpu, t2.cpus[cpu]), ..w2 });
}

/// A VP of `p` that accesses the hypercall page's MSRs keeps states that `p` can't tell apart so:
/// the access reads and writes only `p`'s page, its address space, and the VP's registers.
pub proof fn lemma_view_page_access(
    s1: State,
    s2: State,
    p: PartitionId,
    v: VpRef,
    msr: nat,
    write: bool,
    info: crate::exit::ExitInfo,
)
    requires
        keeps_view(s1, s2, p),
        v.partition == p,
        s1.has_vp(v),
    ensures
        keeps_view(
            crate::exit::page_access(s1, v, msr, write, info),
            crate::exit::page_access(s2, v, msr, write, info),
            p,
        ),
{
    let (t1, t2) = (
        crate::exit::page_access(s1, v, msr, write, info),
        crate::exit::page_access(s2, v, msr, write, info),
    );
    let (a, b) = (s1.partitions[p], s2.partitions[p]);
    assert(b == Partition { ept_gen: b.ept_gen, ..a });
    assert(t1.partitions =~= s1.partitions.insert(p, t1.partitions[p]));
    assert(t2.partitions =~= s2.partitions.insert(p, t2.partitions[p]));
    lemma_view_with_partition(s1, s2, p, t1.partitions[p], t2.partitions[p]);
}

/// A VP of `p` that accesses the VP index's or reference time's MSRs keeps states that `p` can't
/// tell apart so: the access reads `p`'s VP, its partition, and the platform, and writes only the
/// VP's registers and `p`'s reference TSC MSR.
pub proof fn lemma_view_time_access(
    s1: State,
    s2: State,
    p: PartitionId,
    v: VpRef,
    msr: nat,
    write: bool,
    tsc: nat,
    info: crate::exit::ExitInfo,
)
    requires
        keeps_view(s1, s2, p),
        v.partition == p,
        s1.has_vp(v),
    ensures
        keeps_view(
            crate::exit::time::time_access(s1, v, msr, write, tsc, info),
            crate::exit::time::time_access(s2, v, msr, write, tsc, info),
            p,
        ),
{
    let (t1, t2) = (
        crate::exit::time::time_access(s1, v, msr, write, tsc, info),
        crate::exit::time::time_access(s2, v, msr, write, tsc, info),
    );
    let (a, b) = (s1.partitions[p], s2.partitions[p]);
    assert(b == Partition { ept_gen: b.ept_gen, ..a });
    assert(t1.partitions =~= s1.partitions.insert(p, t1.partitions[p]));
    assert(t2.partitions =~= s2.partitions.insert(p, t2.partitions[p]));
    lemma_view_with_partition(s1, s2, p, t1.partitions[p], t2.partitions[p]);
}

/// An exit, an injection, or an event put back at a VP of `p` acts alike on states that `p` can't
/// tell apart: the VP's new state comes from its own, from what the step says, and from its
/// partition's MSR policy and address space. Each kind of exit has a lemma of its own (`exits`),
/// which unfolds only that kind's step.
pub proof fn lemma_observed_exit(
    s1: State,
    s2: State,
    step: Step,
    t1: State,
    t2: State,
    p: PartitionId,
)
    requires
        p != ROOT,
        inv(s1),
        keeps_view(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        observed(s1, step, p),
        step is Exit || step is Inject || step is Untake,
    ensures
        keeps_view(t1, t2, p),
{
    match step {
        Step::Exit { cpu, exit, info } => {
            crate::state::proofs::lemma_running(s1, cpu);
            assert(runs_vp_of(s1, cpu, p));
            match exit {
                Exit::Cpuid { .. } => lemma_exit_cpuid(s1, s2, t1, t2, p, cpu, exit, info),
                Exit::StageBHlt { .. } | Exit::Apic { .. } => lemma_exit_stage_b(
                    s1,
                    s2,
                    t1,
                    t2,
                    p,
                    cpu,
                    exit,
                    info,
                ),
                Exit::Mmio { .. }
                | Exit::UnknownMsr { .. }
                | Exit::ExternalInterrupt
                | Exit::Nmi
                | Exit::TripleFault
                | Exit::PortIo { .. }
                | Exit::Vmcall
                | Exit::Hlt
                | Exit::Deliverable
                | Exit::Yield
                | Exit::EntryRefused => lemma_exit_forwarded(s1, s2, t1, t2, p, cpu, exit, info),
                Exit::FastCall { .. } | Exit::FlushDone => lemma_exit_fast(
                    s1,
                    s2,
                    t1,
                    t2,
                    p,
                    cpu,
                    exit,
                    info,
                ),
                _ => lemma_exit_handled(s1, s2, t1, t2, p, cpu, exit, info),
            }
        },
        Step::Inject { cpu, .. } | Step::Untake { cpu, .. } => {
            let v = s1.running(cpu);
            crate::state::proofs::lemma_running(s1, cpu);
            assert(runs_vp_of(s1, cpu, p));
            assert(s2.running(cpu) == v);
            assert(s2.vp(v) == s1.vp(v));
            lemma_view_with_vp(s1, s2, p, v, t1.vp(v));
        },
        _ => {},
    }
}

/// An exit, an injection, an event put back, or a run of the VP that a CPU runs acts alike on
/// states that `p` can't tell apart.
proof fn lemma_view_vp_step(s1: State, s2: State, step: Step, t1: State, t2: State, p: PartitionId)
    requires
        p != ROOT,
        inv(s1),
        keeps_view(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        step is Exit || step is Inject || step is Untake || step is Run,
    ensures
        keeps_view(t1, t2, p),
{
    match step {
        Step::Exit { cpu, .. }
        | Step::Inject { cpu, .. }
        | Step::Untake { cpu, .. }
        | Step::Run { cpu, .. } => {
            assert(runs_vp_of(s2, cpu, p) == runs_vp_of(s1, cpu, p));
            if observed(s1, step, p) {
                crate::state::proofs::lemma_running(s1, cpu);
                assert(runs_vp_of(s1, cpu, p));
                if step is Run {
                    let v = s1.running(cpu);
                    assert(s2.vp(v) == s1.vp(v));
                    lemma_view_with_vp(s1, s2, p, v, t1.vp(v));
                } else {
                    lemma_observed_exit(s1, s2, step, t1, t2, p);
                }
            } else {
                assert(!observed(s2, step, p));
                if step is Run {
                    lemma_unobserved_env(s1, step, t1, p);
                    lemma_unobserved_env(s2, step, t2, p);
                } else {
                    lemma_unobserved_exit(s1, step, t1, p);
                    lemma_unobserved_exit(s2, step, t2, p);
                }
                lemma_keeps_view_both(s1, s2, t1, t2, p);
            }
        },
        _ => {},
    }
}

/// A device interrupt acts alike on states that `p` can't tell apart.
proof fn lemma_view_device(s1: State, s2: State, step: Step, t1: State, t2: State, p: PartitionId)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        step is DeviceInterrupt,
    ensures
        keeps_view(t1, t2, p),
{
    match step {
        Step::DeviceInterrupt { route } => {
            if observed(s1, step, p) {
                assert(s2.vp(route.target) == s1.vp(route.target));
                lemma_view_with_vp(s1, s2, p, route.target, t1.vp(route.target));
            } else {
                lemma_unobserved_env(s1, step, t1, p);
                lemma_unobserved_env(s2, step, t2, p);
                lemma_keeps_view_both(s1, s2, t1, t2, p);
            }
        },
        _ => {},
    }
}

/// An IPI acts alike on states that `p` can't tell apart.
proof fn lemma_view_ipi(s1: State, s2: State, step: Step, t1: State, t2: State, p: PartitionId)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        step is Ipi,
    ensures
        keeps_view(t1, t2, p),
{
    match step {
        Step::Ipi { cpu, target, .. } => {
            if observed(s1, step, p) {
                assert(runs_vp_of(s1, cpu, p));
                assert(s2.running(cpu) == s1.running(cpu));
                assert(s2.vp(target) == s1.vp(target));
                lemma_view_with_vp(s1, s2, p, target, t1.vp(target));
            } else {
                lemma_unobserved_env(s1, step, t1, p);
                lemma_unobserved_env(s2, step, t2, p);
                lemma_keeps_view_both(s1, s2, t1, t2, p);
            }
        },
        _ => {},
    }
}

/// A stage B VP's timer expiry acts alike on states that `p` can't tell apart.
proof fn lemma_view_expire(s1: State, s2: State, step: Step, t1: State, t2: State, p: PartitionId)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        step is Expire,
    ensures
        keeps_view(t1, t2, p),
{
    match step {
        Step::Expire { vp, .. } => {
            if observed(s1, step, p) {
                assert(s2.vp(vp) == s1.vp(vp));
                lemma_view_with_vp(s1, s2, p, vp, t1.vp(vp));
            } else {
                lemma_unobserved_env(s1, step, t1, p);
                lemma_unobserved_env(s2, step, t2, p);
                lemma_keeps_view_both(s1, s2, t1, t2, p);
            }
        },
        _ => {},
    }
}

/// A finalized AssertVirtualInterrupt's hold of a VP acts alike on states that `p` can't tell
/// apart: what a VP of `p` takes comes from the call, and its new state from its own.
proof fn lemma_view_visit(s1: State, s2: State, step: Step, t1: State, t2: State, p: PartitionId)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        step is InterruptVisit,
    ensures
        keeps_view(t1, t2, p),
{
    match step {
        Step::InterruptVisit { vp, .. } => {
            if observed(s1, step, p) {
                assert(s2.vp(vp) == s1.vp(vp));
                lemma_view_with_vp(s1, s2, p, vp, t1.vp(vp));
            } else {
                lemma_unobserved_env(s1, step, t1, p);
                lemma_unobserved_env(s2, step, t2, p);
                lemma_keeps_view_both(s1, s2, t1, t2, p);
            }
        },
        _ => {},
    }
}

/// The other steps, which `p` doesn't take part in, keep its view in both states.
proof fn lemma_view_other(s1: State, s2: State, step: Step, t1: State, t2: State, p: PartitionId)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        !(step is Hypercall),
        !(step is Exit),
        !(step is Inject),
        !(step is Untake),
        !(step is Run),
        !(step is DeviceInterrupt),
        !(step is Ipi),
        !(step is Expire),
        !(step is InterruptVisit),
    ensures
        keeps_view(t1, t2, p),
{
    lemma_unobserved_env(s1, step, t1, p);
    lemma_unobserved_env(s2, step, t2, p);
    lemma_keeps_view_both(s1, s2, t1, t2, p);
}

/// Every step acts alike on states that `p` can't tell apart: one that `p` takes part in changes
/// `p`'s view as the step and that view say, and every other step keeps the view in both.
pub proof fn lemma_t6_view(s1: State, s2: State, step: Step, t1: State, t2: State, p: PartitionId)
    requires
        p != ROOT,
        inv(s1),
        inv(s2),
        observe(s1, p) == observe(s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
    ensures
        observe(t1, p) == observe(t2, p),
{
    lemma_view_keeps(s1, s2, p);
    match step {
        Step::Hypercall { cpu, call, outcome, len } => {
            lemma_observed_call(s1, s2, t1, t2, p, cpu, call, outcome, len);
        },
        Step::Exit { .. } | Step::Inject { .. } | Step::Untake { .. } | Step::Run { .. } => {
            lemma_view_vp_step(s1, s2, step, t1, t2, p);
        },
        Step::DeviceInterrupt { .. } => lemma_view_device(s1, s2, step, t1, t2, p),
        Step::Ipi { .. } => lemma_view_ipi(s1, s2, step, t1, t2, p),
        Step::Expire { .. } => lemma_view_expire(s1, s2, step, t1, t2, p),
        Step::InterruptVisit { .. } => lemma_view_visit(s1, s2, step, t1, t2, p),
        _ => lemma_view_other(s1, s2, step, t1, t2, p),
    }
    lemma_keeps_view_sym(t1, t2, p);
    lemma_keeps_view(t2, t1, p);
}

} // verus!
