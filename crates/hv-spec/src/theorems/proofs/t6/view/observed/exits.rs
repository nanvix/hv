// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 over child `p`'s view for the exits of `p`'s VPs, a lemma per kind of exit, each of which
//! unfolds only its own kind's step (`lemma_observed_exit` picks the lemma): one query over every
//! kind took two thirds of the rlimit. Each takes the exit's step in both states, the CPU that runs
//! the VP, and that the VP exists, but not the invariant, which none needs.
use vstd::prelude::*;

use super::*;
use crate::exit::ExitInfo;

verus! {

/// CPUID at a VP of `p` acts alike on states that `p` can't tell apart: its result comes from the
/// VP's own table and registers.
pub proof fn lemma_exit_cpuid(
    s1: State,
    s2: State,
    t1: State,
    t2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        runs_vp_of(s1, cpu, p),
        s1.has_vp(s1.running(cpu)),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        exit is Cpuid,
    ensures
        keeps_view(t1, t2, p),
{
    let v = s1.running(cpu);
    assert(s2.running(cpu) == v);
    assert(s2.vp(v) == s1.vp(v));
    lemma_view_with_vp(s1, s2, p, v, t1.vp(v));
}

/// Stage B's HLT, or a vLAPIC access, at a VP of `p` acts alike on states that `p` can't tell
/// apart: hv completes it from the VP's own state, and either keeps the VP on its CPU or returns
/// to the root as `to_root` does.
pub proof fn lemma_exit_stage_b(
    s1: State,
    s2: State,
    t1: State,
    t2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        runs_vp_of(s1, cpu, p),
        s1.has_vp(s1.running(cpu)),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        exit is StageBHlt || exit is Apic,
    ensures
        keeps_view(t1, t2, p),
{
    let v = s1.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    assert(s2.running(cpu) == v);
    assert(s2.vp(v) == s1.vp(v));
    lemma_view_with_vp(s1, s2, p, v, t1.vp(v));
    let (u1, u2) = (s1.with_vp(v, t1.vp(v)), s2.with_vp(v, t2.vp(v)));
    if (exit is StageBHlt && !(exit->decision is Wake)) || (exit is Apic
        && crate::exit::eoi_broadcast(exit->result)) {
        let (w1, w2) = (u1.with_vp(r, t1.vp(r)), u2.with_vp(r, t2.vp(r)));
        lemma_keeps_view_vp(u1, p, r, t1.vp(r));
        lemma_keeps_view_vp(u2, p, r, t2.vp(r));
        lemma_keeps_view_both(u1, u2, w1, w2, p);
        lemma_view_cpu(w1, w2, p, cpu, t1.cpus[cpu], t2.cpus[cpu]);
        assert(t1 == State { cpus: w1.cpus.insert(cpu, t1.cpus[cpu]), ..w1 });
        assert(t2 == State { cpus: w2.cpus.insert(cpu, t2.cpus[cpu]), ..w2 });
    } else {
        assert(t1 == u1);
        assert(t2 == u2);
    }
}

/// An exit that hv forwards, returning the CPU of `p`'s VP to the root, acts alike on states that
/// `p` can't tell apart (`lemma_view_to_root`).
pub proof fn lemma_exit_forwarded(
    s1: State,
    s2: State,
    t1: State,
    t2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        runs_vp_of(s1, cpu, p),
        s1.has_vp(s1.running(cpu)),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        exit is Mmio || exit is UnknownMsr || exit is ExternalInterrupt || exit is Nmi
            || exit is TripleFault || exit is PortIo || exit is Vmcall || exit is Hlt
            || exit is Deliverable || exit is Yield || exit is EntryRefused,
    ensures
        keeps_view(t1, t2, p),
{
    lemma_view_to_root(s1, s2, p, cpu, exit, info);
}

/// A call that hv handles itself, or a remote flush's completion, at a VP of `p` acts alike on
/// states that `p` can't tell apart: it reads and writes only `p`'s partition.
pub proof fn lemma_exit_fast(
    s1: State,
    s2: State,
    t1: State,
    t2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        runs_vp_of(s1, cpu, p),
        s1.has_vp(s1.running(cpu)),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        exit is FastCall || exit is FlushDone,
    ensures
        keeps_view(t1, t2, p),
{
    let v = s1.running(cpu);
    assert(s2.running(cpu) == v);
    assert(s2.vp(v) == s1.vp(v));
    match exit {
        Exit::FastCall { input } => {
            let c = crate::exit::flush::child_call(s1.vp(v).regs, input);
            crate::exit::proofs::lemma_fast_call_shape(s1, v, c, info);
            crate::exit::proofs::lemma_fast_call_shape(s2, v, c, info);
        },
        _ => {
            crate::exit::proofs::lemma_flush_done_shape(s1, v, info);
            crate::exit::proofs::lemma_flush_done_shape(s2, v, info);
        },
    }
    // The pre-states' partitions differ only in their generations, which the call neither reads
    // nor writes, so the post-states' differ only there too.
    let (a, b) = (s1.partitions[p], s2.partitions[p]);
    assert(b == Partition { ept_gen: b.ept_gen, ..a });
    let (a2, b2) = (t1.partitions[p], t2.partitions[p]);
    assert(b2 == Partition { ept_gen: b2.ept_gen, ..a2 });
    lemma_view_with_partition(s1, s2, p, a2, b2);
}

/// An exit that hv handles at VP `v` of `p`, which keeps running, acts alike on states that `p`
/// can't tell apart: its effect reads the VP's own state, its CPUID view, and `p`'s policy.
pub proof fn lemma_view_handled(
    s1: State,
    s2: State,
    p: PartitionId,
    v: VpRef,
    exit: Exit,
    info: ExitInfo,
)
    requires
        keeps_view(s1, s2, p),
        v.partition == p,
        s1.partitions.contains_key(p),
    ensures
        keeps_view(
            crate::exit::handled(s1, v, exit, info),
            crate::exit::handled(s2, v, exit, info),
            p,
        ),
{
    assert(s2.vp(v) == s1.vp(v));
    let (f1, f2) = (crate::exit::cpuid_view(s1, v), crate::exit::cpuid_view(s2, v));
    assert forall|l: nat, sl: nat| #[trigger] f1(l, sl) == f2(l, sl) by {}
    assert(f1 =~= f2);
    lemma_view_with_vp(s1, s2, p, v, crate::exit::handled(s1, v, exit, info).vp(v));
}

/// An exit of a VP of `p` that hv handles while the VP keeps running acts alike on states that `p`
/// can't tell apart: an access to an MSR in `p`'s policy, to the hypercall page's, the VP index's or
/// reference time's, or another, and every other exit that hv handles (`lemma_view_handled`).
pub proof fn lemma_exit_handled(
    s1: State,
    s2: State,
    t1: State,
    t2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
)
    requires
        p != ROOT,
        keeps_view(s1, s2, p),
        runs_vp_of(s1, cpu, p),
        s1.has_vp(s1.running(cpu)),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        !(exit is Cpuid || exit is StageBHlt || exit is Apic || exit is Mmio || exit is UnknownMsr
            || exit is ExternalInterrupt || exit is Nmi || exit is TripleFault || exit is PortIo
            || exit is Vmcall || exit is Hlt || exit is Deliverable || exit is Yield
            || exit is EntryRefused || exit is FastCall || exit is FlushDone),
    ensures
        keeps_view(t1, t2, p),
{
    let v = s1.running(cpu);
    assert(s2.running(cpu) == v);
    match exit {
        Exit::Msr { msr, write, tsc } => if crate::exit::page_exit(v, exit) {
            lemma_view_page_access(s1, s2, p, v, msr, write, info);
        } else if crate::exit::time::time_exit(v, exit) {
            lemma_view_time_access(s1, s2, p, v, msr, write, tsc, info);
        } else {
            lemma_view_handled(s1, s2, p, v, exit, info);
        },
        _ => lemma_view_handled(s1, s2, p, v, exit, info),
    }
}

} // verus!
