// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 for exits, injection, and events put back, a lemma per kind of step, each of which unfolds
//! only its own kind's step (`lemma_t6_exit` picks the lemma): one query over every kind took more
//! than half the rlimit. Each of the exits' lemmas takes the exit's step in both states, and that
//! the VP that exits exists, but those that may return the CPU to the root VP take the invariant
//! instead, for the root VP's facts.
use vstd::prelude::*;

use super::*;

verus! {

/// T6 for an event put back or injected: the VP's new registers and events come from its own, its
/// partition's stage, and the event.
pub proof fn lemma_t6_events(s1: State, s2: State, p: PartitionId, step: Step, t1: State, t2: State)
    requires
        inv(s1),
        agree(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        step is Inject || step is Untake,
    ensures
        agree(t1, t2, p),
{
    match step {
        Step::Untake { cpu, event } => {
            let v = s1.running(cpu);
            let (u1, u2) = (s1.vp(v), s2.vp(v));
            lemma_running(s1, cpu);
            lemma_agree_vp(s1, s2, p, v);
            let (apic1, apic2) = (s1.partitions[v.partition].apic, s2.partitions[v.partition].apic);
            assert(apic1 == apic2);
            lemma_agree_with_vp(
                s1,
                s2,
                p,
                v,
                Vp { regs: untaken_regs(apic1, u1, event), events: u1.events.insert(event), ..u1 },
                Vp { regs: untaken_regs(apic2, u2, event), events: u2.events.insert(event), ..u2 },
            );
        },
        Step::Inject { cpu, event } => {
            let v = s1.running(cpu);
            let (u1, u2) = (s1.vp(v), s2.vp(v));
            lemma_running(s1, cpu);
            lemma_agree_vp(s1, s2, p, v);
            let a = Activity::Active;
            let (apic1, apic2) = (s1.partitions[v.partition].apic, s2.partitions[v.partition].apic);
            assert(apic1 == apic2);
            lemma_agree_with_vp(
                s1,
                s2,
                p,
                v,
                Vp {
                    regs: taken_regs(apic1, u1, event),
                    activity: a,
                    events: untaken(u1.events, event),
                    ..u1
                },
                Vp {
                    regs: taken_regs(apic2, u2, event),
                    activity: a,
                    events: untaken(u2.events, event),
                    ..u2
                },
            );
        },
        _ => {},
    }
}

/// T6 for CPUID, INIT, and SIPI: the VP's new state comes from its own, and from what the step and
/// the platform say.
pub proof fn lemma_t6_exit_own(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
    t1: State,
    t2: State,
)
    requires
        agree(s1, s2, p),
        s1.has_vp(s1.running(cpu)),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        exit is Cpuid || exit is Init || exit is Sipi,
    ensures
        agree(t1, t2, p),
{
    let v = s1.running(cpu);
    let (u1, u2) = (s1.vp(v), s2.vp(v));
    lemma_agree_vp(s1, s2, p, v);
    match exit {
        Exit::Cpuid { leaf, subleaf } => {
            let r1 = cpuid_return(u1.regs, cpuid_result(s1, v, leaf, subleaf), info);
            let r2 = cpuid_return(u2.regs, cpuid_result(s2, v, leaf, subleaf), info);
            lemma_agree_regs(s1, s2, p, v, r1, r2);
        },
        Exit::Init => {
            let a = Activity::WaitForSipi;
            let signature = root_cpuid(cpu, 1, 0).0;
            let cs = root_code_attributes(s1.platform.backend);
            lemma_agree_with_vp(
                s1,
                s2,
                p,
                v,
                Vp { regs: init_state(u1.regs, signature, cs), activity: a, ..u1 },
                Vp { regs: init_state(u2.regs, signature, cs), activity: a, ..u2 },
            );
        },
        Exit::Sipi { vector } => {
            let a = Activity::Active;
            let cs = root_code_attributes(s1.platform.backend);
            lemma_agree_with_vp(
                s1,
                s2,
                p,
                v,
                Vp { regs: sipi_state(u1.regs, vector, cs), activity: a, ..u1 },
                Vp { regs: sipi_state(u2.regs, vector, cs), activity: a, ..u2 },
            );
        },
        _ => {},
    }
}

/// T6 for the exits that may return a child's CPU to the root: those that hv forwards, stage B's
/// HLT, and vLAPIC accesses.
pub proof fn lemma_t6_exit_stop(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
    t1: State,
    t2: State,
)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        exit is Mmio || exit is UnknownMsr || exit is ExternalInterrupt || exit is Nmi
            || exit is TripleFault || exit is PortIo || exit is Hlt || exit is Deliverable
            || exit is Yield || exit is EntryRefused || exit is StageBHlt || exit is Apic,
    ensures
        agree(t1, t2, p),
{
    match exit {
        Exit::StageBHlt { decision } => lemma_t6_stage_b_hlt(s1, s2, p, cpu, decision, info),
        Exit::Apic { op: access, result, .. } => lemma_t6_apic(
            s1,
            s2,
            p,
            cpu,
            exit,
            access,
            result,
            info,
        ),
        _ => lemma_t6_to_root(s1, s2, p, cpu, exit, info),
    }
}

/// T6 for VMCALL other than a hypercall: hv handles the root's, and forwards a child's.
pub proof fn lemma_t6_exit_vmcall(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
    t1: State,
    t2: State,
)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        exit is Vmcall,
    ensures
        agree(t1, t2, p),
{
    let v = s1.running(cpu);
    lemma_running(s1, cpu);
    if v.partition == ROOT {
        lemma_t6_handled(s1, s2, p, v, exit, info);
    } else {
        lemma_t6_to_root(s1, s2, p, cpu, exit, info);
    }
}

/// T6 for a call that hv handles for a child itself, and for a remote flush's completion: each
/// changes only the VP's partition's remote flush marks, its waits, and its VPs' registers.
pub proof fn lemma_t6_exit_fast(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
    t1: State,
    t2: State,
)
    requires
        agree(s1, s2, p),
        s1.has_vp(s1.running(cpu)),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        exit is FastCall || exit is FlushDone,
    ensures
        agree(t1, t2, p),
{
    let v = s1.running(cpu);
    let (u1, u2) = (s1.vp(v), s2.vp(v));
    lemma_agree_vp(s1, s2, p, v);
    if v.partition == p {
        assert(s1.partitions[p].vps =~= s2.partitions[p].vps);
    }
    match exit {
        Exit::FastCall { input } => {
            let (c1, c2) = (
                crate::exit::flush::child_call(u1.regs, input),
                crate::exit::flush::child_call(u2.regs, input),
            );
            crate::exit::proofs::lemma_fast_call_shape(s1, v, c1, info);
            crate::exit::proofs::lemma_fast_call_shape(s2, v, c2, info);
        },
        _ => {
            crate::exit::proofs::lemma_flush_done_shape(s1, v, info);
            crate::exit::proofs::lemma_flush_done_shape(s2, v, info);
        },
    }
    lemma_agree_flush_shaped(s1, s2, p, v.partition, t1, t2);
}

/// T6 for the exits that hv handles while the VP keeps running: accesses to the MSRs in the
/// partition's policy, to the hypercall page's, the VP index's or reference time's, or another, and
/// the others that `handled` covers.
pub proof fn lemma_t6_exit_handled(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
    t1: State,
    t2: State,
)
    requires
        agree(s1, s2, p),
        s1.has_vp(s1.running(cpu)),
        crate::exit::exit(s1, t1, cpu, exit, info),
        crate::exit::exit(s2, t2, cpu, exit, info),
        !(exit is Cpuid || exit is Init || exit is Sipi || exit is Mmio || exit is UnknownMsr
            || exit is ExternalInterrupt || exit is Nmi || exit is TripleFault || exit is PortIo
            || exit is Hlt || exit is Deliverable || exit is Yield || exit is EntryRefused
            || exit is StageBHlt || exit is Apic || exit is Vmcall || exit is FastCall
            || exit is FlushDone),
    ensures
        agree(t1, t2, p),
{
    let v = s1.running(cpu);
    match exit {
        Exit::Msr { msr, write, tsc } => if page_exit(v, exit) {
            lemma_t6_page_access(s1, s2, p, v, msr, write, info);
        } else if time::time_exit(v, exit) {
            lemma_t6_time_access(s1, s2, p, v, msr, write, tsc, info);
        } else {
            lemma_t6_handled(s1, s2, p, v, exit, info);
        },
        _ => lemma_t6_handled(s1, s2, p, v, exit, info),
    }
}

} // verus!
