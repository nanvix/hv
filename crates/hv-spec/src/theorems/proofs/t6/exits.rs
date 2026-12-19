// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6 for exits, injection, and events put back: hv reads and writes only the state of the VP that
//! exits, and that of the root VP, which is outside every child.
use vstd::prelude::*;

use super::*;
use crate::exit::*;

verus! {

/// T6 for exits, injection, and events put back.
pub proof fn lemma_t6_exit(s1: State, s2: State, p: PartitionId, step: Step, t1: State, t2: State)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        next(s1, t1, step),
        next(s2, t2, step),
        step is Exit || step is Inject || step is Untake,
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
        Step::Exit { cpu, exit, info } => {
            let v = s1.running(cpu);
            let (u1, u2) = (s1.vp(v), s2.vp(v));
            lemma_running(s1, cpu);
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
                Exit::Mmio { .. }
                | Exit::UnknownMsr { .. }
                | Exit::ExternalInterrupt
                | Exit::Nmi
                | Exit::TripleFault
                | Exit::PortIo { .. }
                | Exit::Hlt
                | Exit::Deliverable
                | Exit::Yield => lemma_t6_to_root(s1, s2, p, cpu, exit, info),
                Exit::StageBHlt { decision } => lemma_t6_stage_b_hlt(
                    s1,
                    s2,
                    p,
                    cpu,
                    decision,
                    info,
                ),
                Exit::Apic { op: access, result } => lemma_t6_apic(
                    s1,
                    s2,
                    p,
                    cpu,
                    exit,
                    access,
                    result,
                    info,
                ),
                Exit::Vmcall => if v.partition == ROOT {
                    lemma_t6_handled(s1, s2, p, v, exit, info);
                } else {
                    lemma_t6_to_root(s1, s2, p, cpu, exit, info);
                },
                Exit::Msr { msr, write, tsc } => if page_exit(v, exit) {
                    lemma_t6_page_access(s1, s2, p, v, msr, write, info);
                } else if time::time_exit(v, exit) {
                    lemma_t6_time_access(s1, s2, p, v, msr, write, tsc, info);
                } else {
                    lemma_t6_handled(s1, s2, p, v, exit, info);
                },
                Exit::FastCall { input } => {
                    if v.partition == p {
                        assert(s1.partitions[p].vps =~= s2.partitions[p].vps);
                    }
                    let (c1, c2) = (
                        crate::exit::flush::child_call(u1.regs, input),
                        crate::exit::flush::child_call(u2.regs, input),
                    );
                    crate::exit::proofs::lemma_fast_call_shape(s1, v, c1, info);
                    crate::exit::proofs::lemma_fast_call_shape(s2, v, c2, info);
                    lemma_agree_flush_shaped(s1, s2, p, v.partition, t1, t2);
                },
                Exit::FlushDone => {
                    if v.partition == p {
                        assert(s1.partitions[p].vps =~= s2.partitions[p].vps);
                    }
                    crate::exit::proofs::lemma_flush_done_shape(s1, v, info);
                    crate::exit::proofs::lemma_flush_done_shape(s2, v, info);
                    lemma_agree_flush_shaped(s1, s2, p, v.partition, t1, t2);
                },
                _ => lemma_t6_handled(s1, s2, p, v, exit, info),
            }
        },
        _ => {},
    }
}

/// An access to the hypercall page's MSRs keeps states agreeing: it reads and writes only the
/// VP's partition, whose page is registers too when it's outside `p`.
pub proof fn lemma_t6_page_access(
    s1: State,
    s2: State,
    p: PartitionId,
    v: VpRef,
    msr: nat,
    write: bool,
    info: ExitInfo,
)
    requires
        agree(s1, s2, p),
        s1.has_vp(v),
    ensures
        agree(page_access(s1, v, msr, write, info), page_access(s2, v, msr, write, info), p),
{
    let q = v.partition;
    lemma_agree_vp(s1, s2, p, v);
    lemma_agree_part(s1, s2, p, q);
    let (t1, t2) = (page_access(s1, v, msr, write, info), page_access(s2, v, msr, write, info));
    let (a, b) = (t1.partitions[q], t2.partitions[q]);
    assert(t1.partitions =~= s1.partitions.insert(q, a));
    assert(t2.partitions =~= s2.partitions.insert(q, b));
    if q == p {
        assert(s1.partitions[q].vps =~= s2.partitions[q].vps);
        assert(a == b);
    } else {
        assert(a.vps.dom() =~= b.vps.dom());
    }
    lemma_agree_with_partition(s1, s2, p, q, a, b);
    assert(t1 == s1.with_partition(q, a));
    assert(t2 == s2.with_partition(q, b));
}

/// An access to the VP index's or reference time's MSRs keeps states agreeing: it reads the VP,
/// its partition, and the platform, and writes only the VP's registers and the partition's
/// reference TSC MSR, which is a register too when it's outside `p`.
pub proof fn lemma_t6_time_access(
    s1: State,
    s2: State,
    p: PartitionId,
    v: VpRef,
    msr: nat,
    write: bool,
    tsc: nat,
    info: ExitInfo,
)
    requires
        agree(s1, s2, p),
        s1.has_vp(v),
    ensures
        agree(
            time::time_access(s1, v, msr, write, tsc, info),
            time::time_access(s2, v, msr, write, tsc, info),
            p,
        ),
{
    let q = v.partition;
    lemma_agree_vp(s1, s2, p, v);
    lemma_agree_part(s1, s2, p, q);
    let (t1, t2) = (
        time::time_access(s1, v, msr, write, tsc, info),
        time::time_access(s2, v, msr, write, tsc, info),
    );
    let (a, b) = (t1.partitions[q], t2.partitions[q]);
    assert(t1.partitions =~= s1.partitions.insert(q, a));
    assert(t2.partitions =~= s2.partitions.insert(q, b));
    if q == p {
        assert(s1.partitions[q].vps =~= s2.partitions[q].vps);
        assert(a == b);
    } else {
        assert(a.vps.dom() =~= b.vps.dom());
    }
    lemma_agree_with_partition(s1, s2, p, q, a, b);
    assert(t1 == s1.with_partition(q, a));
    assert(t2 == s2.with_partition(q, b));
}

/// An exit that hv handles keeps states agreeing: its effect on the VP depends only on the VP's
/// own state, its CPUID view, and its partition's policy.
pub proof fn lemma_t6_handled(
    s1: State,
    s2: State,
    p: PartitionId,
    v: VpRef,
    exit: Exit,
    info: ExitInfo,
)
    requires
        agree(s1, s2, p),
        s1.has_vp(v),
    ensures
        agree(handled(s1, v, exit, info), handled(s2, v, exit, info), p),
{
    lemma_agree_vp(s1, s2, p, v);
    lemma_agree_part(s1, s2, p, v.partition);
    let policy = s1.partitions[v.partition].policy;
    let (c1, c2) = (cpuid_view(s1, v), cpuid_view(s2, v));
    if v.partition == p {
        assert(c1 =~= c2);
    }
    let r1 = handled_effect(exit, info, s1.vp(v).regs, c1, policy);
    let r2 = handled_effect(exit, info, s2.vp(v).regs, c2, policy);
    lemma_agree_regs(s1, s2, p, v, r1, r2);
}

/// A child's CPU returning to the root keeps states agreeing: hv saves the child's state from its
/// own, and the root VP, which gets the exit message, is outside every child.
pub proof fn lemma_t6_to_root(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    exit: Exit,
    info: ExitInfo,
)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        s1.cpus.contains_key(cpu),
        s1.running(cpu).partition != ROOT,
    ensures
        agree(to_root(s1, cpu, exit, info), to_root(s2, cpu, exit, info), p),
{
    let v = s1.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    let (u1, u2) = (s1.vp(v), s2.vp(v));
    lemma_running(s1, cpu);
    lemma_agree_vp(s1, s2, p, v);
    assert(s1.partitions[ROOT].vps.contains_key(cpu));
    lemma_agree_vp(s1, s2, p, r);
    lemma_agree_part(s1, s2, p, ROOT);
    let activity = if exit is TripleFault {
        Activity::Shutdown
    } else {
        u1.activity
    };
    let (regs1, regs2) = if exit is Yield {
        (u1.regs, u2.regs)
    } else {
        (saved(exit, u1.regs, info), saved(exit, u2.regs, info))
    };
    let (x1, x2) = (
        Vp { run: RunState::Idle, activity, regs: regs1, window: false, ..u1 },
        Vp { run: RunState::Idle, activity, regs: regs2, window: false, ..u2 },
    );
    lemma_agree_with_vp(s1, s2, p, v, x1, x2);
    let (w1, w2) = (s1.with_vp(v, x1), s2.with_vp(v, x2));
    // The CPUs agree, so both root VPs resume past a VMCALL of the same length.
    let len = s1.cpus[cpu].mode->vmcall_len;
    assert(s2.cpus[cpu].mode->vmcall_len == len);
    let ret1 = dispatch_return(s1.vp(r).regs, v, exit, info, regs1, len);
    let ret2 = dispatch_return(s2.vp(r).regs, v, exit, info, regs2, len);
    lemma_agree_with_vp(w1, w2, p, r, Vp { regs: ret1, ..s1.vp(r) }, Vp { regs: ret2, ..s2.vp(r) });
    lemma_agree_fields(
        w1.with_vp(r, Vp { regs: ret1, ..s1.vp(r) }),
        w2.with_vp(r, Vp { regs: ret2, ..s2.vp(r) }),
        p,
        to_root(s1, cpu, exit, info),
        to_root(s2, cpu, exit, info),
    );
}

/// Stage B's HLT keeps states agreeing: hv completes the VP's HLT from its own state, the step
/// carries its decision, and the root VP, which a return reaches, is outside every child.
pub proof fn lemma_t6_stage_b_hlt(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    decision: Halt,
    info: ExitInfo,
)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        s1.cpus.contains_key(cpu),
        s1.running(cpu).partition != ROOT,
    ensures
        agree(after_halt(s1, cpu, decision, info), after_halt(s2, cpu, decision, info), p),
{
    let v = s1.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    lemma_running(s1, cpu);
    lemma_agree_vp(s1, s2, p, v);
    assert(s2.running(cpu) == v);
    let (h1, h2) = (hlt_vp(s1, cpu, info), hlt_vp(s2, cpu, info));
    let (t1, t2) = (after_halt(s1, cpu, decision, info), after_halt(s2, cpu, decision, info));
    if decision is Wake {
        lemma_agree_with_vp(
            s1,
            s2,
            p,
            v,
            Vp { activity: Activity::Active, ..h1 },
            Vp { activity: Activity::Active, ..h2 },
        );
    } else {
        assert(s1.partitions[ROOT].vps.contains_key(cpu));
        lemma_agree_vp(s1, s2, p, r);
        lemma_agree_part(s1, s2, p, ROOT);
        let (x1, x2) = (
            Vp { run: RunState::Idle, window: false, ..h1 },
            Vp { run: RunState::Idle, window: false, ..h2 },
        );
        lemma_agree_with_vp(s1, s2, p, v, x1, x2);
        let (w1, w2) = (s1.with_vp(v, x1), s2.with_vp(v, x2));
        // The CPUs agree, so both root VPs resume past a VMCALL of the same length.
        assert(s2.cpus[cpu].mode->vmcall_len == s1.cpus[cpu].mode->vmcall_len);
        let (y1, y2) = (
            Vp { regs: t1.vp(r).regs, ..s1.vp(r) },
            Vp { regs: t2.vp(r).regs, ..s2.vp(r) },
        );
        lemma_agree_with_vp(w1, w2, p, r, y1, y2);
        lemma_agree_fields(w1.with_vp(r, y1), w2.with_vp(r, y2), p, t1, t2);
    }
}

/// A stage B VP's vLAPIC access keeps states agreeing: the VP's new registers come from its own,
/// and its new events from its own and the step's result, and an EOI broadcast returns to the root,
/// as stage B's HLT does (`lemma_t6_stage_b_hlt`).
proof fn lemma_t6_apic(
    s1: State,
    s2: State,
    p: PartitionId,
    cpu: CpuId,
    e: Exit,
    access: ApicAccess,
    result: ApicResult,
    info: ExitInfo,
)
    requires
        inv(s1),
        p != ROOT,
        agree(s1, s2, p),
        s1.cpus.contains_key(cpu),
        s1.running(cpu).partition != ROOT,
    ensures
        agree(
            apic_served(s1, cpu, e, access, result, info),
            apic_served(s2, cpu, e, access, result, info),
            p,
        ),
{
    let v = s1.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    lemma_running(s1, cpu);
    lemma_agree_vp(s1, s2, p, v);
    assert(s2.running(cpu) == v);
    let (u1, u2) = (s1.vp(v), s2.vp(v));
    let (t1, t2) = (
        apic_served(s1, cpu, e, access, result, info),
        apic_served(s2, cpu, e, access, result, info),
    );
    let (x1, x2) = (
        Vp {
            regs: apic_regs(u1.regs, access, result, info),
            events: apic_events(u1.events, result, v),
            ..u1
        },
        Vp {
            regs: apic_regs(u2.regs, access, result, info),
            events: apic_events(u2.events, result, v),
            ..u2
        },
    );
    if eoi_broadcast(result) {
        assert(s1.partitions[ROOT].vps.contains_key(cpu));
        lemma_agree_vp(s1, s2, p, r);
        lemma_agree_part(s1, s2, p, ROOT);
        let (y1, y2) = (
            Vp { run: RunState::Idle, window: false, ..x1 },
            Vp { run: RunState::Idle, window: false, ..x2 },
        );
        lemma_agree_with_vp(s1, s2, p, v, y1, y2);
        let (w1, w2) = (s1.with_vp(v, y1), s2.with_vp(v, y2));
        // The CPUs agree, so both root VPs resume past a VMCALL of the same length.
        assert(s2.cpus[cpu].mode->vmcall_len == s1.cpus[cpu].mode->vmcall_len);
        let (z1, z2) = (
            Vp { regs: t1.vp(r).regs, ..s1.vp(r) },
            Vp { regs: t2.vp(r).regs, ..s2.vp(r) },
        );
        lemma_agree_with_vp(w1, w2, p, r, z1, z2);
        lemma_agree_fields(w1.with_vp(r, z1), w2.with_vp(r, z2), p, t1, t2);
    } else {
        lemma_agree_with_vp(s1, s2, p, v, x1, x2);
    }
}

} // verus!
