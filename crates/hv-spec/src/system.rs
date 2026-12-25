// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The system as a transition system: its steps, its initial states, and its step relation.
use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::timer::Count;

#[cfg(verus_keep_ghost)]
use crate::abi::apic::vlapic_names;
use crate::exit::{Exit, ExitInfo};
use crate::hypercall::{Hypercall, InterruptRequest, Outcome};
use crate::prim::*;
use crate::state::*;
#[cfg(verus_only)]
use crate::{env, exit, hypercall, invariant::inv_platform};

#[cfg(verus_keep_ghost)]
pub mod lock;
#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The IPI's delivery mode matters even for vector 2: a fixed IPI with that vector is not an NMI.
pub enum IpiKind {
    Fixed { vector: u8 },
    Nmi,
    Init,
    Sipi { vector: u8 },
}

/// A step of the system. Every input and every result is part of the step, so the step
/// relation is deterministic: a state and a step determine the next state.
pub enum Step {
    /// The root VP on `cpu` executes VMCALL, a hypercall, with an instruction `len` bytes long.
    Hypercall { cpu: CpuId, call: Hypercall, outcome: Outcome, len: nat },
    /// One APIC hold of a finalized AssertVirtualInterrupt, even when it only observes the VP.
    InterruptVisit {
        cpu: CpuId,
        request: InterruptRequest,
        vp: VpRef,
        take: Option<(nat, Receipt)>,
    },
    /// Its return to the root. The visits have already applied all receiver effects.
    InterruptReturn {
        cpu: CpuId,
        request: InterruptRequest,
        partition: PartitionId,
        outcome: Outcome,
        len: nat,
    },
    /// The VP that `cpu` runs takes a VM exit, which the VMCS reports with `info`.
    Exit { cpu: CpuId, exit: Exit, info: ExitInfo },
    /// hv injects a pending event into the VP that `cpu` runs.
    Inject { cpu: CpuId, event: Event },
    /// hv expires the timer of stage B VP `vp`, which leaves the VP's APIC as `apic`, its deadline
    /// as `deadline`, and its timer's count as `count`.
    Expire { vp: VpRef, apic: Apic, deadline: u64, count: Count },
    /// hv puts an event that it took back among the pending events of the VP that `cpu` runs, as
    /// the handling of that VP's exit displaces it, before the exit's step. At a stage B HLT, a due
    /// timer's `Expire` comes in between (hv-vp's `halt_exit`).
    Untake { cpu: CpuId, event: Event },
    /// The VP that `cpu` runs executes.
    Run { cpu: CpuId, regs: Regs },
    TlbFill { cpu: CpuId, gfn: Gfn },
    TlbEvict { cpu: CpuId, tlb_entry: TlbEntry },
    /// hv flushes a partition on `cpu` ahead of time.
    Flush { cpu: CpuId, partition: PartitionId },
    IotlbFill { domain: DomainId, gfn: Gfn },
    IotlbEvict { iotlb_entry: IotlbEntry },
    DeviceInterrupt { route: IrqRoute },
    PlatformNmi { cpu: CpuId },
    Ipi { cpu: CpuId, target: VpRef, kind: IpiKind, receipt: Receipt },
    PoolTake { partition: PartitionId, frame: Frame },
    PoolRelease { frame: Frame },
    /// hv gives a partition its next generation and has the CPUs running it flush.
    Invalidate { partition: PartitionId },
}

/// `step` takes the system from `pre` to `post`.
pub open spec fn next(pre: State, post: State, step: Step) -> bool {
    match step {
        Step::Hypercall { cpu, call, outcome, len } => hypercall::hypercall(
            pre,
            post,
            cpu,
            call,
            outcome,
            len,
        ),
        Step::InterruptVisit { cpu, request, vp, take } => request.visit(pre, post, cpu, vp, take),
        Step::InterruptReturn { cpu, request, partition, outcome, len } => {
            request.finish(pre, post, cpu, partition, outcome, len)
        },
        Step::Exit { cpu, exit, info } => exit::exit(pre, post, cpu, exit, info),
        Step::Inject { cpu, event } => exit::inject(pre, post, cpu, event),
        Step::Expire { vp, apic, deadline, count } => exit::expire(
            pre,
            post,
            vp,
            apic,
            deadline,
            count,
        ),
        Step::Untake { cpu, event } => exit::untake(pre, post, cpu, event),
        Step::Run { cpu, regs } => env::run(pre, post, cpu, regs),
        Step::TlbFill { cpu, gfn } => env::tlb_fill(pre, post, cpu, gfn),
        Step::TlbEvict { cpu, tlb_entry } => env::tlb_evict(pre, post, cpu, tlb_entry),
        Step::Flush { cpu, partition } => env::flush(pre, post, cpu, partition),
        Step::IotlbFill { domain, gfn } => env::iotlb_fill(pre, post, domain, gfn),
        Step::IotlbEvict { iotlb_entry } => env::iotlb_evict(pre, post, iotlb_entry),
        Step::DeviceInterrupt { route } => env::device_interrupt(pre, post, route),
        Step::PlatformNmi { cpu } => env::platform_nmi(pre, post, cpu),
        Step::Ipi { cpu, target, kind, receipt } => env::ipi(pre, post, cpu, target, kind, receipt),
        Step::PoolTake { partition, frame } => env::pool_take(pre, post, partition, frame),
        Step::PoolRelease { frame } => env::pool_release(pre, post, frame),
        Step::Invalidate { partition } => env::invalidate(pre, post, partition),
    }
}

/// `steps` take the system from `s` to `t`, one after the other.
pub open spec fn runs(s: State, steps: Seq<Step>, t: State) -> bool
    decreases steps.len(),
{
    if steps.len() == 0 {
        s == t
    } else {
        exists|mid: State| #[trigger] next(s, mid, steps[0]) && runs(mid, steps.drop_first(), t)
    }
}

/// Step `step` isn't one of the steps that the VP on CPU `cpu` takes: an exit, an injection, an
/// event put back, a run, or an IPI that it sends. The other CPUs' steps, the root's calls, and
/// the devices' and the platform's steps are, as the caches' and the pool's are on any CPU.
pub open spec fn elsewhere(step: Step, cpu: CpuId) -> bool {
    match step {
        Step::Exit { cpu: c, .. } => c != cpu,
        Step::Inject { cpu: c, .. } => c != cpu,
        Step::Untake { cpu: c, .. } => c != cpu,
        Step::Run { cpu: c, .. } => c != cpu,
        Step::Ipi { cpu: c, .. } => c != cpu,
        _ => true,
    }
}

/// Step `step` may come between two steps of the VP on CPU `cpu`: it's `elsewhere`, or an IPI, which
/// the VP may have sent itself. A stage B VP's ICR write sends one, and each receiver's delivery is a
/// step after the write's (`exit::apic_served`). `Step::Ipi` asks for no write, so this takes an IPI
/// that the VP never asked for, too: that hv sends what an ICR asks for, and nothing else, is hv-vp's
/// to prove (its `Directory::sent`).
pub open spec fn beside(step: Step, cpu: CpuId) -> bool {
    elsewhere(step, cpu) || step is Ipi
}

/// From `s` to `t`, CPU `cpu` keeps its mode, so it runs the same VP, and that VP changes only in
/// its registers and its pending events, as the steps `beside` it leave a child VP that waits in hv
/// (`proofs::elsewhere::lemma_runs_stay`): an IPI or an interrupt may reach it meanwhile.
pub open spec fn stays(s: State, t: State, cpu: CpuId) -> bool {
    let v = s.running(cpu);
    &&& t.cpus.contains_key(cpu) == s.cpus.contains_key(cpu)
    &&& t.cpus[cpu].mode == s.cpus[cpu].mode
    &&& t.vp(v) == Vp { regs: t.vp(v).regs, events: t.vp(v).events, ..s.vp(v) }
}

/// VP `v` of `s` waits for a remote flush of its own (`exit::flush`): its `fast_call` began one, which no
/// `FlushDone` ended yet.
pub open spec fn waits(s: State, v: VpRef) -> bool {
    s.partitions[v.partition].flushes.contains_key(v.index)
}

/// From `s` to `t`, the remote flush that the VP on CPU `cpu` waits for in `s`, if any, stays,
/// with its reps, and none begins, the VP's partition keeps its stage, a stage A VP keeps its registers,
/// and a stage B VP all but its vLAPIC's (`abi::apic::vlapic_names`), as the steps `beside` it leave the VP
/// (`proofs::elsewhere::lemma_runs_stay`): only the VP's own call begins its flush, and only its own
/// `FlushDone` ends it, the other VPs' entries only drop its targets (`exit::flush::fresh`), and only a
/// stage B VP's receipts and timer change its registers from elsewhere (`env::received`,
/// `exit::expired`), which write its vLAPIC's.
pub open spec fn keeps_wait(s: State, t: State, cpu: CpuId) -> bool {
    let v = s.running(cpu);
    let (a, b) = (s.partitions[v.partition].flushes, t.partitions[v.partition].flushes);
    &&& waits(t, v) == waits(s, v)
    &&& waits(s, v) ==> b[v.index].reps == a[v.index].reps
    &&& t.partitions[v.partition].apic == s.partitions[v.partition].apic
    &&& !s.partitions[v.partition].apic ==> t.vp(v).regs == s.vp(v).regs
    &&& s.partitions[v.partition].apic ==> t.vp(v).regs.remove_keys(vlapic_names()) == s.vp(
        v,
    ).regs.remove_keys(vlapic_names())
}

/// The states hv starts the root in (§4.2), on a platform that meets the boot preconditions:
/// closed lock bits, and SMT off unless enabled explicitly, with at most one thread per core among
/// the CPUs that run guests. The frame table holds only hv, root,
/// and reserved frames, with the frame of all ones, if any, reserved, and the ECAM pages of the
/// PCI functions that hv hides hv's. The only partition is the root, and the only domain is its
/// identity domain. The root is finalized and stage A, with the default properties, its address
/// space (`root_space`) without large pages, and one running VP per CPU, without run pages or
/// pending events. Its identity domain is the identity map, with DMA rights, over the same frames but the
/// frame of all ones (`root_domain`), and every device uses it. There are no routes, nothing is
/// cached or flushed yet, and every CPU runs its root VP.
pub open spec fn init(s: State) -> bool {
    &&& inv_platform(s)
    &&& forall|f: Frame| #[trigger]
        s.frames.contains_key(f) ==> s.frames[f] is Hv || s.frames[f] is Root
            || s.frames[f] is Reserved
    &&& s.platform.ones matches Some(o) ==> s.frames.contains_key(o) && s.frames[o] is Reserved
    &&& forall|f: Frame| #[trigger]
        hidden_pages(s.platform).contains(f) ==> s.frames.contains_key(f) && s.frames[f] is Hv
    &&& s.partitions.dom() == set![ROOT]
    &&& s.domains.dom() == set![ROOT_DOMAIN]
    &&& {
        let root = s.partitions[ROOT];
        &&& root.phase is Finalized
        &&& !root.apic
        &&& root.props == hypercall::partition::default_props()
        &&& root.aspace == root_space(s.frames, s.platform)
        &&& root.large.is_empty()
        &&& root.vps.dom() == s.cpus.dom()
        &&& forall|c: CpuId| #[trigger]
            root.vps.contains_key(c) ==> root.vps[c].run == (RunState::Running { cpu: c })
                && root.vps[c].events.is_empty() && root.vps[c].run_page.is_empty()
        &&& root.ept_gen <= s.last_gen
    }
    &&& s.domains[ROOT_DOMAIN].owner == ROOT
    &&& s.domains[ROOT_DOMAIN].map == root_domain(s.frames, s.platform)
    &&& forall|d: DeviceId| #[trigger] s.devices.contains_key(d) ==> s.devices[d] == ROOT_DOMAIN
    &&& s.routes.is_empty()
    &&& forall|c: CpuId| #[trigger]
        s.cpus.contains_key(c) ==> s.cpus[c] == (Cpu {
            mode: CpuMode::Root,
            flushed: Map::empty(),
            tlb: Set::empty(),
        })
    &&& s.iotlb.is_empty()
}

} // verus!
