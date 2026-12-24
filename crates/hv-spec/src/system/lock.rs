// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's partition-table lock guards of the model's state, and which steps can change it. No
//! theorem's statement reads this. T4's induction needs it (docs/composition.md, "T4 for the caches
//! that the CPUs really hold"): while one CPU holds the lock for a call, the others go on. They
//! enter children's VPs, run them, and take their exits. None of that changes what the lock guards
//! (`proofs`), so the holder's view of the partitions stays right.
use vstd::prelude::*;

use hv_abi_verus::policy::MSR_REFERENCE_TSC;

use super::{Step, next};
use crate::env;
use crate::exit::Exit;
use crate::hypercall::fast_path::page_msrs;
use crate::hypercall::partition::in_setup;
use crate::hypercall::{Call, Hypercall, Status};
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// Call `call`, if it succeeds in `s`, can change what the lock guards. The calls that only read
/// don't, nor does DispatchVp. An interrupt that the VMM asserts changes only a VP's registers and
/// pending events, which the lock guards only while the VP's partition is in setup.
pub open spec fn call_needs_lock(s: State, call: Call) -> bool {
    match call {
        Call::GetProperty { .. }
        | Call::GetVpState { .. }
        | Call::GetSupportedCpuid { .. }
        | Call::TranslateGva { .. }
        | Call::LogRead { .. }
        | Call::Stats { .. }
        | Call::DispatchVp { .. } => false,
        Call::AssertInterrupt { vp, .. } => in_setup(s, vp.partition),
        Call::AssertVirtualInterrupt { partition, .. } => in_setup(s, partition),
        _ => true,
    }
}

/// Step `step` from `s` can change what the lock guards (`guarded_alike`), so hv takes it only
/// while it holds the lock:
/// - a call of the root's that succeeds, if it can (`call_needs_lock`), and a rep call that
///   completes a rep other than a query;
/// - a child's write of its hypercall page's or its reference TSC page's MSRs, where hv handles it;
/// - an event for a VP of a child in setup, which no dispatch runs;
/// - a move of a pool frame, and an invalidation, which the calls and the root's MTRR writes make.
///
/// hv takes other steps under the lock as well, such as the calls that only read, and the visits of
/// a finalized AssertVirtualInterrupt. They don't need it.
pub open spec fn needs_lock(s: State, step: Step) -> bool {
    match step {
        Step::Hypercall { call, outcome, .. } => match call {
            Hypercall::Simple { call } => outcome.status == Some(Status::Success)
                && call_needs_lock(s, call),
            Hypercall::Rep { reps, start } => exists|i: int|
                start <= i < outcome.reps && !(#[trigger] reps[i] is QueryGpa),
            Hypercall::Malformed { .. } => false,
        },
        Step::Exit { cpu, exit, .. } => match exit {
            Exit::Msr { msr, write, .. } => write && s.running(cpu).partition != ROOT && (
            page_msrs().contains(msr) || msr == MSR_REFERENCE_TSC as nat),
            _ => false,
        },
        Step::Expire { vp, .. } => in_setup(s, vp.partition),
        Step::DeviceInterrupt { route } => in_setup(s, route.target.partition),
        Step::PoolTake { .. } | Step::PoolRelease { .. } | Step::Invalidate { .. } => true,
        _ => false,
    }
}

/// `steps` take the system from `s` to `t`, one after the other, and none of them needs the lock.
/// The CPUs that don't hold it, the devices, and the hardware take such a run while another CPU
/// does.
pub open spec fn runs_unlocked(s: State, steps: Seq<Step>, t: State) -> bool
    decreases steps.len(),
{
    if steps.len() == 0 {
        s == t
    } else {
        exists|mid: State| #[trigger]
            next(s, mid, steps[0]) && !needs_lock(s, steps[0]) && runs_unlocked(
                mid,
                steps.drop_first(),
                t,
            )
    }
}

/// VPs `x` and `y` are alike in what the lock guards of a VP: its CPUID table and its run page. A
/// dispatch or an interrupt can change its run state, registers, activity, events, and window
/// request.
pub open spec fn vp_alike(x: Vp, y: Vp) -> bool {
    y == Vp {
        run: y.run,
        regs: y.regs,
        activity: y.activity,
        events: y.events,
        window: y.window,
        ..x
    }
}

/// `a` and `b`, as partition `p`, are alike in what the lock guards of a partition: everything but
/// what `vp_alike` leaves out of its VPs, the VPs that a remote flush marked, and the flushes that
/// wait. A child in setup is the same in both, since no dispatch runs its VPs.
pub open spec fn partition_alike(p: PartitionId, a: Partition, b: Partition) -> bool {
    &&& b == Partition { vps: b.vps, stale: b.stale, flushes: b.flushes, ..a }
    &&& b.vps.dom() == a.vps.dom()
    &&& forall|i: VpIndex|
        #![trigger b.vps[i]]
        b.vps.contains_key(i) ==> vp_alike(a.vps[i], b.vps[i])
    &&& p != ROOT && a.phase is Setup ==> b == a
}

/// `s` and `t` are alike in what the lock guards: everything but the CPUs, the IOTLBs, and what
/// `partition_alike` leaves out. So `t` can be `s` after any run of steps that don't need the lock
/// (`proofs::lemma_runs_alike`).
pub open spec fn guarded_alike(s: State, t: State) -> bool {
    &&& t == State { partitions: t.partitions, cpus: t.cpus, iotlb: t.iotlb, ..s }
    &&& t.cpus.dom() == s.cpus.dom()
    &&& t.partitions.dom() == s.partitions.dom()
    &&& forall|p: PartitionId| #[trigger]
        s.partitions.contains_key(p) ==> partition_alike(p, s.partitions[p], t.partitions[p])
}

/// Every partition of `s` has the same pages' MSRs in `t`: its hypercall page's and its reference
/// TSC page's.
pub open spec fn pages_kept(s: State, t: State) -> bool {
    forall|p: PartitionId| #[trigger]
        s.partitions.contains_key(p) ==> t.partitions[p].hypercall_page
            == s.partitions[p].hypercall_page
}

/// `actual` is `view` once the other CPUs have run while CPU `cpu` holds the lock: T7's
/// `env::runs_settle`, with every child's pages' MSRs as they were. T7 itself would let a running
/// VP write them meanwhile (`env::vps_run`), which hv does only under the lock (`needs_lock`). So
/// the contracts of a call that holds the lock say this instead.
pub open spec fn runs_settle(view: State, actual: State, cpu: CpuId) -> bool {
    env::runs_settle(view, actual, cpu) && pages_kept(view, actual)
}

/// T7's `env::runs_lag` for a call that holds the lock, as `runs_settle` is its `env::runs_settle`.
pub open spec fn runs_lag(view: State, actual: State, cpu: CpuId) -> bool {
    env::runs_lag(view, actual, cpu) && pages_kept(view, actual)
}

} // verus!
