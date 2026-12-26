// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What DispatchVp gives the root for a child's run that ended (T7, #3031): RAX has the call's success,
//! and RDX the outcome of the run's stop (`child::Stop::outcome`), past the VMCALL (`returned`). hv's
//! glue writes them (docs/TRUSTED.md). hv-spec's return gives the root VP the same registers:
//! - `exit::to_root`, for an exit that hv forwards (`lemma_forwarded_returned`), and for a stage A VP's
//!   HLT, a shutdown, and hv's own return (`lemma_told`, `lemma_to_root`);
//! - `exit::apic_served`, for a stage B VP's EOI that its vLAPIC broadcasts (`lemma_eoi_returned`);
//! - `exit::after_halt`, for a stage B VP's HLT, as hv decided it (`lemma_halt_returned`);
//! - `hypercall::vp::halt_now`, for a stage B VP that the dispatch finds asleep, and that hv doesn't wake
//!   (`lemma_asleep_returned`).
//!
//! They differ where hv refuses the VP's entry (`child::Stop::Invalid`): the root reads an exit, with a
//! message, and hv-spec takes it for hv's own return, `Exit::Yield` (#3031).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_abi_verus::vp::dispatch_outcome;
use hv_spec::abi::{for_vmm, past_vmcall, reg, result_value};
use hv_spec::exit::{
    ApicAccess, ApicResult, Exit, ExitInfo as Report, after_halt, apic_served, dispatch_return,
    eoi_broadcast, exit, halted_return, to_root,
};
use hv_spec::hypercall::Status;
use hv_spec::hypercall::vp::halt_now;
use hv_spec::prim::{CpuId, ROOT, Regs, VpRef};
use hv_spec::state::State;
use hv_virt::exit::{Disposition, ExitInfo};

use crate::apic::halt::Halt;
use crate::child::{Stop, fatal, forwarded, handed, routed, spec_stop_of};
use crate::switch::forwarded::{grounds, is_exit, lemma_forwarded};
use crate::switch::halt::model_halt;

verus! {

/// The root VP's registers `root` once its DispatchVp, a VMCALL of `len` bytes, returned for a run that
/// ended for `stop`: RAX has the call's success, and RDX the stop's outcome.
pub open spec fn returned(root: Regs, stop: Stop, len: nat) -> Regs
    recommends
        stop.outcome() is Some,
{
    past_vmcall(root, len).insert(reg(name::RAX), result_value(Status::Success, 0) as int).insert(
        reg(name::RDX),
        stop.outcome()->Some_0.0 as int,
    )
}

/// The root VP on CPU `cpu` has in state `t`, to which hv-spec's return of the CPU leads from `s`, the
/// registers that DispatchVp gives it for `stop` (`returned`), past the VMCALL that the CPU kept.
pub open spec fn root_returned(s: State, t: State, cpu: CpuId, stop: Stop) -> bool {
    let r = VpRef { partition: ROOT, index: cpu };
    t.vp(r).regs == returned(s.vp(r).regs, stop, s.cpus[cpu].mode->vmcall_len)
}

/// hv-spec's exit `x`, which returns the CPU to the root, tells it what hv does for `stop`: an exit
/// for the VMM (`abi::for_vmm`), or hv's own return.
pub open spec fn told(stop: Stop, x: Exit) -> bool {
    stop.outcome() == Some(
        if for_vmm(x) {
            dispatch_outcome::EXIT
        } else {
            dispatch_outcome::INTERRUPTED
        },
    )
}

/// hv-spec's return of CPU `cpu` to the root for exit `x` of a child's VP gives the root VP what hv does
/// for `stop`, if `x` tells the root so (`told`).
pub proof fn lemma_to_root(s: State, cpu: CpuId, x: Exit, m: Report, stop: Stop)
    requires
        s.running(cpu).partition != ROOT,
        told(stop, x),
    ensures
        root_returned(s, to_root(s, cpu, x, m), cpu, stop),
{
    reveal(dispatch_return);
}

/// A shutdown of the VP tells the root what hv-spec's triple fault does, a stage A VP's HLT what
/// `Exit::Hlt` does, and hv's own return what `Exit::Yield` does.
pub proof fn lemma_told(hlt: ExitInfo)
    ensures
        told(Stop::Shutdown, Exit::TripleFault),
        told(Stop::Exit(hlt), Exit::Hlt),
        told(Stop::Interrupted, Exit::Yield),
{
}

/// An exit that hv forwards, `info`, and for which the run ends for the exit's own reason, `stop`
/// (`child::handed`), is hv-spec's step for its exit `x` (`lemma_forwarded`), and it gives the root VP
/// what hv does for `stop`. Out of it are the exits that stop the machine, and an entry that the backend
/// held back, which isn't an exit to handle (`Exit::entered`).
pub proof fn lemma_forwarded_returned(
    s: State,
    cpu: CpuId,
    info: ExitInfo,
    m: Report,
    stop: Stop,
) -> (x: Exit)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        !s.partitions[ROOT].apic,
        forwarded(Disposition::ToRoot, info.exit),
        routed(s.partitions[s.running(cpu).partition].apic, Disposition::ToRoot, info.exit),
        grounds(s, cpu, info.exit),
        info.exit.entered(),
        handed(info, stop),
        !fatal(info.exit, stop),
    ensures
        exit(s, to_root(s, cpu, x, m), cpu, x, m),
        is_exit(s.partitions[s.running(cpu).partition].apic, info.exit, x),
        root_returned(s, to_root(s, cpu, x, m), cpu, stop),
{
    let x = lemma_forwarded(s, cpu, info.exit, m);
    lemma_to_root(s, cpu, x, m, stop);
    x
}

/// A stage B VP's access to its vLAPIC, hv-spec's exit `x`, that broadcasts the EOI of a vector gives the
/// root VP what hv does for the stop that such an access calls for (`child::after_access`).
pub proof fn lemma_eoi_returned(
    s: State,
    cpu: CpuId,
    op: ApicAccess,
    result: ApicResult,
    tsc: nat,
    m: Report,
    vector: u8,
)
    requires
        s.running(cpu).partition != ROOT,
        eoi_broadcast(result),
    ensures
        ({
            let x = Exit::Apic { op, result, tsc };
            let t = apic_served(s, cpu, x, op, result, m);
            root_returned(s, t, cpu, Stop::ApicEoi { vector })
        }),
{
    reveal(dispatch_return);
}

/// A stage B VP's HLT on which hv decided as `d` says, and that ends the run for `stop`
/// (`child::stop_of`), gives the root VP what hv does for that stop.
pub proof fn lemma_halt_returned(s: State, cpu: CpuId, d: Halt, m: Report, stop: Stop)
    requires
        s.running(cpu).partition != ROOT,
        spec_stop_of(d) == Some(stop),
    ensures
        root_returned(s, after_halt(s, cpu, model_halt(d), m), cpu, stop),
{
    reveal(dispatch_return);
    reveal(halted_return);
}

/// A DispatchVp of a stage B VP `v` that stays asleep, on which hv decided as `d` says before it ran
/// anything (`child::stop_of`), gives the root VP what hv does for that stop.
pub proof fn lemma_asleep_returned(s: State, cpu: CpuId, v: VpRef, d: Halt, len: nat, stop: Stop)
    requires
        v.partition != ROOT,
        spec_stop_of(d) == Some(stop),
    ensures
        ({
            let r = VpRef { partition: ROOT, index: cpu };
            halt_now(s, cpu, v, model_halt(d), len).vp(r).regs == returned(s.vp(r).regs, stop, len)
        }),
{
    reveal(halted_return);
}

} // verus!
