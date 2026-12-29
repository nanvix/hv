// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An exit of a child's VP that hv forwards (`child::forwarded`) is a step of hv-spec's
//! (`exit::exit`), which returns the CPU to the root (T7, #3031): hv-spec allows it in the state
//! where the VP exits, and `super::exited` says what it leaves of the VP. `super::serving` has the exits
//! that hv serves itself.
//!
//! hv-spec allows some of these exits only for a reason. An MSR's needs that the partition's policy
//! doesn't cover it, a nested fault's that the VP's space doesn't allow the access, and a VMCALL's
//! that hv doesn't have to answer the call itself. hv's run asks its host for these (`grounds`;
//! docs/composition.md has a row for each): the answers are the host's word. The run's log has the
//! MSR's and the VMCALL's, by which `super::follows::told` proves that the run goes by them (#3292);
//! a nested fault's are a premise of the run's refinement (`super::follows::spec::Leg::given`). hv-virt's
//! `lemma_route` gives the step from them.

use vstd::prelude::*;

use hv_spec::abi::for_vmm;
use hv_spec::exit::{
    ApicResult, Exit, ExitInfo as Report, Halt, Observed, exit, keeps_page, refused, to_root,
};
use hv_spec::hypercall::child_code;
use hv_spec::prim::{CpuId, ROOT};
use hv_spec::state::State;
use hv_virt::exit::proofs::lemma_route;
use hv_virt::exit::spec::model_exit;
use hv_virt::exit::{Disposition, Exit as HvExit, route};
use hv_virt::guest::spec::Guest;
use hv_virt::nested::spec::perms;

use crate::child::{forwarded, routed};
use crate::switch::spec::apic_msr;

verus! {

/// State `s`, in which CPU `cpu` runs a child's VP, has the grounds on which hv forwards the VP's exit
/// `e`, as the host told the run:
/// - an access to an MSR: the partition's policy doesn't cover it (`Host::covered`). That the VP's vLAPIC
///   doesn't take it is the run's own word (`child::routed`);
/// - a nested fault: the VP's space doesn't allow the access (`Host::spurious`), or the processor
///   refuses the address;
/// - a VMCALL: hv doesn't keep the partition's hypercall page, or it's a call that the TLFS doesn't
///   refuse and that the partition's hypercall policy doesn't list (`Host::covered`,
///   `Host::page_read`, `Host::fast_call`).
///
/// hv-spec asks nothing of the others.
pub open spec fn grounds(s: State, cpu: CpuId, e: HvExit) -> bool {
    let v = s.running(cpu);
    let (part, space) = (s.partitions[v.partition], s.aspace(v.partition));
    match e {
        HvExit::Msr { msr, .. } => !part.policy.msrs.contains(msr as nat),
        HvExit::NestedFault { gpa, access, reserved, .. } => {
            let gfn = (gpa / 4096) as nat;
            reserved || !(space.contains_key(gfn) && perms(access).within(space[gfn].perms))
        },
        HvExit::Hypercall => keeps_page(part) ==> {
            &&& !refused(s.vp(v).regs, part.hypercall_page)
            &&& !part.hypercall_policy.contains(child_code(s.vp(v).regs))
        },
        _ => true,
    }
}

/// hv-virt's `model_exit` gives hv-spec's exit `x` for exit `e` of a child's VP, a stage B VP's if
/// `apic`, for some of its other arguments, which say what the host, the VP's vLAPIC, and the CPU
/// answered.
pub open spec fn is_exit(apic: bool, e: HvExit, x: Exit) -> bool {
    exists|
        g: Guest,
        covered: bool,
        vmm_window: bool,
        insn: Seq<u8>,
        refused: bool,
        halt: Option<Halt>,
        result: ApicResult,
        tsc: nat,
        o: Observed,
    | #[trigger]
        model_exit(e, g, false, covered, vmm_window, apic, insn, refused, halt, result, tsc, o)
            == Some(x)
}

/// hv's return of CPU `cpu` to the root after an exit `e` of a child's VP that `route` sends there and
/// that hv forwards, with any report `m`, is hv-spec's step for its exit `x` of it, from a state `s`
/// that has the grounds for it. `x` is none that `exit::to_root` completes or shuts the VP down for,
/// and a yield only for an entry that the backend held back. It's one for the VMM (`abi::for_vmm`), but
/// for that yield, and for a physical interrupt, which is the CPU's.
pub proof fn lemma_forwarded(s: State, cpu: CpuId, e: HvExit, m: Report) -> (x: Exit)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        !s.partitions[ROOT].apic,
        forwarded(Disposition::ToRoot, e),
        routed(s.partitions[s.running(cpu).partition].apic, Disposition::ToRoot, e),
        grounds(s, cpu, e),
    ensures
        exit(s, to_root(s, cpu, x, m), cpu, x, m),
        is_exit(s.partitions[s.running(cpu).partition].apic, e, x),
        !(x is Hlt || x is TripleFault),
        x is Yield ==> e is Gated,
        for_vmm(x) == !(e is ExternalInterrupt || e is Gated),
{
    reveal(routed);
    let apic = s.partitions[s.running(cpu).partition].apic;
    let (covered, vmm_window, refused) = choose|covered: bool, vmm_window: bool, refused: bool|
        {
            &&& Disposition::ToRoot == #[trigger] route(
                e,
                false,
                covered,
                vmm_window,
                refused,
                apic,
            )
            &&& apic && (e matches HvExit::Msr { msr, .. } && apic_msr(msr)) ==> covered
        };
    let (g, result, o) = (arbitrary(), arbitrary(), arbitrary());
    let insn = Seq::empty();
    lemma_route(s, cpu, e, g, covered, vmm_window, apic, insn, refused, None, result, 0, o, m);
    model_exit(e, g, false, covered, vmm_window, apic, insn, refused, None, result, 0, o)->Some_0
}

} // verus!
