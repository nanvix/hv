// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An exit of a child's VP that hv serves itself (`child::Served`) is a step of hv-spec's
//! (`exit::exit`), after which the VP runs on (T7, #3031): hv-spec allows it in the state where the VP
//! exits, and `super::answered` and `super::effected` say what it leaves of the VP. `super::forwarded`
//! has the exits that hv forwards.
//!
//! As for those, hv-spec allows some of these exits only for a reason, which hv's run asks its host for
//! (`grounds`). The answer is the host's word, and the run's log has it, by which `super::follows::told`
//! proves that the run goes by it (#3292). For
//! a call that hv serves, hv-spec also wants the VP to wait for no flush already, which is the run's code
//! alone (`unwaiting`, #2820). hv-virt's `lemma_route` gives the step for the exits that hv-spec's
//! `exit::handled` takes (`lemma_handled`). The ones that hv answers have a step of their own
//! (`lemma_answered`): CPUID, a synthetic MSR, and a call that hv fails. A call that flushes takes more
//! than one step, since hv waits for its targets (`flushes`), which no lemma here gives (#2820).

use vstd::prelude::*;

use hv_abi_verus::policy::{HYPERCALL_PAGE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL};
use hv_spec::exit::flush::{child_call, fast_call};
use hv_spec::exit::time::{time_access, time_exit};
use hv_spec::exit::{
    ApicResult, Exit, ExitInfo as Report, Observed, cpuid_result, cpuid_return, exit, handled,
    keeps_page, page_access, page_exit, refused,
};
use hv_spec::hypercall::child_code;
use hv_spec::hypercall::fast_path::page_msrs;
use hv_spec::prim::{CpuId, ROOT, VpRef};
use hv_spec::state::{State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::exit::proofs::lemma_route;
use hv_virt::exit::spec::model_exit;
use hv_virt::exit::{Disposition, Exit as HvExit, route};
use hv_virt::guest::Reg;

use crate::child::spec::synthetic_msr;
use crate::child::{Served, routed, serves_itself};
use crate::root::spec::edx_eax;
use crate::switch::answered::{answered_as, read_as, read_some};
use crate::switch::effected::{self, modeled};
use crate::switch::spec::apic_msr;
use crate::vps::regs::spec::{area, xmm_bits};

verus! {

/// State `s`, in which CPU `cpu` runs a child's VP, has the grounds on which hv serves the VP's exit
/// itself, as `x` says, and as the host told the run:
/// - an access to an MSR: the partition's policy covers it (`Host::covered`), and what hv read of the
///   host to answer a synthetic MSR is the model's, at some time of the host's TSC
///   (`answered::read_some`);
/// - a VMCALL: hv keeps the partition's hypercall page, and refuses a call that the TLFS refuses
///   (`Host::covered`, `Host::page_read`). Any other that it serves is one that the partition's
///   hypercall policy lists (`Host::fast_call`), and hv read the XMMs that the CPU holds of the VP for
///   it (`Host::xmm`).
///
/// hv-spec asks nothing of the others.
pub open spec fn grounds<B: ControlBlock>(s: State, cpu: CpuId, x: Served<B>) -> bool {
    let v = s.running(cpu);
    let (part, regs) = (s.partitions[v.partition], s.vp(v).regs);
    let ran = x.exited.ran;
    match x.exited.info.exit {
        HvExit::Msr { msr, write } => {
            &&& part.policy.msrs.contains(msr as nat)
            &&& synthetic_msr(msr) ==> read_some(
                s,
                v,
                msr,
                write,
                edx_eax(ran.block.guest()),
                x.read,
            )
        },
        HvExit::Hypercall => keeps_page(part) && match x.calls {
            None => refused(regs, part.hypercall_page),
            Some(r) => {
                &&& !refused(regs, part.hypercall_page)
                &&& part.hypercall_policy.contains(child_code(regs))
                &&& forall|k: int| 0 <= k < 6 ==> #[trigger] r.xmm[k] == xmm_bits(area(ran), k)
            },
        },
        _ => true,
    }
}

/// What hv read of the host to serve the exit that `x` says, in state `s`, in which CPU `cpu` runs a
/// child's VP, is the model's, on the word of hv's DispatchVp glue: for a synthetic MSR, at some time
/// of the host's TSC (`answered::read_some`), and for a call that hv serves, the XMMs that the CPU
/// holds of the VP (`Host::xmm`). With the host's answers that the run logs, it gives `grounds`
/// (`follows::told::lemma_serving_grounds`).
pub open spec fn values<B: ControlBlock>(s: State, cpu: CpuId, x: Served<B>) -> bool {
    let v = s.running(cpu);
    let ran = x.exited.ran;
    match x.exited.info.exit {
        HvExit::Msr { msr, write } => synthetic_msr(msr) ==> read_some(
            s,
            v,
            msr,
            write,
            edx_eax(ran.block.guest()),
            x.read,
        ),
        HvExit::Hypercall => x.calls matches Some(r) ==> forall|k: int|
            0 <= k < 6 ==> #[trigger] r.xmm[k] == xmm_bits(area(ran), k),
        _ => true,
    }
}

/// hv answers the exit that `x` says with an hv-spec step of its own (`child::answers`): CPUID, an
/// access to a synthetic MSR, or a call that it serves.
pub open spec fn answers<B: ControlBlock>(x: Served<B>) -> bool {
    match x.exited.info.exit {
        HvExit::Cpuid => true,
        HvExit::Msr { msr, .. } => synthetic_msr(msr),
        HvExit::Hypercall => x.calls is Some,
        _ => false,
    }
}

/// The exit that `x` says is a call of VP `v` of state `s` that flushes its targets' cached
/// translations, for which hv waits before it returns.
pub open spec fn flushes<B: ControlBlock>(s: State, v: VpRef, x: Served<B>) -> bool {
    &&& x.exited.info.exit is Hypercall && x.calls is Some
    &&& child_call(s.vp(v).regs, x.read.input) is Flush
}

/// VP `v` of state `s` waits for no flush already, if its exit, which `x` says, is a call that hv
/// serves. hv ends each flush before the VP runs on: that's the run's code, and not the host's word
/// (#2820).
pub open spec fn unwaiting<B: ControlBlock>(s: State, v: VpRef, x: Served<B>) -> bool {
    x.exited.info.exit is Hypercall && x.calls is Some
        ==> !s.partitions[v.partition].flushes.contains_key(v.index)
}

/// The hypercall page's MSRs are the two that hv answers.
proof fn lemma_page_msrs(msr: nat)
    requires
        page_msrs().contains(msr),
    ensures
        msr == MSR_GUEST_OS_ID as nat || msr == MSR_HYPERCALL as nat,
{
    let page = HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat);
    page.to_set_ensures();
    assert(page.len() == 2 && page[0] == MSR_GUEST_OS_ID as nat && page[1] == MSR_HYPERCALL as nat);
}

/// hv-spec's step for an exit that hv handles itself and doesn't answer, `x`, with any report `m`, is
/// `exit::handled` for its exit of it, the one returned, from a state `s` that has the grounds for it.
pub proof fn lemma_handled<B: ControlBlock>(s: State, cpu: CpuId, x: Served<B>, m: Report) -> (y:
    Exit)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        !s.partitions[ROOT].apic,
        s.partitions[s.running(cpu).partition].apic == x.exited.ran.apic,
        serves_itself(x.exited.ran.apic, Disposition::Handle, x.exited.info.exit),
        routed(x.exited.ran.apic, Disposition::Handle, x.exited.info.exit),
        grounds(s, cpu, x),
        !(x.exited.info.exit is Exception),
        !answers(x),
    ensures
        exit(s, handled(s, s.running(cpu), y, m), cpu, y, m),
        modeled(x.exited.info, x.calls, x.exited.ran.apic, y),
{
    reveal(routed);
    let (e, apic, v) = (x.exited.info.exit, x.exited.ran.apic, s.running(cpu));
    let (covered, vmm_window, sent) = choose|covered: bool, vmm_window: bool, sent: bool|
        {
            &&& Disposition::Handle == #[trigger] route(e, false, covered, vmm_window, sent, apic)
            &&& apic && (e matches HvExit::Msr { msr, .. } && apic_msr(msr)) ==> covered
        };
    let o = Observed { taken: false, read: 0, input: 0, smi: None };
    let (g, result) = (arbitrary(), arbitrary());
    let insn = Seq::empty();
    let y = model_exit(
        e,
        g,
        false,
        covered,
        vmm_window,
        apic,
        insn,
        sent,
        None,
        result,
        0,
        o,
    )->Some_0;
    if !(e is Hypercall) {
        lemma_route(s, cpu, e, g, covered, vmm_window, apic, insn, sent, None, result, 0, o, m);
        if let HvExit::Msr { msr, .. } = e {
            if page_msrs().contains(msr as nat) {
                lemma_page_msrs(msr as nat);
            }
        }
    }
    assert(effected::routed(e, apic, y, g, covered, vmm_window, insn, sent, None, result, 0));
    y
}

/// hv-spec has a step of its own for an exit that hv answers, `x`, with any report `m`, from a state
/// `s` that has the grounds for it, and where the VP waits for no flush already, but for a call that
/// flushes (`flushes`). It's the exit returned, which hv answered as the model does
/// (`answered::answered_as`), and it leads to the state returned.
pub proof fn lemma_answered<B: ControlBlock>(s: State, cpu: CpuId, x: Served<B>, m: Report) -> (r: (
    Exit,
    State,
))
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        s.partitions[s.running(cpu).partition].apic == x.exited.ran.apic,
        serves_itself(x.exited.ran.apic, Disposition::Handle, x.exited.info.exit),
        grounds(s, cpu, x),
        answers(x),
        unwaiting(s, s.running(cpu), x),
        !flushes(s, s.running(cpu), x),
    ensures
        exit(s, r.1, cpu, r.0, m),
        r.0 is Cpuid || r.0 is Msr || r.0 is FastCall,
        r.0 matches Exit::FastCall { input } ==> child_call(
            s.vp(s.running(cpu)).regs,
            input,
        ) is Failed,
        answered_as(s, s.running(cpu), r.0, x.exited, x.calls, x.read),
{
    let v = s.running(cpu);
    let g = x.exited.ran.block.guest();
    match x.exited.info.exit {
        HvExit::Msr { msr, write } => {
            let value = edx_eax(g);
            let tsc = choose|tsc: nat| #[trigger] read_as(s, v, msr, write, tsc, value, x.read);
            let y = Exit::Msr { msr: msr as nat, write, tsc };
            let t = if page_exit(v, y) {
                page_access(s, v, msr as nat, write, m)
            } else if time_exit(v, y) {
                time_access(s, v, msr as nat, write, tsc, m)
            } else {
                handled(s, v, y, m)
            };
            (y, t)
        },
        HvExit::Hypercall => {
            let input = x.read.input;
            let y = Exit::FastCall { input };
            (y, fast_call(s, v, child_call(s.vp(v).regs, input), m))
        },
        _ => {
            let leaf = (g.reg(Reg::Gpr(0)) & 0xffff_ffff) as nat;
            let subleaf = (g.reg(Reg::Gpr(1)) & 0xffff_ffff) as nat;
            let regs = cpuid_return(s.vp(v).regs, cpuid_result(s, v, leaf, subleaf), m);
            (Exit::Cpuid { leaf, subleaf }, s.with_vp(v, Vp { regs, ..s.vp(v) }))
        },
    }
}

} // verus!
