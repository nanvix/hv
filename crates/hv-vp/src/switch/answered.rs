// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that answers an exit itself with the registers of an hv-spec step of its own, as
//! `child::Exited::answered` says, leaves the record with the registers that the step gives (T7,
//! #2774): the premise of `own::lemma_answered_a` and `lemma_answered_b`, and of
//! `flushed::lemma_flushed_a` and `lemma_flushed_b`. The VP runs to the exit with the registers of
//! the record that the exit left (`Exited::at`), as for the exits that hv forwards
//! (`super::exited`), its view's in stage A and its model's in stage B. From there:
//! - CPUID's results are hv-spec's `cpuid_result` (`cpuid::lemma_cpuid_return`);
//! - an RDMSR of a synthetic MSR reads EDX:EAX's value (`synthetic::lemma_msr_read`), and a WRMSR
//!   completes or is refused with #GP(0) (`lemma_msr_written`, `lemma_msr_refused`);
//! - a call that fails returns at once (`fast::lemma_fast_return`), and a flush returns its reps
//!   with success once its `FlushDone` comes (`lemma_flush_regs`).
//!
//! These rest on narrower premises, which hv's handlers don't state of the model (`answered_as`,
//! `child_guest`): that hv's exit is the model's, that the value an RDMSR reads and the WRMSRs that
//! hv refuses are the model's, that the call that hv decodes, for an input that it returned from,
//! is hv-spec's `child_call` of the VP's registers, that a child's IA32_DEBUGCTL is 0 and that hv
//! owns no CR0.PE. The steps while hv waits for a flush's targets keep its reps, and a stage A
//! caller's registers (`hv_spec::system::keeps_wait`); a stage B flush adds that the caller's
//! registers at the wait's end are the record's as the exit left it, which receipts may change
//! (`lemma_flush_regs`).

use vstd::prelude::*;

use hv_abi_verus::hypercall::status;
use hv_abi_verus::policy::{
    HYPERCALL_PAGE_MSRS, MSR_GUEST_OS_ID, MSR_HYPERCALL, MSR_REFERENCE_TSC,
};
use hv_spec::abi::child;
use hv_spec::exit::flush::{ChildCall, child_call};
use hv_spec::exit::time::{time_exit, time_value, tsc_page_write_valid};
use hv_spec::exit::wrmsr_value;
use hv_spec::exit::{Exit, ExitInfo as Report, cpuid_result, exit, page_exit, page_write_valid};
use hv_spec::hypercall::fast_path::page_msrs;
use hv_spec::prim::{CpuId, ROOT, VpRef};
use hv_spec::state::{Event, State};
use hv_spec::system::Step;
use hv_virt::block::ControlBlock;
use hv_virt::exit::Exit as HvExit;
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;

use crate::apic::history::LocalView;
use crate::child::call::CallRegs;
use crate::child::call::flush::Call;
use crate::child::call::spec::{model, models, returns};
use crate::child::spec::{call_answered, cpuid_answered, msr_answered, synthetic_msr};
use crate::child::{Exited, refused};
use crate::exits::cpuid::child_cpuid;
use crate::record::Record;
use crate::root::spec::{completed, edx_eax, with_edx_eax};
use crate::switch::cpuid::{lemma_child_cpuid, lemma_cpuid_return, lemma_dynamic_kept};
use crate::switch::exited::{lemma_held_saved, reports};
use crate::switch::fast::lemma_fast_return;
use crate::switch::flushed::{flush_run, lemma_flush_events};
use crate::switch::synthetic::{lemma_msr_read, lemma_msr_refused, lemma_msr_written};
use crate::vps::regs::spec::held;

verus! {

/// The guest of a child's record `rec`, as hv keeps it (`record::spec::determined`): its
/// IA32_DEBUGCTL is 0, and hv owns no CR0.PE.
pub open spec fn child_guest<B: ControlBlock>(rec: Record<B>) -> bool {
    &&& rec.block.guest().reg(Reg::DebugCtl) == 0
    &&& rec.block.guest().cr0_owned.mask & 1 == 0
}

/// The status and reps that hv-spec's call `call` returns: a flush's reps with success, or a
/// failed call's status and reps.
pub open spec fn call_return(call: ChildCall) -> (nat, nat) {
    match call {
        ChildCall::Flush { reps, .. } => (status::SUCCESS.0 as nat, reps),
        ChildCall::Failed { status: st, reps } => (st, reps),
    }
}

/// hv returned from the call that it served with registers `r`, as `exited` says
/// (`child::spec::call_returned`), for an input from which it decodes hv-spec's call `call`: the
/// input that hv read is one, though `call_returned` doesn't name it.
pub open spec fn returned_as<B: ControlBlock>(
    exited: Exited<B>,
    r: CallRegs,
    call: ChildCall,
) -> bool {
    let (ran, rec, len) = (exited.ran.block, exited.rec.block, exited.info.insn_len);
    exists|c: Call, input: Option<Seq<u8>>, mid: B|
        #![trigger models(c, child::call(model(r), input)), call_answered(ran, mid, rec, returns(c).0, returns(c).1, len)]
        {
            &&& models(c, child::call(model(r), input))
            &&& call_answered(ran, mid, rec, returns(c).0, returns(c).1, len)
            &&& child::call(model(r), input) == call
        }
}

/// The model's exit `x` of child VP `v` in `s` is the one that hv answered, as `exited` says, with
/// the call registers `served`, and hv's answer is the one that the model's step takes: CPUID's
/// leaf and subleaf are EAX and ECX; an RDMSR of a synthetic MSR reads the model's value into
/// EDX:EAX, and hv refuses exactly the WRMSRs that the model refuses; and the call that hv decoded
/// from the input that it read is hv-spec's `child_call` of the VP's registers and the model's
/// input.
pub open spec fn answered_as<B: ControlBlock>(
    s: State,
    v: VpRef,
    x: Exit,
    exited: Exited<B>,
    served: Option<CallRegs>,
) -> bool {
    let (g, regs) = (exited.ran.block.guest(), s.vp(v).regs);
    let part = s.partitions[v.partition];
    let (page, value) = (part.hypercall_page, wrmsr_value(regs));
    match (exited.info.exit, x) {
        (HvExit::Cpuid, Exit::Cpuid { leaf, subleaf }) => {
            &&& leaf == (g.reg(Reg::Gpr(0)) & 0xffff_ffff) as nat
            &&& subleaf == (g.reg(Reg::Gpr(1)) & 0xffff_ffff) as nat
        },
        (HvExit::Msr { msr, write }, Exit::Msr { msr: n, write: w, tsc }) => {
            &&& n == msr as nat && w == write && synthetic_msr(msr)
            &&& !write ==> edx_eax(exited.rec.block.guest()) as nat == if page_exit(v, x) {
                if n == MSR_GUEST_OS_ID as nat {
                    page.guest_os_id
                } else {
                    page.msr
                }
            } else {
                time_value(s, v, n, tsc)
            }
            &&& write ==> refused(exited.ran, exited.rec) == if page_exit(v, x) {
                n != MSR_GUEST_OS_ID as nat && !page_write_valid(part, value)
            } else {
                n != MSR_REFERENCE_TSC as nat || !tsc_page_write_valid(part, value)
            }
        },
        (HvExit::Hypercall, Exit::FastCall { input }) => served matches Some(r) && returned_as(
            exited,
            r,
            child_call(regs, input),
        ),
        _ => false,
    }
}

/// The value that hv's RDMSR answer `v` leaves in EDX:EAX, once it completes the instruction, is
/// `v`.
proof fn lemma_read_value(g: Guest, v: u64, len: u8)
    ensures
        edx_eax(completed(with_edx_eax(g, v), len)) == v,
{
    let w = completed(with_edx_eax(g, v), len);
    assert(w.reg(Reg::Gpr(0)) == v & 0xffff_ffff);
    assert(w.reg(Reg::Gpr(2)) == v >> 32);
    assert((((v >> 32) & 0xffff_ffff) << 32) | ((v & 0xffff_ffff) & 0xffff_ffff) == v)
        by (bit_vector);
}

/// hv's answer to CPUID, from record `exited.at()` to `exited.rec`, is hv-spec's `cpuid_return`
/// of the results that the model's step for exit `x` reads in `s`.
proof fn lemma_cpuid_regs<B: ControlBlock>(
    s: State,
    v: VpRef,
    leaf: nat,
    subleaf: nat,
    m: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        v.partition != ROOT,
        exited.answered(served),
        reports(exited.info, m),
        child_guest(exited.ran),
        answered_as(s, v, Exit::Cpuid { leaf, subleaf }, exited, served),
        s.vp(v).cpuid == exited.ran.view(Set::<Event>::empty()).cpuid,
        s.vp(v).regs == held(exited.at(), exited.at().limits.features) || s.vp(v).regs
            == exited.at().view_b(l, pic).regs,
    ensures
        ({
            let (at, rec) = (exited.at(), exited.rec);
            let r = cpuid_result(s, v, leaf, subleaf);
            &&& held(rec, rec.limits.features) == hv_spec::exit::cpuid_return(
                held(at, at.limits.features),
                r,
                m,
            )
            &&& rec.view_b(l, pic).regs == hv_spec::exit::cpuid_return(at.view_b(l, pic).regs, r, m)
        }),
{
    let (ran, at, rec, len) = (exited.ran, exited.at(), exited.rec, exited.info.insn_len);
    let g = ran.block.guest();
    let (a, c) = (g.reg(Reg::Gpr(0)), g.reg(Reg::Gpr(1)));
    reveal(Exited::answered);
    lemma_held_saved(at, exited.info, exited.held, m);
    assert(a as u32 as u64 == a & 0xffff_ffff) by (bit_vector);
    assert(c as u32 as u64 == c & 0xffff_ffff) by (bit_vector);
    lemma_dynamic_kept(ran, at, l, pic);
    lemma_child_cpuid(ran, s, v, leaf, subleaf);
    let mid = choose|mid: B| #[trigger]
        cpuid_answered(
            ran.block,
            mid,
            rec.block,
            child_cpuid(ran, a as u32 as nat, c as u32 as nat),
            len,
        );
    let r = cpuid_result(s, v, leaf, subleaf);
    lemma_cpuid_return(at, Record { block: mid, ..at }, rec, r, len, m, l, pic);
}

/// hv's answer to an access to a synthetic MSR, from record `exited.at()` to `exited.rec`: an
/// RDMSR is hv-spec's `msr_read` of EDX:EAX's value, and a WRMSR is `msr_refused` where hv
/// refused it, and `msr_written` otherwise.
proof fn lemma_msr_regs<B: ControlBlock>(
    exited: Exited<B>,
    served: Option<CallRegs>,
    msr: u32,
    write: bool,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exited.info.exit == (HvExit::Msr { msr, write }),
        synthetic_msr(msr),
        exited.answered(served),
        reports(exited.info, m),
        child_guest(exited.ran),
    ensures
        ({
            let (at, rec) = (exited.at(), exited.rec);
            let (h, b) = (held(at, at.limits.features), at.view_b(l, pic).regs);
            let (hr, br) = (held(rec, rec.limits.features), rec.view_b(l, pic).regs);
            let value = edx_eax(rec.block.guest()) as nat;
            if !write {
                hr == hv_spec::exit::msr_read(h, value, m) && br == hv_spec::exit::msr_read(
                    b,
                    value,
                    m,
                )
            } else if refused(exited.ran, rec) {
                hr == hv_spec::exit::msr_refused(h, m) && br == hv_spec::exit::msr_refused(b, m)
            } else {
                hr == hv_spec::exit::msr_written(h, m) && br == hv_spec::exit::msr_written(b, m)
            }
        }),
{
    let (ran, at, rec, len) = (exited.ran, exited.at(), exited.rec, exited.info.insn_len);
    reveal(Exited::answered);
    lemma_held_saved(at, exited.info, exited.held, m);
    if !write {
        let (v, mid) = choose|v: u64, mid: B| #[trigger]
            msr_answered(ran.block, mid, rec.block, v, len);
        lemma_msr_read(at, Record { block: mid, ..at }, rec, v, len, m, l, pic);
        lemma_read_value(ran.block.guest(), v, len);
    } else if refused(ran, rec) {
        lemma_msr_refused(at, rec, m, l, pic);
    } else {
        lemma_msr_written(at, rec, len, m, l, pic);
    }
}

/// hv's return from the call `call` that it served with registers `r` (`returned_as`), from record
/// `exited.at()` to `exited.rec`, is hv-spec's `fast_return` of the call's status and reps, for a
/// report `m` of the VMCALL.
proof fn lemma_call_regs<B: ControlBlock>(
    exited: Exited<B>,
    r: CallRegs,
    call: ChildCall,
    m: Report,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exited.info.exit is Hypercall,
        exited.answered(Some(r)),
        returned_as(exited, r, call),
        m.instruction_length == exited.info.insn_len as nat,
        child_guest(exited.ran),
    ensures
        ({
            let (at, rec) = (exited.at(), exited.rec);
            let (st, reps) = call_return(call);
            &&& held(rec, rec.limits.features) == hv_spec::exit::flush::fast_return(
                held(at, at.limits.features),
                st,
                reps,
                m,
            )
            &&& rec.view_b(l, pic).regs == hv_spec::exit::flush::fast_return(
                at.view_b(l, pic).regs,
                st,
                reps,
                m,
            )
        }),
{
    let (at, rec, len) = (exited.at(), exited.rec, exited.info.insn_len);
    let (ran_b, rec_b) = (exited.ran.block, rec.block);
    reveal(Exited::answered);
    let (c, input, mid) = choose|c: Call, input: Option<Seq<u8>>, mid: B|
        #![trigger models(c, child::call(model(r), input)), call_answered(ran_b, mid, rec_b, returns(c).0, returns(c).1, len)]
        {
            &&& models(c, child::call(model(r), input))
            &&& call_answered(ran_b, mid, rec_b, returns(c).0, returns(c).1, len)
            &&& child::call(model(r), input) == call
        };
    let (st, reps) = returns(c);
    lemma_fast_return(at, Record { block: mid, ..at }, rec, st, reps, len, m, l, pic);
    assert(call_return(call) == (st as nat, reps as nat));
}

/// A VP's run that answered exit `x` itself, as `exited` says (`child::Exited::answered`), with
/// the call registers `served`, where hv-spec's step for it from `s` to `t` is CPUID, an access to
/// a synthetic MSR, or a call that fails, from the registers that the record holds as the exit
/// left it (`Exited::at`): the record then holds the registers that the step gives, its view's in
/// stage A, and its model's in stage B with any APIC side `l` and the PIC's vector `pic`, which
/// `own::lemma_answered_a` and `lemma_answered_b` take. hv's answer is the model's
/// (`answered_as`).
pub proof fn lemma_own_regs<B: ControlBlock>(
    s: State,
    t: State,
    cpu: CpuId,
    x: Exit,
    m: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exit(s, t, cpu, x, m),
        s.running(cpu).partition != ROOT,
        x is Cpuid || x is Msr || x is FastCall,
        x matches Exit::FastCall { input } ==> child_call(
            s.vp(s.running(cpu)).regs,
            input,
        ) is Failed,
        exited.answered(served),
        reports(exited.info, m),
        child_guest(exited.ran),
        answered_as(s, s.running(cpu), x, exited, served),
        s.vp(s.running(cpu)).cpuid == exited.ran.view(Set::<Event>::empty()).cpuid,
    ensures
        ({
            let (v, at, rec) = (s.running(cpu), exited.at(), exited.rec);
            &&& s.vp(v).regs == held(at, at.limits.features) ==> t.vp(v).regs == held(
                rec,
                rec.limits.features,
            )
            &&& s.vp(v).regs == at.view_b(l, pic).regs ==> t.vp(v).regs == rec.view_b(l, pic).regs
        }),
{
    let (v, at) = (s.running(cpu), exited.at());
    let regs = s.vp(v).regs;
    if regs == held(at, at.limits.features) || regs == at.view_b(l, pic).regs {
        match x {
            Exit::Cpuid { leaf, subleaf } => {
                lemma_cpuid_regs(s, v, leaf, subleaf, m, exited, served, l, pic);
            },
            Exit::Msr { msr, write, tsc } => {
                lemma_own_msr(s, t, cpu, msr, write, tsc, m, exited, served, l, pic);
            },
            Exit::FastCall { input } => {
                lemma_own_call(s, t, cpu, input, m, exited, served, l, pic);
            },
            _ => {},
        }
    }
}

/// `lemma_own_regs` for an access to a synthetic MSR: hv-spec's `page_access` or `time_access`.
proof fn lemma_own_msr<B: ControlBlock>(
    s: State,
    t: State,
    cpu: CpuId,
    n: nat,
    w: bool,
    tsc: nat,
    m: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exit(s, t, cpu, Exit::Msr { msr: n, write: w, tsc }, m),
        s.running(cpu).partition != ROOT,
        exited.answered(served),
        reports(exited.info, m),
        child_guest(exited.ran),
        answered_as(s, s.running(cpu), Exit::Msr { msr: n, write: w, tsc }, exited, served),
    ensures
        ({
            let (v, at, rec) = (s.running(cpu), exited.at(), exited.rec);
            &&& s.vp(v).regs == held(at, at.limits.features) ==> t.vp(v).regs == held(
                rec,
                rec.limits.features,
            )
            &&& s.vp(v).regs == at.view_b(l, pic).regs ==> t.vp(v).regs == rec.view_b(l, pic).regs
        }),
{
    let v = s.running(cpu);
    let x = Exit::Msr { msr: n, write: w, tsc };
    if let HvExit::Msr { msr, write } = exited.info.exit {
        lemma_msr_regs(exited, served, msr, write, m, l, pic);
        let page = HYPERCALL_PAGE_MSRS@.map_values(|m: u32| m as nat);
        page.to_set_ensures();
        assert(page[0] == MSR_GUEST_OS_ID as nat && page[1] == MSR_HYPERCALL as nat);
        assert(page_msrs().contains(MSR_GUEST_OS_ID as nat));
        assert(page_msrs().contains(MSR_HYPERCALL as nat));
        assert(page_exit(v, x) || time_exit(v, x));
    }
}

/// `lemma_own_regs` for a call that fails: hv-spec's `fast_return` of its status.
proof fn lemma_own_call<B: ControlBlock>(
    s: State,
    t: State,
    cpu: CpuId,
    input: Option<Seq<u8>>,
    m: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        exit(s, t, cpu, Exit::FastCall { input }, m),
        child_call(s.vp(s.running(cpu)).regs, input) is Failed,
        exited.answered(served),
        reports(exited.info, m),
        child_guest(exited.ran),
        answered_as(s, s.running(cpu), Exit::FastCall { input }, exited, served),
    ensures
        ({
            let (v, at, rec) = (s.running(cpu), exited.at(), exited.rec);
            &&& s.vp(v).regs == held(at, at.limits.features) ==> t.vp(v).regs == held(
                rec,
                rec.limits.features,
            )
            &&& s.vp(v).regs == at.view_b(l, pic).regs ==> t.vp(v).regs == rec.view_b(l, pic).regs
        }),
{
    let r = served->Some_0;
    lemma_call_regs(exited, r, child_call(s.vp(s.running(cpu)).regs, input), m, l, pic);
}

/// A VP's run that answered a child's flush, as `exited` says (`child::Exited::answered`), with
/// the call registers `served`, where hv-spec's flush runs from `s` to `u` (`flushed::flush_run`),
/// and the VP's registers at the wait's end (`w`'s) are the ones that the record holds as the exit
/// left it (`Exited::at`): the record then holds the registers that `FlushDone` gives, its view's
/// in stage A, and its model's in stage B with the APIC side `l` and the PIC's vector `pic` at the
/// wait's end, which `flushed::lemma_flushed_a` and `lemma_flushed_b` take, where the backend
/// reports the flush's end as the call's exit (`n`), as the run states (`child::handled_itself`
/// gives `reports(exited.info, exited.report())`). hv's call is the model's (`answered_as`). The
/// steps between `t` and `w`, while hv waits for the flush's targets, keep the flush's reps,
/// which `FlushDone` returns, and a stage A VP's registers (`system::keeps_wait`), so in stage A
/// the registers that `s` holds as the record does at the exit do. A stage B VP's receipts may
/// change its registers meanwhile, and a target that runs again leaves the flush's targets.
pub proof fn lemma_flush_regs<B: ControlBlock>(
    s: State,
    t: State,
    steps: Seq<Step>,
    w: State,
    u: State,
    cpu: CpuId,
    input: Option<Seq<u8>>,
    m: Report,
    n: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        flush_run(s, t, steps, w, u, cpu, input, m, n),
        s.running(cpu).partition != ROOT,
        child_call(s.vp(s.running(cpu)).regs, input) is Flush,
        exited.answered(served),
        reports(exited.info, n),
        child_guest(exited.ran),
        answered_as(s, s.running(cpu), Exit::FastCall { input }, exited, served),
    ensures
        ({
            let (v, at, rec) = (s.running(cpu), exited.at(), exited.rec);
            &&& w.vp(v).regs == held(at, at.limits.features) ==> u.vp(v).regs == held(
                rec,
                rec.limits.features,
            )
            &&& w.vp(v).regs == at.view_b(l, pic).regs ==> u.vp(v).regs == rec.view_b(l, pic).regs
            &&& !s.partitions[v.partition].apic && s.vp(v).regs == held(at, at.limits.features)
                ==> u.vp(v).regs == held(rec, rec.limits.features)
        }),
{
    let v = s.running(cpu);
    let r = served->Some_0;
    lemma_flush_events(s, t, steps, w, u, cpu, input, m, n);
    assert(t.vp(v).regs == s.vp(v).regs);
    let call = child_call(s.vp(v).regs, input);
    lemma_call_regs(exited, r, call, n, l, pic);
    assert(t.partitions[v.partition].flushes[v.index].reps == call->Flush_reps);
}

} // verus!
