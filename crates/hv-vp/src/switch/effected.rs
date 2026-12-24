// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's exit that hv handles itself gives the registers that hv-spec's `exit::handled` gives
//! (T6, #2232), over the registers that the VP's record holds (`vps::regs::spec::held`), and over
//! its stage B model (`Record::view_b`), but for an access to CR8, which is a stage B VP's
//! vLAPIC's (`gives`). Each exit's lemma below proves it from the record that `child::serves` says
//! the handler left and the one that `child::concluded` ends with (`settled`), through the lemma
//! that proves its effect: `switch::xsave_exit` for XSETBV and IA32_XSS, `switch::cr_exit` for the
//! control registers, `switch::msr_exit` for IA32_PRED_CMD and the MSRs that hv refuses, and
//! `switch::handled` for the exits that complete or raise a fault.
//!
//! The exit is the one that hv-spec's exit and report describe (`describes`), which is #2787's
//! premise, as `reports` is. CPUID, the synthetic MSRs, and the calls that hv serves are the
//! exits that hv answers (`switch::answered`), and the exceptions are reflected
//! (`switch::reflected`), so `describes` leaves them out.

use vstd::prelude::*;

use hv_hwspec::vmx::exit_info::{
    EXIT_GETSEC, EXIT_INVD, EXIT_MONITOR, EXIT_MWAIT, EXIT_PAUSE, EXIT_RDPMC, EXIT_WBINVD,
};
use hv_spec::exit::handled::child_effect;
use hv_spec::exit::{Exit, ExitInfo as Report, cpuid_view};
use hv_spec::prim::{ROOT, Regs, VpRef};
use hv_spec::state::{Backend, State};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::exit::spec::apic_access;
use hv_virt::exit::{CrOp, Exit as HvExit, ExitInfo};
use hv_virt::guest::Reg;
use hv_virt::reflect::RFLAGS_RF;

use crate::apic::history::LocalView;
use crate::child::call::CallRegs;
use crate::child::own::spec::{effect as own_effect, hosted};
use crate::child::spec::{gp, synthetic_msr};
use crate::child::{Handled, concluded, spec_keep};
use crate::exits::IA32_PRED_CMD;
use crate::record::Record;
use crate::record::spec::{child_exits, child_guest, determined};
use crate::root::spec::edx_eax;
use crate::switch::cr_exit::{
    lemma_cr_refused, lemma_cr0_written, lemma_cr8_read, lemma_cr8_written, reported,
};
use crate::switch::exited::{cut_held, reports};
use crate::switch::handled::{lemma_completed, lemma_raised};
use crate::switch::msr_exit::{lemma_pred_cmd, lemma_refused};
use crate::switch::xsave_exit::{
    lemma_xsetbv, lemma_xsetbv_refused, lemma_xss_read, lemma_xss_written,
};
use crate::switch::{CHILD_XSTATE, IA32_XSS};
use crate::vps::policy::spec::limits_ok;
use crate::vps::regs::spec::held;
use crate::vps::xsave::spec::features_hosted;

verus! {

/// hv-spec's effect of child VP `v`'s exit `x` of state `s`, which report `m` reports, on
/// registers `regs` (`exit::handled_effect`'s for a child).
pub open spec fn effect(s: State, v: VpRef, x: Exit, m: Report, regs: Regs) -> Regs {
    child_effect(x, m, regs, cpuid_view(s, v), s.partitions[v.partition].policy, s.platform.backend)
}

/// hv-spec's exit `x` and report `m` describe hv's exit `info`, one that hv handles itself and
/// doesn't answer, with the call registers `served`: an access to an MSR other than a synthetic
/// one, XSETBV, a MOV to or from a control register that `m` reports, a VMCALL that hv refuses,
/// and the exits that `child::own::spec::effect` handles, by `m`'s basic exit reason where hv-spec
/// has them `Local`. That the backend's report is hv-spec's is #2787's premise.
pub open spec fn describes(info: ExitInfo, served: Option<CallRegs>, x: Exit, m: Report) -> bool {
    match info.exit {
        HvExit::Msr { msr, write } => !synthetic_msr(msr) && match x {
            Exit::Msr { msr: n, write: w, .. } => n == msr as nat && w == write,
            _ => false,
        },
        HvExit::Xsetbv => x is Xsetbv,
        HvExit::CrAccess { cr, op } => x == (Exit::CrAccess { cr: cr as nat }) && reported(
            m,
            cr,
            op,
        ),
        HvExit::Hypercall => served is None && x is VmcallRefused,
        HvExit::Rdpmc => x is Local && m.reason == EXIT_RDPMC as nat,
        HvExit::Mwait => x is Local && m.reason == EXIT_MWAIT as nat,
        HvExit::Monitor => x is Local && m.reason == EXIT_MONITOR as nat,
        HvExit::Getsec => x is Local && m.reason == EXIT_GETSEC as nat,
        HvExit::Invd => x is Local && m.reason == EXIT_INVD as nat,
        HvExit::Wbinvd => x is Local && m.reason == EXIT_WBINVD as nat,
        HvExit::Pause => x is Local && m.reason == EXIT_PAUSE as nat,
        HvExit::VirtInstruction => x is VmxInstruction,
        _ => false,
    }
}

/// Record `rec` holds the registers that `effect` gives of those that `at` holds, and so does its
/// stage B model with APIC side `l` and the PIC's vector `pic`, but for an exit `info` of the
/// vLAPIC's.
pub open spec fn gives<B: ControlBlock>(
    s: State,
    v: VpRef,
    x: Exit,
    m: Report,
    info: ExitInfo,
    at: Record<B>,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
) -> bool {
    &&& held(rec, rec.limits.features) == effect(s, v, x, m, held(at, at.limits.features))
    &&& apic_access(info.exit) is None ==> rec.view_b(l, pic).regs == effect(
        s,
        v,
        x,
        m,
        at.view_b(l, pic).regs,
    )
}

/// `settle_exit` ended exit `info` from record `mid` to `rec`, up to the PIC mark, with `h`
/// (`child::concluded`), where the exit left `ran`, the entry held back `kept`, and `at` is the
/// record that the exit left with the delivery to redo (`Exited::at`).
pub open spec fn settled<B: ControlBlock>(
    ran: Record<B>,
    mid: Record<B>,
    rec: Record<B>,
    at: Record<B>,
    info: ExitInfo,
    kept: Option<Injection>,
    h: Handled,
) -> bool {
    &&& concluded(mid, Record { redo_pic: mid.redo_pic, ..rec }, info, kept, h)
    &&& at == Record { redo: spec_keep(info.interrupted, kept), redo_pic: rec.redo_pic, ..ran }
}

/// hv raised fault `vector`, with error code `error_code`, from record `before` to `after`, as
/// `switch::handled::lemma_raised` takes it.
pub open spec fn raised_from<B: ControlBlock>(
    before: Record<B>,
    after: Record<B>,
    vector: u8,
    error_code: Option<u32>,
) -> bool {
    let g = before.block.guest();
    let kept = if g.reg(Reg::Cr0) & 1 != 0 {
        error_code
    } else {
        None
    };
    &&& after == Record {
        block: after.block,
        redo: Some(Injection::Exception { vector, error_code: kept }),
        redo_pic: after.redo_pic,
        ..before
    }
    &&& after.block.guest() == g.with_reg(Reg::Rflags, g.reg(Reg::Rflags) | RFLAGS_RF)
}

/// The premises that every exit's lemma below takes, for child VP `v` of state `s` and the
/// records `ran` and `at` of exit `info`, which `m` reports.
pub open spec fn premised<B: ControlBlock>(
    s: State,
    v: VpRef,
    m: Report,
    info: ExitInfo,
    ran: Record<B>,
    at: Record<B>,
    syscfg: bool,
) -> bool {
    &&& v.partition != ROOT
    &&& syscfg == (s.platform.backend == Backend::Svm)
    &&& reports(info, m)
    &&& info.wf()
    &&& child_guest(ran)
    &&& determined(ran.block.guest(), B::spec_fixed())
    &&& child_exits(ran.block.guest())
    &&& features_hosted(ran)
    &&& limits_ok(s.vp(v).cpuid, ran.limits)
    &&& cut_held(held(at, at.limits.features), m)
}

/// `settle_exit`'s ending of a fault `vector` (`child::concluded`), from a record `mid` that kept
/// the guest of `ran`, which the exit left, is `raised_from` the record `at` with the delivery to
/// redo.
proof fn lemma_settled_raise<B: ControlBlock>(
    ran: Record<B>,
    mid: Record<B>,
    rec: Record<B>,
    at: Record<B>,
    info: ExitInfo,
    kept: Option<Injection>,
    vector: u8,
    error_code: Option<u32>,
)
    requires
        settled(ran, mid, rec, at, info, kept, Handled::Raise { vector, error_code }),
        mid == (Record { block: mid.block, ..ran }),
        mid.block.guest() == ran.block.guest(),
    ensures
        raised_from(at, rec, vector, error_code),
{
    reveal(concluded);
}

/// `settle_exit`'s ending of an exit that hv completed or had the VMM go on with
/// (`child::concluded`) takes the delivery to redo and the PIC mark of `at`, and the rest of the
/// record that the handler left, `mid`.
proof fn lemma_settled_done<B: ControlBlock>(
    ran: Record<B>,
    mid: Record<B>,
    rec: Record<B>,
    at: Record<B>,
    info: ExitInfo,
    kept: Option<Injection>,
    h: Handled,
)
    requires
        settled(ran, mid, rec, at, info, kept, h),
        !(h is Raise),
    ensures
        rec == (Record { redo: at.redo, redo_pic: at.redo_pic, ..mid }),
{
    reveal(concluded);
}

/// An XSETBV gives its effect (`gives`, `child::own::spec::effect`), on a CPU that supports in XCR0
/// every component that the VP's limits enable (`features_hosted`, `child::own::spec::hosted`).
pub proof fn lemma_xsetbv_effected<B: ControlBlock>(
    s: State,
    v: VpRef,
    x: Exit,
    m: Report,
    ran: Record<B>,
    mid: Record<B>,
    rec: Record<B>,
    at: Record<B>,
    info: ExitInfo,
    kept: Option<Injection>,
    syscfg: bool,
    h: Handled,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        premised(s, v, m, info, ran, at, syscfg),
        info.exit is Xsetbv,
        own_effect(ran, mid, info, h),
        settled(ran, mid, rec, at, info, kept, h),
        describes(info, None, x, m),
    ensures
        gives(s, v, x, m, info, at, rec, l, pic),
{
    reveal(own_effect);
    let (f, c) = (ran.limits.features, hv_spec::abi::host_cpuid((0xd, 0)).0 as u32 as u64);
    let k = CHILD_XSTATE;
    assert(f & !((c & k) | 3) == 0 ==> f & !(c | 3) == 0) by (bit_vector);
    let len = info.insn_len;
    if crate::switch::xsave_exit::faults(at, hosted()) {
        lemma_settled_raise(ran, mid, rec, at, info, kept, 13, Some(0));
        lemma_xsetbv_refused(s, v, at, rec, hosted(), len, m, l, pic);
    } else {
        lemma_settled_done(ran, mid, rec, at, info, kept, h);
        lemma_xsetbv(s, v, at, rec, hosted(), len, m, l, pic);
    }
}

/// A MOV to or from control register `cr` gives its effect (`gives`, `child::cr_served`).
#[verifier::spinoff_prover]
pub proof fn lemma_cr<B: ControlBlock>(
    s: State,
    v: VpRef,
    x: Exit,
    m: Report,
    ran: Record<B>,
    mid: Record<B>,
    rec: Record<B>,
    at: Record<B>,
    info: ExitInfo,
    kept: Option<Injection>,
    cr: u8,
    op: CrOp,
    syscfg: bool,
    h: Handled,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        premised(s, v, m, info, ran, at, syscfg),
        info.exit == (HvExit::CrAccess { cr, op }),
        crate::child::cr_served(ran, mid, cr, op, info.insn_len, h),
        !(h is Vmm),
        settled(ran, mid, rec, at, info, kept, h),
        describes(info, None, x, m),
    ensures
        gives(s, v, x, m, info, at, rec, l, pic),
{
    let (g, len) = (ran.block.guest(), info.insn_len);
    if h is Raise {
        assert(h == gp() && mid.block.guest() == g && mid.cr8 == ran.cr8);
        assert(mid == Record { block: mid.block, ..ran });
        lemma_settled_raise(ran, mid, rec, at, info, kept, 13, Some(0));
        lemma_cr_refused(at, rec, cr, op, len, m, l, pic);
    } else {
        lemma_settled_done(ran, mid, rec, at, info, kept, h);
        match op {
            CrOp::Read { gpr } => {
                let b = choose|b: B| #[trigger]
                    crate::child::spec::gpr_answered(
                        ran.block,
                        b,
                        mid.block,
                        gpr,
                        ran.cr8 as u64,
                        len,
                    );
                lemma_cr8_read(at, Record { block: b, ..at }, rec, gpr, len, m);
            },
            CrOp::Write { gpr } => {
                if cr == 8 {
                    lemma_cr8_written(at, rec, gpr, len, m);
                } else {
                    let b = choose|b: B| #[trigger]
                        crate::child::spec::completed_to(ran.block, b, len);
                    lemma_cr0_written(at, Record { block: b, ..at }, rec, gpr, len, m, l, pic);
                }
            },
            _ => {},
        }
    }
}

/// The other exits that hv handles itself give their effect (`gives`, `child::own::spec::effect`):
/// the accesses to IA32_XSS and IA32_PRED_CMD, the instructions that raise a fault, and the ones
/// that complete.
#[verifier::spinoff_prover]
pub proof fn lemma_own<B: ControlBlock>(
    s: State,
    v: VpRef,
    x: Exit,
    m: Report,
    ran: Record<B>,
    mid: Record<B>,
    rec: Record<B>,
    at: Record<B>,
    info: ExitInfo,
    kept: Option<Injection>,
    syscfg: bool,
    h: Handled,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        premised(s, v, m, info, ran, at, syscfg),
        own_effect(ran, mid, info, h),
        !(h is Vmm),
        settled(ran, mid, rec, at, info, kept, h),
        describes(info, None, x, m),
        !(info.exit is Xsetbv),
    ensures
        gives(s, v, x, m, info, at, rec, l, pic),
{
    reveal(own_effect);
    let (g, len) = (ran.block.guest(), info.insn_len);
    match info.exit {
        HvExit::Msr { msr, write } => {
            if msr == IA32_XSS && !write {
                lemma_settled_done(ran, mid, rec, at, info, kept, h);
                let b = choose|b: B|
                    crate::child::spec::msr_answered(ran.block, b, mid.block, ran.msrs[6], len);
                lemma_xss_read(s, v, at, Record { block: b, ..at }, rec, len, m, l, pic);
            } else if msr == IA32_XSS && edx_eax(g) == 0 {
                lemma_settled_done(ran, mid, rec, at, info, kept, h);
                lemma_xss_written(s, v, at, rec, len, m, l, pic);
            } else if msr == IA32_PRED_CMD && write && hv_spec::exit::handled::msr::has_ibpb()
                && edx_eax(g) <= 1 {
                lemma_settled_done(ran, mid, rec, at, info, kept, h);
                lemma_pred_cmd(s, v, at, rec, len, m, l, pic);
            } else {
                lemma_settled_raise(ran, mid, rec, at, info, kept, 13, Some(0));
                lemma_refused(s, v, at, rec, msr, write, len, syscfg, m, l, pic);
            }
        },
        HvExit::Rdpmc => {
            lemma_settled_raise(ran, mid, rec, at, info, kept, 13, Some(0));
            lemma_raised(at, rec, 13, Some(0), l, pic);
        },
        HvExit::Mwait | HvExit::Monitor | HvExit::Getsec | HvExit::VirtInstruction => {
            lemma_settled_raise(ran, mid, rec, at, info, kept, 6, None);
            lemma_raised(at, rec, 6, None, l, pic);
        },
        HvExit::Invd | HvExit::Wbinvd | HvExit::Pause => {
            lemma_settled_done(ran, mid, rec, at, info, kept, h);
            lemma_completed(at, rec, len, m, l, pic);
        },
        _ => {},
    }
}

} // verus!
