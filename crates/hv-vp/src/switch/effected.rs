// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's exit that hv handles itself, as the run states it (`child::Exited::effected`), gives
//! the registers that hv-spec's `exit::handled` gives (T6, #2232), over the registers that the VP's
//! record holds (`vps::regs::spec::held`), and over its stage B model (`Record::view_b`), but for
//! an access to CR8, which is a stage B VP's vLAPIC's (`lemma_effected_regs`). The run handled the
//! exit through a record that `child::serves` says the handler left, and that `child::concluded`
//! ends with; this module lifts both to the record that the exit left (`Exited::at`, `settled`),
//! and gives each exit to the lemma that proves its effect (`gives`): `switch::msr_exit` for the
//! MSRs that hv answers, `switch::xsave_exit` for XSETBV and IA32_XSS, `switch::cr_exit` for the
//! control registers, and `switch::handled` for the exits that complete or raise a fault.
//! `switch::served` takes the registers that this module gives as its premise.
//!
//! hv-virt's `model_exit` gives hv-spec's exit, with the arguments for which `route` has hv handle
//! it itself (`modeled`), and the report gives its basic exit reason and a control register
//! access's qualification (`reasoned`), which is #2787's premise, as `reports` is. CPUID, the
//! synthetic MSRs, and the calls that hv serves are the exits that hv answers
//! (`switch::answered`), and the exceptions are reflected (`switch::reflected`), so `modeled`
//! leaves them out. Every exit that a report can report has one that `reasoned`, `reports` and, for
//! an exception, `reflect_exit::reported` hold of (`lemma_witness`), so those premises aren't
//! vacuous.

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod_converse, lemma_small_mod};
use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest, pow2};
use vstd::prelude::*;

use hv_hwspec::bits::mask;
use hv_hwspec::vmx::exit_info::{
    EXIT_EXCEPTION_OR_NMI, EXIT_GETSEC, EXIT_INVD, EXIT_MONITOR, EXIT_MWAIT, EXIT_PAUSE,
    EXIT_RDPMC, EXIT_WBINVD,
};
use hv_spec::exit::handled::child_effect;
use hv_spec::exit::{
    ApicResult, Exit, ExitInfo as Report, Halt, cpuid_view, handled, handled_effect,
};
use hv_spec::prim::{ROOT, Regs, VpRef};
use hv_spec::state::{Backend, State};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::exit::spec::{apic_access, model_exit};
use hv_virt::exit::{CrOp, Exit as HvExit, ExitInfo, route};
use hv_virt::guest::Reg;
use hv_virt::guest::spec::Guest;
use hv_virt::reflect::RFLAGS_RF;

use crate::apic::history::LocalView;
use crate::child::call::CallRegs;
use crate::child::mtrr::spec::{access, answered, read};
use crate::child::own::spec::{effect as own_effect, hosted};
use crate::child::spec::{gp, synthetic_msr};
use crate::child::{Exited, Handled, HostRead, concluded, serves, serves_itself, spec_keep};
use crate::exits::{IA32_DEBUGCTL, IA32_PRED_CMD, debugctl_ok};
use crate::record::Record;
use crate::record::spec::{child_exits, child_guest, determined};
use crate::root::spec::edx_eax;
use crate::switch::cr_exit::{
    lemma_cr_refused, lemma_cr0_written, lemma_cr8_read, lemma_cr8_written, reported,
};
use crate::switch::exited::{cut_held, lemma_held_saved, reports};
use crate::switch::handled::{lemma_completed, lemma_raised};
use crate::switch::msr_exit::{
    lemma_debugctl, lemma_mtrr_read, lemma_mtrr_written, lemma_pred_cmd, lemma_refused,
};
use crate::switch::xsave_exit::{
    lemma_xsetbv, lemma_xsetbv_refused, lemma_xss_read, lemma_xss_written,
};
use crate::switch::{CHILD_XSTATE, IA32_SPEC_CTRL, IA32_XSS};
use crate::vps::policy::spec::limits_ok;
use crate::vps::regs::spec::held;
use crate::vps::xsave::spec::features_hosted;

verus! {

/// hv-spec's effect of child VP `v`'s exit `x` of state `s`, which report `m` reports, on
/// registers `regs` (`exit::handled_effect`'s for a child).
pub open spec fn effect(s: State, v: VpRef, x: Exit, m: Report, regs: Regs) -> Regs {
    child_effect(x, m, regs, cpuid_view(s, v), s.partitions[v.partition].policy, s.platform.backend)
}

/// hv-virt's `model_exit` gives hv-spec's exit `x` for exit `e` of a child's VP whose record says
/// whether it's a stage B VP's (`apic`), with arguments for which `route` has hv handle the exit
/// itself (`child::serves_itself`), as the run routes it: the MSR's coverage `covered`, with which
/// `route` sends an MSR that the partition's policy doesn't cover to the VMM, and hv's refusal of
/// a VMCALL `refused`. A child's exit carries none of the CPU's answers, which only the root's
/// intercepts carry (`Exit::RootIntercept`), so `routed` gives `model_exit` zeros for them.
#[allow(clippy::too_many_arguments, reason = "`model_exit`'s")]
pub open spec fn routed(
    e: HvExit,
    apic: bool,
    x: Exit,
    g: Guest,
    covered: bool,
    vmm_window: bool,
    insn: Seq<u8>,
    refused: bool,
    halt: Option<Halt>,
    result: ApicResult,
    tsc: nat,
) -> bool {
    let o = hv_spec::exit::Observed { taken: false, read: 0, input: 0 };
    &&& serves_itself(apic, route(e, false, covered, vmm_window, refused, apic), e)
    &&& model_exit(e, g, false, covered, vmm_window, apic, insn, refused, halt, result, tsc, o)
        == Some(x)
}

/// hv-virt's `model_exit` gives hv-spec's exit `x` for exit `info` that hv handles itself, as
/// `routed` says, whatever its other arguments. The exit is none that hv answers with an hv-spec
/// step of its own (`switch::answered`), CPUID, a synthetic MSR, or a call that hv serves
/// (`served`), and no exception, which hv reflects (`switch::reflected`).
pub open spec fn modeled(info: ExitInfo, served: Option<CallRegs>, apic: bool, x: Exit) -> bool {
    &&& served is None
    &&& !(info.exit is Cpuid || info.exit is Exception)
    &&& info.exit matches HvExit::Msr { msr, .. } ==> !synthetic_msr(msr)
    &&& exists|
        g: Guest,
        covered: bool,
        vmm_window: bool,
        insn: Seq<u8>,
        refused: bool,
        halt: Option<Halt>,
        result: ApicResult,
        tsc: nat,
    | #[trigger]
        routed(info.exit, apic, x, g, covered, vmm_window, insn, refused, halt, result, tsc)
}

/// Report `m` reports exit `info` as far as hv-spec's step reads it: the basic exit reason of the
/// instructions that hv-spec has as `Local`, and a control register access's qualification
/// (`switch::cr_exit::reported`). That the backend's report is hv-spec's is #2787's premise.
pub open spec fn reasoned(info: ExitInfo, m: Report) -> bool {
    match info.exit {
        HvExit::CrAccess { cr, op } => reported(m, cr, op),
        HvExit::Rdpmc => m.reason == EXIT_RDPMC as nat,
        HvExit::Mwait => m.reason == EXIT_MWAIT as nat,
        HvExit::Monitor => m.reason == EXIT_MONITOR as nat,
        HvExit::Getsec => m.reason == EXIT_GETSEC as nat,
        HvExit::Invd => m.reason == EXIT_INVD as nat,
        HvExit::Wbinvd => m.reason == EXIT_WBINVD as nat,
        HvExit::Pause => m.reason == EXIT_PAUSE as nat,
        _ => true,
    }
}

/// hv-spec's exit `x` and report `m` describe hv's exit `info`, one that hv handles itself and
/// doesn't answer, with the call registers `served`, as `modeled` and `reasoned` give
/// (`lemma_described`): an access to an MSR other than a synthetic one, XSETBV, a MOV to or from
/// a control register that `m` reports, a VMCALL that hv refuses, and the exits that
/// `child::own::spec::effect` handles, by `m`'s basic exit reason where hv-spec has them `Local`.
pub open spec fn describes(info: ExitInfo, served: Option<CallRegs>, x: Exit, m: Report) -> bool {
    match info.exit {
        HvExit::Msr { msr, write } => !synthetic_msr(msr) && match x {
            Exit::Msr { msr: n, write: w, .. } => n == msr as nat && w == write,
            _ => false,
        },
        HvExit::Xsetbv => x is Xsetbv,
        HvExit::CrAccess { cr, op } => x is CrAccess && reported(m, cr, op),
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

/// A VP's run that handled child VP `v`'s exit itself, as `exited` says
/// (`child::Exited::effected`), on CPUs that have SYSCFG if `syscfg`, as the host's backend has
/// it, where hv-virt's `model_exit` gives hv-spec's exit `x` (`modeled`) and report `m` reports
/// the exit (`reasoned`, `reports`), from state `s` whose VP holds the registers that the record
/// holds as the exit left it (`Exited::at`): the record then holds the registers that hv-spec's
/// `exit::handled` gives, its view's in stage A, and its model's in stage B with any APIC side `l`
/// and the PIC's vector `pic`, but for CR8's, which are the vLAPIC's there. The VP ran with the
/// guest that hv keeps a child's (`record::spec::determined`, `child_exits`), as the run states
/// (`child::handled_itself`), with the XSAVE components that a child may enable
/// (`vps::xsave::spec::features_hosted`) and the limits of its CPUID table
/// (`vps::policy::spec::limits_ok`).
pub proof fn lemma_effected_regs<B: ControlBlock>(
    s: State,
    v: VpRef,
    x: Exit,
    m: Report,
    exited: Exited<B>,
    served: Option<CallRegs>,
    read: HostRead,
    syscfg: bool,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        v.partition != ROOT,
        syscfg == (s.platform.backend == Backend::Svm),
        exited.effected(served, read, syscfg),
        modeled(exited.info, served, exited.ran.apic, x),
        reasoned(exited.info, m),
        reports(exited.info, m),
        exited.info.wf(),
        child_guest(exited.ran),
        determined(exited.ran.block.guest(), B::spec_fixed()),
        child_exits(exited.ran.block.guest()),
        features_hosted(exited.ran),
        limits_ok(s.vp(v).cpuid, exited.ran.limits),
    ensures
        ({
            let (at, rec, t) = (exited.at(), exited.rec, handled(s, v, x, m));
            &&& s.vp(v).regs == held(at, at.limits.features) ==> t.vp(v).regs == held(
                rec,
                rec.limits.features,
            )
            &&& s.vp(v).regs == at.view_b(l, pic).regs && apic_access(exited.info.exit) is None
                ==> t.vp(v).regs == rec.view_b(l, pic).regs
        }),
{
    reveal(Exited::effected);
    let (ran, rec, info, kept, at) = (
        exited.ran,
        exited.rec,
        exited.info,
        exited.held,
        exited.at(),
    );
    let (mid, h) = choose|mid: Record<B>, h: Handled| #[trigger]
        serves(ran, mid, info, served, read, syscfg, h) && !(h is Vmm) && concluded(
            mid,
            Record { redo_pic: mid.redo_pic, ..rec },
            info,
            kept,
            h,
        );
    lemma_held_saved(at, info, kept, m);
    lemma_described(info, served, ran.apic, x, m);
    lemma_effected(s, v, x, m, ran, mid, rec, at, info, kept, served, read, syscfg, h, l, pic);
    reveal(handled_effect);
}

/// The exit that hv-virt's `model_exit` gives (`modeled`), which report `m` reports
/// (`reasoned`), is one that `x` and `m` describe (`describes`): `route` has hv handle an MSR
/// access only where the policy covers the MSR, which `model_exit` gives as `Exit::Msr`, and a
/// VMCALL only where hv refuses it, which it gives as `Exit::VmcallRefused`.
proof fn lemma_described(info: ExitInfo, served: Option<CallRegs>, apic: bool, x: Exit, m: Report)
    requires
        modeled(info, served, apic, x),
        reasoned(info, m),
    ensures
        describes(info, served, x, m),
{
    let (g, covered, vmm_window, insn, refused, halt, result, tsc) = choose|
        g: Guest,
        covered: bool,
        vmm_window: bool,
        insn: Seq<u8>,
        refused: bool,
        halt: Option<Halt>,
        result: ApicResult,
        tsc: nat,
    | #[trigger]
        routed(info.exit, apic, x, g, covered, vmm_window, insn, refused, halt, result, tsc);
}

/// The qualification of an access `op` to control register `cr`, as `reported` decodes it: the
/// register in bits 3:0, the kind of access in bits 5:4, and a MOV's general register in bits 11:8.
pub open spec fn qualification(cr: u8, op: CrOp) -> u64 {
    let (kind, gpr) = match op {
        CrOp::Write { gpr } => (0u64, gpr),
        CrOp::Read { gpr } => (1u64, gpr),
        CrOp::Clts => (2u64, 0u8),
        CrOp::Lmsw { .. } => (3u64, 0u8),
    };
    (cr as u64) | (kind << 4u64) | ((gpr as u64) << 8u64)
}

/// A report that reports exit `info` as `reasoned`, `reports` and, for an exception,
/// `reflect_exit::reported` read it: hv-virt's `report` of the exit, with its basic exit reason, a
/// control register access's `qualification`, and an exception's interruption information, error
/// code and payload. Its interruption information has bit 31, the valid bit, set, as every real
/// exception report has, though the premises don't read it.
pub open spec fn witness(info: ExitInfo) -> Report {
    let r = info.report();
    let reason = match info.exit {
        HvExit::Rdpmc => EXIT_RDPMC as nat,
        HvExit::Mwait => EXIT_MWAIT as nat,
        HvExit::Monitor => EXIT_MONITOR as nat,
        HvExit::Getsec => EXIT_GETSEC as nat,
        HvExit::Invd => EXIT_INVD as nat,
        HvExit::Wbinvd => EXIT_WBINVD as nat,
        HvExit::Pause => EXIT_PAUSE as nat,
        _ => 0,
    };
    match info.exit {
        HvExit::CrAccess { cr, op } => Report { qualification: qualification(cr, op) as nat, ..r },
        HvExit::Exception { vector, error_code, payload, software } => Report {
            reason: EXIT_EXCEPTION_OR_NMI as nat,
            qualification: payload as nat,
            interruption_info: 0x8000_0000nat + vector as nat + 0x100 * (if software {
                6nat
            } else {
                3
            }) + (if error_code is Some {
                0x800nat
            } else {
                0
            }),
            interruption_error_code: match error_code {
                Some(code) => code as nat,
                None => 0,
            },
            ..r
        },
        _ => Report { reason, ..r },
    }
}

/// The premises on the report of `lemma_effected_regs` and `switch::reflected`'s aren't vacuous:
/// every well-formed exit that a report can report (`ExitInfo::reportable`), and whose control
/// register, if any, is one of the 16 that a qualification names, has a report that reports it
/// (`witness`). That the backend's report is one is #2787's.
pub proof fn lemma_witness(info: ExitInfo)
    requires
        info.exit.wf(),
        info.reportable(),
        info.exit matches HvExit::CrAccess { cr, .. } ==> cr < 16,
    ensures
        reasoned(info, witness(info)),
        reports(info, witness(info)),
        info.exit is Exception ==> crate::switch::reflect_exit::reported(info, witness(info)),
{
    hv_virt::exit::proofs::lemma_report(info);
    lemma2_to64();
    lemma2_to64_rest();
    if let HvExit::CrAccess { cr, op } = info.exit {
        let (q, c) = (qualification(cr, op), cr as u64);
        let (k, g) = match op {
            CrOp::Write { gpr } => (0u64, gpr as u64),
            CrOp::Read { gpr } => (1u64, gpr as u64),
            CrOp::Clts => (2u64, 0u64),
            CrOp::Lmsw { .. } => (3u64, 0u64),
        };
        assert(mask(3, 0) == 0xf && mask(5, 4) == 0x30 && mask(11, 8) == 0xf00) by (compute);
        assert((q & 0xf) >> 0u64 == c && (q & 0x30) >> 4u64 == k && (q & 0xf00) >> 8u64 == g)
            by (bit_vector)
            requires
                q == c | (k << 4u64) | (g << 8u64),
                c < 16 && k < 4 && g < 16,
        ;
        assert((q as nat) / 1 == q as nat) by (nonlinear_arith);
        lemma_small_mod(q as nat, pow2(64));
        assert(hv_spec::abi::field(q as nat, 0, pow2(64)) == q);
    } else if let HvExit::Exception { vector, error_code, payload, software } = info.exit {
        let m = witness(info);
        let t: int = if software {
            6
        } else {
            3
        };
        let b: int = if error_code is Some {
            1
        } else {
            0
        };
        let i = m.interruption_info as int;
        lemma_fundamental_div_mod_converse(i, 0x100, 0x80_0000 + 8 * b + t, vector as int);
        lemma_fundamental_div_mod_converse(0x80_0000 + 8 * b + t, 8, 0x10_0000 + b, t);
        lemma_fundamental_div_mod_converse(i, 0x800, 0x10_0000 + b, vector as int + 0x100 * t);
        lemma_fundamental_div_mod_converse(0x10_0000 + b, 2, 0x8_0000, b);
        assert(m.interruption_info / 1 == m.interruption_info) by (nonlinear_arith);
        assert(m.qualification / 1 == m.qualification) by (nonlinear_arith);
        assert(m.interruption_error_code / 1 == m.interruption_error_code) by (nonlinear_arith);
        lemma_small_mod(payload as nat, pow2(64));
        if let Some(code) = error_code {
            lemma_small_mod(code as nat, 0x1_0000_0000);
        }
        assert(payload & !0x1_e80fu64 == 0 ==> payload & 0x1_e80fu64 == payload) by (bit_vector);
    }
}

/// `lemma_effected_regs` from the records that `child::serves` and `child::concluded` name: `ran`,
/// which the exit left, `mid`, which the handler left with `h`, and `rec`, which `settle_exit`
/// left.
proof fn lemma_effected<B: ControlBlock>(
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
    served: Option<CallRegs>,
    read: HostRead,
    syscfg: bool,
    h: Handled,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        premised(s, v, m, info, ran, at, syscfg),
        serves(ran, mid, info, served, read, syscfg, h),
        !(h is Vmm),
        settled(ran, mid, rec, at, info, kept, h),
        describes(info, served, x, m),
    ensures
        gives(s, v, x, m, info, at, rec, l, pic),
{
    reveal(serves);
    if info.exit is Hypercall {
        lemma_settled_raise(ran, mid, rec, at, info, kept, 6, None);
        lemma_raised(at, rec, 6, None, l, pic);
    } else {
        assert(describes(info, None, x, m));
        match info.exit {
            HvExit::Msr { msr, write } => {
                lemma_msr(
                    s,
                    v,
                    x,
                    m,
                    ran,
                    mid,
                    rec,
                    at,
                    info,
                    kept,
                    msr,
                    write,
                    read,
                    syscfg,
                    h,
                    l,
                    pic,
                );
            },
            HvExit::Xsetbv => {
                lemma_xsetbv_effected(s, v, x, m, ran, mid, rec, at, info, kept, syscfg, h, l, pic);
            },
            HvExit::CrAccess { cr, op } => {
                lemma_cr(s, v, x, m, ran, mid, rec, at, info, kept, cr, op, syscfg, h, l, pic);
            },
            _ => {
                lemma_own(s, v, x, m, ran, mid, rec, at, info, kept, syscfg, h, l, pic);
            },
        }
    }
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

/// An RDMSR, or a WRMSR if `write`, of `msr` gives its effect (`gives`, `child::msr_handled`).
proof fn lemma_msr<B: ControlBlock>(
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
    msr: u32,
    write: bool,
    read: HostRead,
    syscfg: bool,
    h: Handled,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        premised(s, v, m, info, ran, at, syscfg),
        info.exit == (HvExit::Msr { msr, write }),
        crate::child::msr_handled(ran, mid, info, msr, write, read, syscfg, h),
        !(h is Vmm),
        settled(ran, mid, rec, at, info, kept, h),
        describes(info, None, x, m),
    ensures
        gives(s, v, x, m, info, at, rec, l, pic),
{
    let (g, len) = (ran.block.guest(), info.insn_len);
    if write && msr == IA32_DEBUGCTL && debugctl_ok(edx_eax(g)) {
        lemma_settled_done(ran, mid, rec, at, info, kept, h);
        lemma_debugctl(s, v, at, rec, len, m, l, pic);
    } else if write && msr == IA32_DEBUGCTL || msr == IA32_SPEC_CTRL {
        lemma_settled_raise(ran, mid, rec, at, info, kept, 13, Some(0));
        lemma_refused(s, v, at, rec, msr, write, len, syscfg, m, l, pic);
    } else if answered(msr) {
        lemma_mtrr(s, v, x, m, ran, mid, rec, at, info, kept, msr, write, syscfg, h, l, pic);
    } else {
        lemma_own(s, v, x, m, ran, mid, rec, at, info, kept, syscfg, h, l, pic);
    }
}

/// hv answers no access to IA32_XSS or IA32_PRED_CMD as an MTRR's (`child::mtrr::spec::answered`).
proof fn lemma_not_mtrr()
    ensures
        !answered(IA32_XSS),
        !answered(IA32_PRED_CMD),
{
    reveal(answered);
}

/// `child::mtrr::spec::access` completes or raises #GP(0), keeping the guest, for an MSR that hv
/// answers (`answered`).
proof fn lemma_access(
    g: hv_virt::guest::spec::Guest,
    mtrrs: Seq<u64>,
    limits: crate::vps::policy::Limits,
    msr: u32,
    write: bool,
    len: u8,
    syscfg: bool,
)
    requires
        answered(msr),
    ensures
        ({
            let r = access(g, mtrrs, limits, msr, write, len, syscfg);
            r.2 == Handled::Done || (r.2 == gp() && r.0 == g)
        }),
{
    reveal(answered);
    reveal(access);
}

/// `lemma_msr` for an MTRR, IA32_MTRRCAP or SYSCFG (`child::mtrr_served`).
proof fn lemma_mtrr<B: ControlBlock>(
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
    msr: u32,
    write: bool,
    syscfg: bool,
    h: Handled,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        premised(s, v, m, info, ran, at, syscfg),
        info.exit == (HvExit::Msr { msr, write }),
        answered(msr),
        !(write && msr == IA32_DEBUGCTL),
        msr != IA32_SPEC_CTRL,
        crate::child::mtrr_served(ran, mid, msr, write, info.insn_len, syscfg, h),
        settled(ran, mid, rec, at, info, kept, h),
        describes(info, None, x, m),
    ensures
        gives(s, v, x, m, info, at, rec, l, pic),
{
    let (g, len) = (ran.block.guest(), info.insn_len);
    lemma_access(g, ran.mtrrs@, ran.limits, msr, write, len, syscfg);
    lemma_not_mtrr();
    if h is Done {
        lemma_settled_done(ran, mid, rec, at, info, kept, h);
        if write {
            lemma_mtrr_written(s, v, at, rec, msr, len, syscfg, m, l, pic);
        } else {
            let b = choose|b: B| #[trigger]
                crate::child::spec::msr_answered(
                    ran.block,
                    b,
                    mid.block,
                    read(ran.mtrrs@, msr),
                    len,
                );
            lemma_mtrr_read(s, v, at, Record { block: b, ..at }, rec, msr, len, syscfg, m, l, pic);
        }
    } else {
        assert(mid == Record { block: mid.block, ..ran });
        lemma_settled_raise(ran, mid, rec, at, info, kept, 13, Some(0));
        lemma_refused(s, v, at, rec, msr, write, len, syscfg, m, l, pic);
    }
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
