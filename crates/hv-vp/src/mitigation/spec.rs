// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The mitigations gate against hv-hwspec's model of branch prediction on AMD's processors
//! (`svm::predict`, model 11; docs/architecture/svm-backend.md, "The speculation mitigations"):
//! the processor as hv's AMD mitigations leave it (`runs`), and a guest's run with hv's steps
//! after it, from VMRUN through the trampoline's mitigations into hv's code (`round`). The gate's
//! lemmas (`proofs`) show what the model then lets the guest's branch training reach in hv, and
//! that whatever else it may reach is a gap that hv names (`Enumerated::gaps`), where it refuses to
//! start or warns (`refusal`). A child's run and the root's differ: the parts that run at each exit
//! protect hv from children, so the trampoline runs them only for a child's (hv-svm's
//! `Cpu::switch`), while IBRS and the IA32_SPEC_CTRL switch cover every guest (svm-backend.md).

use vstd::prelude::*;

use hv_hwspec::bits::bit;
use hv_hwspec::svm::predict::{PredCaps, PredCpu, PredStep};

use super::*;

verus! {

/// The mitigations that `Enumerated::choose` picks for CPU `e`, as its ensures say them, of those
/// that the gate reads.
pub open spec fn chosen(e: Enumerated, m: Mitigations) -> bool {
    &&& m.ibpb == if e.amd() {
        e.leaf8000_0008_ebx & AMD_IBPB != 0
    } else {
        e.leaf7_edx & IBRS_IBPB != 0 || e.leaf8000_0008_ebx & AMD_IBPB != 0
    }
    &&& m.verw == if e.amd() {
        e.tsa()
    } else {
        e.verw_clears()
    }
    &&& m.rsb_fill
    &&& m.auto_ibrs == (e.amd() && e.leaf8000_0021_eax & AMD_AUTO_IBRS != 0)
    &&& m.bp_spec_reduce == (e.srso() && e.leaf8000_0021_eax & AMD_SRSO_MSR_FIX != 0)
    &&& m.lfence_serialize == (e.amd() && e.leaf8000_0021_eax & AMD_LFENCE_SERIALIZING == 0)
    &&& m.ibpb_on_exit == (m.ibpb && (e.retbleed() || e.srso() && !(e.leaf8000_0021_eax
        & AMD_SRSO_MSR_FIX != 0 && e.bp_spec_reduce_set)))
}

/// Processor `cpu` is AMD's CPU `e` as hv runs guests there with mitigations `m`, as model 11
/// sees it:
/// - its CPUID is what `e` enumerates in leaves 80000008H and 80000021H, and its family and model
///   are `e`'s;
/// - PRED_CMD takes SBPB where hv's probe found that it does (`Enumerated::sbpb`);
/// - BP_CFG's BpSpecReduce is set where hv set it and it read back set
///   (`Enumerated::bp_spec_reduce_set`);
/// - the host's EFER sets AIBRSE where `m` turns Automatic IBRS on and it read back set
///   (`Enumerated::auto_ibrs_set`);
/// - DE_CFG's LFENCE bit is set where hv set it and it read back set (`Enumerated::lfence_set`).
///
/// The rest of `cpu` is free: its SVM capabilities, so whether it virtualizes SPEC_CTRL,
/// SPEC_CTRL where a trace starts, DE_CFG2's SuppressBPOnNonBr, and TSA's microcode fix.
pub open spec fn runs(cpu: PredCpu, e: Enumerated, m: Mitigations) -> bool {
    &&& e.amd()
    &&& cpu.cpuid == (PredCaps {
        ebx: e.leaf8000_0008_ebx,
        ext_eax: e.leaf8000_0021_eax,
        ext_ecx: e.leaf8000_0021_ecx,
    })
    &&& cpu.family == e.family()
    &&& cpu.model == e.model()
    &&& e.sbpb ==> cpu.sbpb
    &&& m.bp_spec_reduce && e.bp_spec_reduce_set ==> cpu.bp_spec_reduce
    &&& m.auto_ibrs && e.auto_ibrs_set ==> bit(cpu.host_efer, 21)
    &&& m.lfence_serialize && e.lfence_set ==> cpu.de_cfg_lfence
}

/// hv's IA32_SPEC_CTRL `value` as the MSR holds it (`SpecCtrl::value`), where the CPUs have it.
pub open spec fn host_value(value: SpecCtrl) -> u64 {
    (if value.ibrs {
        SPEC_CTRL_IBRS
    } else {
        0
    }) | (if value.bhi_dis_s {
        SPEC_CTRL_BHI_DIS_S
    } else {
        0
    })
}

/// Step `s` is one of the trampoline's own between its mitigations, at CPL 0 in host mode: a plain
/// instruction, a direct JMP or Jcc, or an LFENCE, none of which pushes on the return address
/// predictor, returns, or writes SPEC_CTRL or PRED_CMD.
pub open spec fn quiet(s: PredStep) -> bool {
    match s {
        PredStep::Plain { cpl } => cpl == 0,
        PredStep::Jump { cpl } => cpl == 0,
        PredStep::Lfence => true,
        _ => false,
    }
}

/// Every step of `x` is quiet.
pub open spec fn all_quiet(x: Seq<PredStep>) -> bool {
    forall|k: int| 0 <= k < x.len() ==> quiet(#[trigger] x[k])
}

/// The trampoline's fill of the return address predictor: 32 direct CALLs at CPL 0 with nonzero
/// displacements, with no RET among them (hv-intrinsics' `svm_enter`).
pub open spec fn fill() -> Seq<PredStep> {
    Seq::new(32, |_k: int| PredStep::Call { cpl: 0, nonzero: true })
}

/// The steps that hv's trampoline runs after a guest's #VMEXIT, before hv's first return or
/// indirect branch, with mitigations `m` (hv-intrinsics' `svm_enter`): its own quiet steps, `a` to
/// `d`; the write of hv's IA32_SPEC_CTRL, `host`, where the CPU has the MSR (`msr`); and after a
/// child's exit (`child`), IBPB, where `m` takes it after exits, and the fill, last. After the
/// root's, the switch turns both off (hv-svm's `Cpu::switch`).
pub open spec fn exit(
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    msr: bool,
    host: u64,
    child: bool,
) -> Seq<PredStep> {
    let write = if msr {
        seq![PredStep::WrSpecCtrl { v: host }]
    } else {
        Seq::empty()
    };
    let ibpb = if child && m.ibpb_on_exit {
        seq![PredStep::WrPredCmd { v: 1 }]
    } else {
        Seq::empty()
    };
    let fill = if child {
        fill()
    } else {
        Seq::empty()
    };
    a + write + b + ibpb + c + fill + d
}

/// Step `s` may run in a guest: any but VMRUN, which hv intercepts, and #VMEXIT, which ends the
/// run.
pub open spec fn guest_step(s: PredStep) -> bool {
    !(s is Vmrun) && !(s is Vmexit)
}

/// Step `s` is one of hv's after the trampoline: at CPL 0, and not VMRUN, #VMEXIT, or a write of
/// SPEC_CTRL, which only the trampoline writes.
pub open spec fn hv_step(s: PredStep) -> bool {
    match s {
        PredStep::Branch { cpl, .. } => cpl == 0,
        PredStep::Call { cpl, .. } => cpl == 0,
        PredStep::Jump { cpl } => cpl == 0,
        PredStep::Plain { cpl } => cpl == 0,
        PredStep::Verw { cpl, .. } => cpl == 0,
        PredStep::WrPredCmd { .. } => true,
        PredStep::Lfence => true,
        _ => false,
    }
}

/// A guest's run and hv's steps after it: VMRUN with the guest's SPEC_CTRL `g`, the guest's steps
/// `guest`, #VMEXIT, the trampoline's steps after it, `x`, and hv's steps `host`.
pub open spec fn round(g: u64, guest: Seq<PredStep>, x: Seq<PredStep>, host: Seq<PredStep>) -> Seq<
    PredStep,
> {
    seq![PredStep::Vmrun { guest_spec_ctrl: g }] + guest + seq![PredStep::Vmexit] + x + host
}

/// The steps of a round have their kinds: the guest's may run in a guest, the trampoline's are
/// the quiet ones between its mitigations, and hv's are hv's.
pub open spec fn round_wf(
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    host: Seq<PredStep>,
) -> bool {
    &&& forall|k: int| 0 <= k < guest.len() ==> guest_step(#[trigger] guest[k])
    &&& all_quiet(a) && all_quiet(b) && all_quiet(c) && all_quiet(d)
    &&& forall|k: int| 0 <= k < host.len() ==> hv_step(#[trigger] host[k])
}

/// The round of a guest's run, a child's (`child`) or the root's, with VMRUN's `g`, on a CPU with
/// hv's mitigations `m` and hv's IA32_SPEC_CTRL `value`: the guest's steps, the trampoline's after
/// the #VMEXIT, with its own quiet steps `a` to `d` (`exit`), and hv's after that.
pub open spec fn trace(
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    value: SpecCtrl,
    host: Seq<PredStep>,
    child: bool,
) -> Seq<PredStep> {
    round(g, guest, exit(a, b, c, d, m, value.msr, host_value(value), child), host)
}

/// Where the trampoline's write of hv's IA32_SPEC_CTRL is in a round (`trace`): after VMRUN, the
/// guest's steps, the #VMEXIT, and `a`.
pub open spec fn write_at(guest: Seq<PredStep>, a: Seq<PredStep>) -> int {
    (guest.len() + 2 + a.len()) as int
}

/// Where the trampoline's IBPB is in a child's round, where `m` takes it after exits: after the
/// write of hv's IA32_SPEC_CTRL, where the CPU has it (`msr`), and `b`.
pub open spec fn ibpb_at_exit(
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    msr: bool,
) -> int {
    write_at(guest, a) + (if msr {
        1int
    } else {
        0int
    }) + b.len()
}

/// Where the trampoline's fill starts in a child's round (`child`): after the IBPB, where `m`
/// takes it, and `c`. In the root's, which has neither, that's where `d` starts.
pub open spec fn fill_at(
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    m: Mitigations,
    msr: bool,
    child: bool,
) -> int {
    ibpb_at_exit(guest, a, b, msr) + (if child && m.ibpb_on_exit {
        1int
    } else {
        0int
    }) + c.len()
}

/// Where hv's steps start in a round: after the fill, in a child's (`child`), and `d`.
pub open spec fn hv_at(
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    msr: bool,
    child: bool,
) -> int {
    fill_at(guest, a, b, c, m, msr, child) + (if child {
        32int
    } else {
        0int
    }) + d.len()
}

/// hv's steps before a guest's VMRUN with the guest's SPEC_CTRL `g`, on a CPU with hv's
/// mitigations `m`: its own, `pre`, then, before a child's (`child`), VERW, with a memory operand,
/// where `m` takes it, last before VMRUN (hv-intrinsics' `svm_enter`, hv-svm's `Cpu::switch`).
pub open spec fn entry(pre: Seq<PredStep>, m: Mitigations, g: u64, child: bool) -> Seq<PredStep> {
    let verw = if child && m.verw {
        seq![PredStep::Verw { cpl: 0, mem: true }]
    } else {
        Seq::empty()
    };
    pre + verw + seq![PredStep::Vmrun { guest_spec_ctrl: g }]
}

/// DispatchVp's IBPB on a partition change, between two guests' runs, where `m` takes IBPB.
pub open spec fn change_ibpb(m: Mitigations) -> Seq<PredStep> {
    if m.ibpb {
        seq![PredStep::WrPredCmd { v: 1 }]
    } else {
        Seq::empty()
    }
}

/// A partition change on one CPU, between two guests' runs, the root's or a child's, either way:
/// a guest's round (`trace`, a child's if `child`), with hv's steps `h1` after the trampoline's,
/// then DispatchVp's IBPB (`change_ibpb`), which hv takes on both directions of each dispatch, hv's
/// steps `h2`, and the next guest's entry (`entry`, with VMRUN's `g2`, a child's if `child2`), of
/// another partition, and its steps `next`.
pub open spec fn change(
    g: u64,
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    value: SpecCtrl,
    h1: Seq<PredStep>,
    h2: Seq<PredStep>,
    g2: u64,
    next: Seq<PredStep>,
    child: bool,
    child2: bool,
) -> Seq<PredStep> {
    trace(g, guest, a, b, c, d, m, value, h1 + change_ibpb(m), child) + entry(h2, m, g2, child2)
        + next
}

/// Where DispatchVp's IBPB is in a partition change (`change`): after hv's steps `h1`.
pub open spec fn change_at(
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    msr: bool,
    h1: Seq<PredStep>,
    child: bool,
) -> int {
    hv_at(guest, a, b, c, d, m, msr, child) + h1.len()
}

/// Where the next guest's VMRUN is in a partition change: after DispatchVp's IBPB, hv's steps
/// `h2`, and VERW, where `m` takes it before a child's (`child2`).
pub open spec fn next_at(
    guest: Seq<PredStep>,
    a: Seq<PredStep>,
    b: Seq<PredStep>,
    c: Seq<PredStep>,
    d: Seq<PredStep>,
    m: Mitigations,
    msr: bool,
    h1: Seq<PredStep>,
    h2: Seq<PredStep>,
    child: bool,
    child2: bool,
) -> int {
    change_at(guest, a, b, c, d, m, msr, h1, child) + (if m.ibpb {
        1int
    } else {
        0int
    }) + h2.len() + (if child2 && m.verw {
        1int
    } else {
        0int
    })
}

} // verus!
