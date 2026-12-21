// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Branch prediction under AMD's speculation controls (§3.2.9, §15.37.1), for one thread of a
//! processor that runs hv and its guests: which earlier branches may steer the prediction of a
//! later indirect branch, given SPEC_CTRL's IBRS as the host and the guest write it, across VMRUN
//! and #VMEXIT, and IBPB; where the return address predictor may predict a RET to return; where
//! branch type confusion affects the processor, at which instructions an earlier branch's training
//! may make it speculate; under SRSO, where an earlier branch's training may make it predict a RET
//! to return; which of hv's VMRUNs may let a guest infer, by Transient Scheduler Attacks (TSA),
//! data that the host left behind; and which instructions may execute before an earlier one
//! retires, which a dispatch-serializing LFENCE settles. AMD-only: VMX code doesn't use it.
//!
//! The model is a trace of the steps that matter, in program order (`PredStep`): every instruction
//! that the thread runs, each kind its own step (indirect branches and RETs, direct CALLs, other
//! direct branches, writes of SPEC_CTRL and PRED_CMD, VERW, LFENCE, VMRUN, and the rest), and every
//! #VMEXIT. Each step's mode comes from the trace: guest mode after a VMRUN until the next #VMEXIT
//! (`guest_at`). A branch is in a more privileged prediction mode in host mode at CPL 0 to 2, and
//! in a less privileged one at CPL 3 or in guest mode (§3.2.9). *Strict:* that's narrower than
//! §3.2.9's "CPL 0-2 or Host mode", which overlaps its less privileged mode, and it still covers
//! predictions that a guest trains against hv's own branches.
//!
//! `may_steer` is permissive: an earlier branch may steer a later indirect JMP or CALL unless IBRS
//! prevents it (§3.2.9):
//! - a host-mode write of 1 to IBRS starts a window: branches in a less privileged mode before
//!   the write don't steer indirect ones in a more privileged mode after it, while IBRS stays in
//!   effect. A #VMEXIT starts no window, so where IBRS is already 1, the host writes 1 again.
//!   *Strict:* a guest's write of IBRS starts none either;
//! - with IBRS always on (Fn8000_0008_EBX[16]) and IBRS in effect from the earlier branch to the
//!   later one, less privileged branches don't steer more privileged ones;
//! - with Same Mode IBRS (Fn8000_0008_EBX[19]) and IBRS in effect at the later branch, no earlier
//!   branch steers it.
//!
//! *Reading:* the earlier branch may be any branch, a direct CALL, JMP, or Jcc, or a RET, as well
//! as an indirect JMP or CALL, and these protections cover its training as they do an indirect
//! branch's: §3.2.9's IBRS and IBPB act on the predictions that indirect branches use, and BTC §5
//! says that IBRS stops speculation at the predicted target of any instruction decoded as an
//! indirect branch, whatever type was predicted. All three need IBRS itself (Fn8000_0008_EBX[14]).
//! A WRMSR that sets a reserved bit of SPEC_CTRL faults and isn't a step (§3.2.9); one that sets
//! IBRS where the processor doesn't report it sets no reserved bit, and may complete without IBRS's
//! protection, which none of the three credits there. Automatic IBRS protects on its own (§3.1.7):
//! with the host's EFER.AIBRSE set, on a processor that supports it (Fn8000_0021_EAX[8]), less
//! privileged branches don't steer indirect branches at host CPL 0, whatever SPEC_CTRL holds.
//! *Reading:* §3.1.7 gives processes at CPL 0 "IBRS protection" without saying from which branches,
//! and with no write to start a window; the model takes it as IBRS always on gives it, from every
//! earlier branch in a less privileged mode. The host's EFER is the same at every host-mode step,
//! since VMRUN saves it and #VMEXIT restores it (§15.5.1, §15.6), and hv sets AIBRSE before the
//! trace and doesn't change it.
//!
//! A prediction barrier protects on its own too (§3.2.9): a host-mode write of PRED_CMD that sets
//! IBPB (bit 0) on a processor with IBPB (Fn8000_0008_EBX[12]), or SBPB (bit 7) on one that takes
//! SBPB, keeps every branch before it from steering an indirect JMP or CALL after it, in any mode.
//! *Strict:* a guest's write is no barrier. A write of 1 to a reserved bit of PRED_CMD faults, and
//! so, a reading, does a write of SBPB on a processor that doesn't take it, which CPUID reports
//! where it does (Fn8000_0021_EAX[27]) but may leave out where microcode added SBPB
//! (`pred_cmd_faults`).
//!
//! The return address predictor predicts where a RET returns from the CALLs before it, whichever
//! mode they ran in (`may_return`), unless one of these comes between them (§3.2.9): an IBPB or
//! SBPB, on a processor with IBPB_RET (Fn8000_0008_EBX[30]); or, without ERAPS
//! (Fn8000_0021_EAX[24]), a fill: 32 CALLs with nonzero displacements and no RET among them. With
//! ERAPS, a RET doesn't return where a CALL in the other mode, host or guest, pushed. Without
//! IBPB_RET, the predictor keeps its entries across an IBPB or SBPB, so a fill before one doesn't
//! cover what's pushed between them. *Strict:* the model doesn't track the predictor's depth, so
//! any earlier CALL may supply a RET's prediction; with ERAPS a fill clears nothing, since the
//! predictor may hold more than 32 entries there; and the clear that Automatic IBRS adds at #VMEXIT
//! without ERAPS (§3.1.7), which doesn't say whose EFER decides it, ERAPS's other clears (MOV CR3,
//! INVPCID, and implicit TLB invalidations), and the case that SMEP spares are left out.
//!
//! Branch type confusion (AMD's BTC whitepaper, revision 3.0, §2 and §3): the branch target buffer
//! may predict, at an instruction, a branch of another type than the instruction's, or a branch
//! where there's none, with a target that an earlier branch trained, and an affected processor may
//! speculate at that target. `may_mistarget` is permissive: on a processor that BTC affects, any
//! earlier branch's training may make it speculate at a predicted target at any later instruction,
//! in any mode, unless a host-mode IBPB comes between them, which on an affected processor flushes
//! all of the branch target buffer's information (§4, §6.1.2), or the later instruction isn't a
//! branch and DE_CFG2's SuppressBPOnNonBr is set on a Zen 2 processor, which the paper's appendix
//! lists by model (§6.2.1). BTC affects a processor unless it reports BTC_NO (Fn8000_0008_EBX[29])
//! or is of family 19h, which §8 says BTC doesn't affect though it doesn't report BTC_NO. *Strict:*
//! every other family without BTC_NO counts as affected, and IBRS's protection of indirect branches
//! against it (§5) isn't credited. Where BTC doesn't apply, only indirect branches, direct branches
//! at their encoded targets or a Jcc's fall-through, and RETs that the return address predictor
//! feeds speculate at a predicted target (§8), which `may_steer` and `may_return` cover.
//!
//! Speculative Return Stack Overflow (SRSO; AMD's SRSO whitepaper, revision 2.0, §3 to §5): branch
//! type predictions that an earlier branch trained may steer the prediction of a later
//! instruction's branch type, and so, the model reads, make the processor push a return address on
//! the return address predictor there, for a later RET to return to. `may_srso` is permissive: a
//! RET may be predicted to return where such a push at an instruction between it and the training
//! branch put, if that entry survives to the RET as a CALL's would (`may_return`'s clears, fill,
//! and ERAPS), unless SRSO's protections shield the instruction from the training branch, or a
//! host-mode IBPB that clears branch type predictions comes between them. Only these protections
//! shield an instruction from SRSO: SRSO_NO (Fn8000_0021_EAX[29]) shields every instruction; with
//! SRSO_USER_KERNEL_NO (EAX[30]), training at host CPL 3 doesn't reach host CPL 0; and with
//! SRSO_MSR_FIX (EAX[31]) and BP_CFG's BpSpecReduce set, guest training doesn't reach host mode
//! (§3). An IBPB clears branch type predictions where the processor reports IBPB_BRTYPE (EAX[28])
//! (§4), on Zen and Zen 2, which §5 lists by model, and on Zen 3 and Zen 4 with AMD-SB-7005's
//! microcode, which also adds SBPB (§5). *Reading:* a family-19h processor whose PRED_CMD takes
//! SBPB has that microcode. *Strict:* the push may happen at any instruction, in any mode; it
//! outlives the redirect that corrects the prediction, and only the return address predictor's own
//! rules drop it, so an IBPB keeps it unless the processor has IBPB_RET; and SBPB clears no branch
//! type predictions.
//!
//! Transient Scheduler Attacks (AMD's TSA whitepaper, revision 3.0, §2 to §6): a load that
//! completes falsely may hand dependent instructions stale data from the L1 data cache or the store
//! queue, whose timing a guest may observe. `tsa_exposed` is permissive: at a VMRUN on a processor
//! that TSA affects, the guest may infer data that the host left there, unless the step just before
//! the VMRUN is a host-mode VERW at CPL 0 with a memory operand, on a processor whose VERW clears
//! what TSA reads (§5). That's a processor that reports VERW_CLEAR (Fn8000_0021_EAX[5]), or one of
//! family 19h with AMD's fixing microcode, which family 19h never reports (§6). TSA affects
//! processors of family 19h and later, unless they report TSA_SQ_NO and TSA_L1_NO
//! (Fn8000_0021_ECX[1] and [2]) and, outside family 19h, which TSA-FILL doesn't affect, TSA_FILL_NO
//! (ECX[7]); earlier families it doesn't affect (§6). *Strict:* only a VERW right before the VMRUN
//! counts, every family from 19h on counts as affected unless its bits say otherwise, and outside
//! family 19h a processor needs VERW_CLEAR. Which VMRUNs need the VERW is hv's design: it runs one
//! before a child's, and the root's are left as they are.
//!
//! Dispatch serializing (§7.6.3, §7.6.4): a dispatch-serializing instruction keeps the next
//! instruction from executing until it and every instruction before it have retired, so nothing
//! after it runs, even speculatively, before a mispredicted branch before it resolves.
//! `may_overlap` is permissive: a later instruction may execute before an earlier one retires,
//! unless a dispatch-serializing step comes at or after the earlier one and before the later one.
//! The model credits two kinds: an LFENCE, where it's dispatch serializing, on a processor that
//! reports LFenceAlwaysSerializing (Fn8000_0021_EAX[2]) or whose DE_CFG (MSR C001_1029h) bit 1
//! reads back set, per AMD's "Software Techniques for Managing Speculation", revision 3.8.22, G-2,
//! paraphrased; and a write of SPEC_CTRL or PRED_CMD, which §3.2.9 makes dispatch serializing.
//! *Strict:* other serializing instructions, and RDTSCP, aren't credited.
//!
//! IBRS is in effect as SPEC_CTRL holds it (§15.37.1): with SPEC_CTRL virtualization, the host's
//! copy in host mode, and in guest mode the OR of the host's copy and the guest's, which VMRUN
//! loads from the VMCB and the guest's writes update; without it, the one MSR that both write.
//! *Reading:* §15.37.1 gives the OR "for most guests", naming SNP-active guests with BTB isolation
//! as the exception; the model reads it as every guest that isn't SNP-active, the only ones that
//! hv runs, so that a window or IBRS always on may carry across a guest's run.
//!
//! `may_steer` covers prediction for indirect JMPs and CALLs, the `Branch` steps that aren't RETs,
//! from any branch's training, `may_return` the return address predictor, and `may_mistarget`
//! branch type confusion where it applies; the model shows nothing about any other prediction. Left
//! out: RETs' predictions from elsewhere than the return address predictor, which IBRS doesn't
//! cover, so that `may_steer` allows them; the bound that an early redirect puts on how far BTC's
//! speculation goes (§3), which the trace can't express; SRSO's other effects than through the
//! return address predictor, and how the processor picks the address that it pushes; Automatic IBRS
//! for processes at CPL 0 in guest mode, which hv doesn't rely on; SNP-active guests, which hv
//! doesn't run; ERAPS's virtualization controls, which `svm::vmrun` keeps clear; TSA across SMT
//! threads, at idle states, and from kernel to user, and §3.2's view that TSA-SQ is unlikely from
//! host to guest, which the model doesn't credit; and other threads, so STIBP too: with SMT off,
//! hv's default, hv parks sibling threads for good, and with SMT on, the model says nothing of a
//! thread's sibling.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
use crate::svm::caps::SvmCaps;
#[cfg(verus_only)]
use crate::svm::caps::spec_ctrl_virt;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// What CPUID reports of the speculation controls that the model uses, in Fn8000_0008_EBX,
/// Fn8000_0021_EAX, and Fn8000_0021_ECX.
pub struct PredCaps {
    /// Fn8000_0008_EBX.
    pub ebx: u32,
    /// Fn8000_0021_EAX.
    pub ext_eax: u32,
    /// Fn8000_0021_ECX.
    pub ext_ecx: u32,
}

/// VERW_CLEAR (Fn8000_0021_EAX bit 5): the memory form of VERW clears what TSA reads (TSA §6).
pub open spec fn verw_clear(pc: PredCaps) -> bool {
    bit(pc.ext_eax as u64, 5)
}

/// TSA_SQ_NO (Fn8000_0021_ECX bit 1): TSA-SQ doesn't affect the processor (TSA §6).
pub open spec fn tsa_sq_no(pc: PredCaps) -> bool {
    bit(pc.ext_ecx as u64, 1)
}

/// TSA_L1_NO (Fn8000_0021_ECX bit 2): TSA-L1 doesn't affect the processor (TSA §6).
pub open spec fn tsa_l1_no(pc: PredCaps) -> bool {
    bit(pc.ext_ecx as u64, 2)
}

/// LFenceAlwaysSerializing (Fn8000_0021_EAX bit 2): LFENCE is always dispatch serializing (§7.6.3,
/// §7.6.4).
pub open spec fn lfence_always_serializing(pc: PredCaps) -> bool {
    bit(pc.ext_eax as u64, 2)
}

/// TSA_FILL_NO (Fn8000_0021_ECX bit 7): TSA-FILL doesn't affect the processor (TSA §6).
pub open spec fn tsa_fill_no(pc: PredCaps) -> bool {
    bit(pc.ext_ecx as u64, 7)
}

/// Automatic IBRS support (Fn8000_0021_EAX bit 8): EFER's AIBRSE bit (§3.1.7, §3.2.9).
pub open spec fn auto_ibrs_supported(pc: PredCaps) -> bool {
    bit(pc.ext_eax as u64, 8)
}

/// Whether a WRMSR of EFER with `v` faults for setting AIBRSE (bit 21) on a processor without
/// Automatic IBRS: setting an enable bit for a feature that the processor doesn't support raises
/// #GP(0) (§3.1.7).
pub open spec fn aibrse_faults(pc: PredCaps, v: u64) -> bool {
    bit(v, 21) && !auto_ibrs_supported(pc)
}

/// IBRS support (Fn8000_0008_EBX bit 14): SPEC_CTRL's bit 0 (§3.2.9).
pub open spec fn ibrs_supported(pc: PredCaps) -> bool {
    bit(pc.ebx as u64, 14)
}

/// IBRS always on (Fn8000_0008_EBX bit 16): IBRS set once keeps less privileged indirect branches
/// from steering more privileged ones, without writes at each transition (§3.2.9).
pub open spec fn ibrs_always_on(pc: PredCaps) -> bool {
    bit(pc.ebx as u64, 16)
}

/// Same Mode IBRS (Fn8000_0008_EBX bit 19): with IBRS set, no earlier indirect branch steers an
/// indirect branch, whatever its mode and whether it came before or after IBRS was set (§3.2.9).
pub open spec fn ibrs_same_mode(pc: PredCaps) -> bool {
    bit(pc.ebx as u64, 19)
}

/// BTC_NO (Fn8000_0008_EBX bit 29): branch type confusion doesn't affect the processor (BTC §8).
pub open spec fn btc_no(pc: PredCaps) -> bool {
    bit(pc.ebx as u64, 29)
}

/// IBPB support (Fn8000_0008_EBX bit 12): PRED_CMD's bit 0 (§3.2.9).
pub open spec fn ibpb_supported(pc: PredCaps) -> bool {
    bit(pc.ebx as u64, 12)
}

/// IBPB_RET (Fn8000_0008_EBX bit 30): IBPB and SBPB also clear the return address predictor
/// (§3.2.9).
pub open spec fn ibpb_ret(pc: PredCaps) -> bool {
    bit(pc.ebx as u64, 30)
}

/// ERAPS (Fn8000_0021_EAX bit 24), Enhanced Return Address Predictor Security: return addresses
/// that CALLs push in host mode aren't used in guest mode, and the other way round (§3.2.9).
pub open spec fn eraps(pc: PredCaps) -> bool {
    bit(pc.ext_eax as u64, 24)
}

/// IBPB_BRTYPE (Fn8000_0021_EAX bit 28): IBPB also clears all branch type predictions (§3.2.9;
/// SRSO §4).
pub open spec fn ibpb_brtype(pc: PredCaps) -> bool {
    bit(pc.ext_eax as u64, 28)
}

/// SRSO_NO (Fn8000_0021_EAX bit 29): SRSO doesn't affect the processor (SRSO §3).
pub open spec fn srso_no(pc: PredCaps) -> bool {
    bit(pc.ext_eax as u64, 29)
}

/// SRSO_USER_KERNEL_NO (Fn8000_0021_EAX bit 30): SRSO doesn't affect the processor across the
/// user/kernel boundary, CPL 3's training reaching no branch type prediction at CPL 0 (SRSO §3).
pub open spec fn srso_user_kernel_no(pc: PredCaps) -> bool {
    bit(pc.ext_eax as u64, 30)
}

/// SRSO_MSR_FIX (Fn8000_0021_EAX bit 31): BP_CFG's BpSpecReduce mitigates SRSO across the
/// guest/host boundary (SRSO §3).
pub open spec fn srso_msr_fix(pc: PredCaps) -> bool {
    bit(pc.ext_eax as u64, 31)
}

/// SBPB, as CPUID reports it (Fn8000_0021_EAX bit 27): PRED_CMD's bit 7 (§3.2.9).
pub open spec fn sbpb_supported(pc: PredCaps) -> bool {
    bit(pc.ext_eax as u64, 27)
}

/// The processor that a trace runs on: its SVM capabilities, for SPEC_CTRL virtualization
/// (`svm::caps::spec_ctrl_virt`), what CPUID reports of its speculation controls, SPEC_CTRL where
/// the trace starts, the host's EFER, whether it takes SBPB, its family and model, whether
/// DE_CFG2's SuppressBPOnNonBr and BP_CFG's BpSpecReduce are set, whether its microcode has AMD's
/// fix for TSA, and whether DE_CFG's bit 1 reads back set, which makes LFENCE dispatch serializing.
pub struct PredCpu {
    pub caps: SvmCaps,
    pub cpuid: PredCaps,
    pub spec_ctrl: u64,
    /// The host's EFER, the same at every host-mode step: VMRUN saves it and #VMEXIT restores it
    /// (§15.5.1, §15.6; `svm::regs::vmexit_overwrites`).
    pub host_efer: u64,
    /// Whether PRED_CMD takes SBPB (bit 7): where CPUID reports SBPB (`sbpb_supported`), and maybe
    /// where it doesn't, on a processor whose microcode added it, which only a write shows.
    pub sbpb: bool,
    /// The processor's family, as CPUID Fn0000_0001_EAX gives it: the base family, plus the
    /// extended family where the base family is Fh.
    pub family: u32,
    /// Whether DE_CFG2's SuppressBPOnNonBr (MSR C001_10E3h, bit 1) is set: on Zen 2, the decoder
    /// then ignores the branch predictions made at instructions that aren't branches (BTC §6.2.1).
    pub suppress_nobr: bool,
    /// The processor's model, as CPUID Fn0000_0001_EAX gives it: the base model, plus the
    /// extended model, shifted left by 4, where the base family is Fh.
    pub model: u32,
    /// Whether BP_CFG's BpSpecReduce (MSR C001_102Eh, bit 4) is set (SRSO §3).
    pub bp_spec_reduce: bool,
    /// Whether the processor's microcode has AMD's fix for TSA, with which a VERW clears what TSA
    /// reads: outside family 19h the processor reports it through VERW_CLEAR, but one of family
    /// 19h never does (TSA §6).
    pub tsa_fixed: bool,
    /// Whether DE_CFG's bit 1 (MSR C001_1029h) reads back set, which makes LFENCE dispatch
    /// serializing (AMD's speculation guidance, G-2): hv reads it back after it sets it, since an
    /// outer hypervisor may drop the write.
    pub de_cfg_lfence: bool,
}

/// Whether Automatic IBRS is on for the host: the processor supports it, and the host's EFER sets
/// AIBRSE (bit 21) (§3.1.7).
pub open spec fn auto_ibrs_on(cpu: PredCpu) -> bool {
    auto_ibrs_supported(cpu.cpuid) && bit(cpu.host_efer, 21)
}

/// A step of one thread that matters to indirect branch prediction, in program order.
pub enum PredStep {
    /// An indirect JMP or CALL, or with `ret` a RET, at CPL `cpl`, in the mode that the trace puts
    /// it in (`guest_at`).
    Branch { cpl: u8, ret: bool },
    /// A WRMSR of SPEC_CTRL (MSR 048h) with `v` that completed, in the trace's mode at that step: a
    /// write of 1 to a reserved bit faults (§3.2.9).
    WrSpecCtrl { v: u64 },
    /// A WRMSR of PRED_CMD (MSR 049h) with `v` that completed, in the trace's mode at that step
    /// (`pred_cmd_faults`).
    WrPredCmd { v: u64 },
    /// A direct CALL at CPL `cpl`, with a nonzero displacement if `nonzero`.
    Call { cpl: u8, nonzero: bool },
    /// A direct JMP or Jcc at CPL `cpl`.
    Jump { cpl: u8 },
    /// An instruction at CPL `cpl` that the other steps don't stand for: one that isn't a branch,
    /// or a far branch, which the predictor never predicts taken (BTC Table 1).
    Plain { cpl: u8 },
    /// A VERW at CPL `cpl`, with a memory operand if `mem` (TSA §5).
    Verw { cpl: u8, mem: bool },
    /// An LFENCE.
    Lfence,
    /// A VMRUN that enters the guest, whose VMCB's SPEC_CTRL field (2E0h) is `guest_spec_ctrl`.
    Vmrun { guest_spec_ctrl: u64 },
    /// A #VMEXIT.
    Vmexit,
}

/// Whether step `k` of trace `tr` runs in guest mode: a VMRUN comes before it, with no #VMEXIT
/// since. The trace starts in host mode.
pub open spec fn guest_at(tr: Seq<PredStep>, k: int) -> bool
    decreases k,
{
    if k <= 0 {
        false
    } else if k > tr.len() {
        guest_at(tr, tr.len() as int)
    } else {
        match tr[k - 1] {
            PredStep::Vmrun { .. } => true,
            PredStep::Vmexit => false,
            _ => guest_at(tr, k - 1),
        }
    }
}

/// The host's SPEC_CTRL before step `k`, its copy with SPEC_CTRL virtualization: the value of the
/// last write in host mode, or `init`.
pub open spec fn host_spec_ctrl(tr: Seq<PredStep>, init: u64, k: int) -> u64
    decreases k,
{
    if k <= 0 {
        init
    } else if k > tr.len() {
        host_spec_ctrl(tr, init, tr.len() as int)
    } else {
        match tr[k - 1] {
            PredStep::WrSpecCtrl { v } => if !guest_at(tr, k - 1) {
                v
            } else {
                host_spec_ctrl(tr, init, k - 1)
            },
            _ => host_spec_ctrl(tr, init, k - 1),
        }
    }
}

/// The guest's copy of SPEC_CTRL before step `k`, with SPEC_CTRL virtualization: what the last
/// VMRUN loaded, unless a guest-mode write since replaced it (§15.37.1).
pub open spec fn guest_spec_ctrl(tr: Seq<PredStep>, k: int) -> u64
    decreases k,
{
    if k <= 0 {
        0
    } else if k > tr.len() {
        guest_spec_ctrl(tr, tr.len() as int)
    } else {
        match tr[k - 1] {
            PredStep::Vmrun { guest_spec_ctrl: g } => g,
            PredStep::WrSpecCtrl { v } => if guest_at(tr, k - 1) {
                v
            } else {
                guest_spec_ctrl(tr, k - 1)
            },
            _ => guest_spec_ctrl(tr, k - 1),
        }
    }
}

/// SPEC_CTRL before step `k` without SPEC_CTRL virtualization: the value of the last write, in
/// either mode, or `init`.
pub open spec fn msr_spec_ctrl(tr: Seq<PredStep>, init: u64, k: int) -> u64
    decreases k,
{
    if k <= 0 {
        init
    } else if k > tr.len() {
        msr_spec_ctrl(tr, init, tr.len() as int)
    } else {
        match tr[k - 1] {
            PredStep::WrSpecCtrl { v } => v,
            _ => msr_spec_ctrl(tr, init, k - 1),
        }
    }
}

/// Whether IBRS (SPEC_CTRL bit 0) is in effect at step `k` on processor `cpu` (§15.37.1): with
/// SPEC_CTRL virtualization, the host's copy in host mode and the OR of the two copies in guest
/// mode; without it, the MSR.
pub open spec fn ibrs_in_effect(cpu: PredCpu, tr: Seq<PredStep>, k: int) -> bool {
    let v = if !spec_ctrl_virt(cpu.caps) {
        msr_spec_ctrl(tr, cpu.spec_ctrl, k)
    } else if guest_at(tr, k) {
        host_spec_ctrl(tr, cpu.spec_ctrl, k) | guest_spec_ctrl(tr, k)
    } else {
        host_spec_ctrl(tr, cpu.spec_ctrl, k)
    };
    bit(v, 0)
}

/// Whether step `k` is an indirect JMP or CALL, not a RET.
pub open spec fn indirect(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && match tr[k] {
        PredStep::Branch { ret, .. } => !ret,
        _ => false,
    }
}

/// Whether step `k` is a branch in a more privileged prediction mode: host mode, CPL 0 to 2.
pub open spec fn more_privileged(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && match tr[k] {
        PredStep::Branch { cpl, .. } => !guest_at(tr, k) && cpl <= 2,
        _ => false,
    }
}

/// Whether step `k` is a branch in a less privileged prediction mode, CPL 3 or guest mode: an
/// indirect branch or a RET, a direct CALL, or another direct branch.
pub open spec fn less_privileged(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && match tr[k] {
        PredStep::Branch { cpl, .. } => guest_at(tr, k) || cpl == 3,
        PredStep::Call { cpl, .. } => guest_at(tr, k) || cpl == 3,
        PredStep::Jump { cpl } => guest_at(tr, k) || cpl == 3,
        _ => false,
    }
}

/// Whether step `w` is a host-mode write of 1 to IBRS, which starts a window (§3.2.9).
pub open spec fn arms_ibrs(tr: Seq<PredStep>, w: int) -> bool {
    0 <= w < tr.len() && !guest_at(tr, w) && match tr[w] {
        PredStep::WrSpecCtrl { v } => bit(v, 0),
        _ => false,
    }
}

/// Whether a window keeps step `i` from steering step `j`: a host-mode write of 1 to IBRS comes
/// between them, and IBRS stays in effect from that write to `j`.
pub open spec fn ibrs_window(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    exists|w: int|
        #![trigger arms_ibrs(tr, w)]
        i < w < j && arms_ibrs(tr, w) && forall|k: int|
            w < k <= j ==> #[trigger] ibrs_in_effect(cpu, tr, k)
}

/// Whether IBRS is in effect at every step from `i` to `j`.
pub open spec fn ibrs_throughout(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    forall|k: int| i <= k <= j ==> #[trigger] ibrs_in_effect(cpu, tr, k)
}

/// Whether IBRS keeps branch `i` from steering indirect branch `j` on a processor with IBRS
/// (§3.2.9): a window between them, for a less privileged `i` and a more privileged `j`; IBRS
/// always on, for those, with IBRS in effect throughout; or Same Mode IBRS, with IBRS in effect at
/// `j`.
pub open spec fn ibrs_protects(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    &&& ibrs_supported(cpu.cpuid)
    &&& {
        ||| less_privileged(tr, i) && more_privileged(tr, j) && ibrs_window(cpu, tr, i, j)
        ||| ibrs_always_on(cpu.cpuid) && less_privileged(tr, i) && more_privileged(tr, j)
            && ibrs_throughout(cpu, tr, i, j)
        ||| ibrs_same_mode(cpu.cpuid) && ibrs_in_effect(cpu, tr, j)
    }
}

/// Whether step `k` is a branch in host mode at CPL 0.
pub open spec fn host_cpl0(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && match tr[k] {
        PredStep::Branch { cpl, .. } => !guest_at(tr, k) && cpl == 0,
        _ => false,
    }
}

/// Whether Automatic IBRS keeps branch `i` from steering indirect branch `j` (§3.1.7):
/// it's on for the host, `i` is less privileged, and `j` runs in host mode at CPL 0, whatever
/// SPEC_CTRL holds.
pub open spec fn auto_ibrs_protects(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    auto_ibrs_on(cpu) && less_privileged(tr, i) && host_cpl0(tr, j)
}

/// Whether step `k` is a prediction barrier (§3.2.9): a host-mode write of PRED_CMD that sets IBPB
/// (bit 0) on a processor with IBPB, or SBPB (bit 7) on one that takes it. *Strict:* a guest's
/// write is none.
pub open spec fn barrier(cpu: PredCpu, tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && !guest_at(tr, k) && match tr[k] {
        PredStep::WrPredCmd { v } => {
            ||| bit(v, 0) && ibpb_supported(cpu.cpuid)
            ||| bit(v, 7) && cpu.sbpb
        },
        _ => false,
    }
}

/// Whether a prediction barrier comes between steps `i` and `j`, which keeps every branch before it
/// from steering an indirect JMP or CALL after it (§3.2.9).
pub open spec fn barrier_between(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    exists|k: int| i < k < j && #[trigger] barrier(cpu, tr, k)
}

/// Whether IBRS, Automatic IBRS, or a prediction barrier keeps branch `i` from steering indirect
/// branch `j`.
pub open spec fn protects(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    ||| ibrs_protects(cpu, tr, i, j)
    ||| auto_ibrs_protects(cpu, tr, i, j)
    ||| barrier_between(cpu, tr, i, j)
}

/// Whether the prediction that branch `i` trained may steer the prediction of branch `j`, a later
/// one, on processor `cpu`: unless `j` is an indirect JMP or CALL and IBRS, Automatic IBRS, or a
/// prediction barrier keeps `i` from steering it (`protects`), it may. *Reading:* `i` may be any
/// branch (`trains`), and the protections cover its training as they do an indirect branch's.
pub open spec fn may_steer(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    &&& 0 <= i < j < tr.len()
    &&& trains(tr, i) && tr[j] is Branch
    &&& !(indirect(tr, j) && protects(cpu, tr, i, j))
}

/// Whether step `s` writes SPEC_CTRL with IBRS clear.
pub open spec fn clears_ibrs(s: PredStep) -> bool {
    match s {
        PredStep::WrSpecCtrl { v } => !bit(v, 0),
        _ => false,
    }
}

/// Whether a WRMSR of PRED_CMD with `v` faults (#GP(0)) on processor `cpu`: it writes 1 to a
/// reserved bit, 63:8 or 6:1 (§3.2.9, Figure 3-14), or, a reading, to SBPB's bit 7 where PRED_CMD
/// doesn't take SBPB, the bit being reserved there. *Strict:* the APM doesn't say when PRED_CMD
/// exists, and a WRMSR to an MSR that doesn't faults (Vol. 3, WRMSR), so the model counts it as
/// there only where the processor reports IBPB or PRED_CMD takes SBPB, and has every other write
/// fault.
pub open spec fn pred_cmd_faults(cpu: PredCpu, v: u64) -> bool {
    ||| v & !0x81u64 != 0
    ||| bit(v, 7) && !cpu.sbpb
    ||| !ibpb_supported(cpu.cpuid) && !cpu.sbpb
}

/// Whether step `k` may push a return address on the return address predictor: a direct CALL, or
/// an indirect JMP or CALL, which the trace doesn't tell apart.
pub open spec fn pushes(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && match tr[k] {
        PredStep::Call { .. } => true,
        PredStep::Branch { ret, .. } => !ret,
        _ => false,
    }
}

/// Whether step `k` is a RET.
pub open spec fn is_ret(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && match tr[k] {
        PredStep::Branch { ret, .. } => ret,
        _ => false,
    }
}

/// Whether step `k` clears the return address predictor: a prediction barrier on a processor with
/// IBPB_RET (§3.2.9), but no other. *Strict:* the clear that Automatic IBRS adds at #VMEXIT
/// without ERAPS (§3.1.7) isn't counted, since §3.1.7 doesn't say whose EFER decides it.
pub open spec fn clears_rap(cpu: PredCpu, tr: Seq<PredStep>, k: int) -> bool {
    barrier(cpu, tr, k) && ibpb_ret(cpu.cpuid)
}

/// Whether step `k` is a direct CALL with a nonzero displacement.
pub open spec fn fill_call(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && match tr[k] {
        PredStep::Call { nonzero, .. } => nonzero,
        _ => false,
    }
}

/// The number of direct CALLs with nonzero displacements among steps `a` to `b - 1`.
pub open spec fn fill_calls(tr: Seq<PredStep>, a: int, b: int) -> nat
    decreases b - a,
{
    if b <= a {
        0
    } else {
        fill_calls(tr, a, b - 1) + if fill_call(tr, b - 1) {
            1nat
        } else {
            0nat
        }
    }
}

/// Whether steps `a` to `b - 1` fill the return address predictor: 32 direct CALLs with nonzero
/// displacements among them, and no RET, which clears it without ERAPS (§3.2.9).
pub open spec fn rap_filled(tr: Seq<PredStep>, a: int, b: int) -> bool {
    &&& 0 <= a <= b <= tr.len()
    &&& forall|k: int| a <= k < b ==> !#[trigger] is_ret(tr, k)
    &&& fill_calls(tr, a, b) >= 32
}

/// Whether a step between `c` and `r` clears the return address predictor.
pub open spec fn rap_cleared(cpu: PredCpu, tr: Seq<PredStep>, c: int, r: int) -> bool {
    exists|k: int| c < k < r && #[trigger] clears_rap(cpu, tr, k)
}

/// Whether steps between `c` and `r` fill the return address predictor.
pub open spec fn rap_filled_between(tr: Seq<PredStep>, c: int, r: int) -> bool {
    exists|a: int, b: int| c < a && b <= r && #[trigger] rap_filled(tr, a, b)
}

/// Whether the return address predictor may predict RET `r` to return where step `c`, an earlier
/// CALL, pushed, on processor `cpu` (§3.2.9): it may, unless a step between them clears the
/// predictor (`rap_cleared`), or, without ERAPS, steps between them fill it
/// (`rap_filled_between`), or, with ERAPS, `c` and `r` run in different modes.
pub open spec fn may_return(cpu: PredCpu, tr: Seq<PredStep>, c: int, r: int) -> bool {
    &&& 0 <= c < r < tr.len()
    &&& pushes(tr, c) && is_ret(tr, r)
    &&& !rap_cleared(cpu, tr, c, r)
    &&& !(!eraps(cpu.cpuid) && rap_filled_between(tr, c, r))
    &&& !(eraps(cpu.cpuid) && guest_at(tr, c) != guest_at(tr, r))
}

/// Whether processor `cpu` is Zen 2, as the BTC paper's appendix lists it by model: family 17h,
/// models 30h to 4Fh, 60h to 7Fh, and A0h to AFh.
pub open spec fn zen2(cpu: PredCpu) -> bool {
    &&& cpu.family == 0x17
    &&& 0x30 <= cpu.model <= 0x4f || 0x60 <= cpu.model <= 0x7f || 0xa0 <= cpu.model <= 0xaf
}

/// Whether branch type confusion may affect processor `cpu` (BTC §2, §8): it doesn't report
/// BTC_NO, and isn't of family 19h, which BTC doesn't affect though it doesn't report BTC_NO.
/// *Strict:* every other family without BTC_NO counts as affected.
pub open spec fn btc_affected(cpu: PredCpu) -> bool {
    !btc_no(cpu.cpuid) && cpu.family != 0x19
}

/// Whether step `k` is a branch, whose execution trains the branch target buffer: an indirect
/// branch or a RET, a direct CALL, or another direct branch.
pub open spec fn trains(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && (tr[k] is Branch || tr[k] is Call || tr[k] is Jump)
}

/// Whether step `k` is an instruction that isn't a branch: a write of SPEC_CTRL or PRED_CMD, a
/// VERW, an LFENCE, a VMRUN, or another one.
pub open spec fn non_branch(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && (tr[k] is Plain || tr[k] is WrSpecCtrl || tr[k] is WrPredCmd
        || tr[k] is Verw || tr[k] is Lfence || tr[k] is Vmrun)
}

/// Whether step `k` is a host-mode IBPB: a write of PRED_CMD that sets IBPB (bit 0), on a
/// processor with IBPB.
pub open spec fn ibpb_at(cpu: PredCpu, tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && !guest_at(tr, k) && ibpb_supported(cpu.cpuid) && match tr[k] {
        PredStep::WrPredCmd { v } => bit(v, 0),
        _ => false,
    }
}

/// Whether a host-mode IBPB comes between steps `i` and `j`.
pub open spec fn ibpb_between(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    exists|k: int| i < k < j && #[trigger] ibpb_at(cpu, tr, k)
}

/// Whether, by branch type confusion, the training of branch `i` may make processor `cpu` speculate
/// at a predicted target when it reaches instruction `j`, a later one (BTC §2, §3, Table 2): on a
/// processor that BTC affects, it may, in any mode, unless a host-mode IBPB comes between them,
/// which flushes all of the branch target buffer's information there (§4, §6.1.2), or `j` isn't a
/// branch and SuppressBPOnNonBr is set on a Zen 2 processor (§6.2.1).
pub open spec fn may_mistarget(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    &&& 0 <= i < j < tr.len()
    &&& trains(tr, i) && !(tr[j] is Vmexit)
    &&& btc_affected(cpu)
    &&& !ibpb_between(cpu, tr, i, j)
    &&& !(non_branch(tr, j) && cpu.suppress_nobr && zen2(cpu))
}

/// Whether processor `cpu` is Zen or Zen 2, as SRSO §5 lists them by model: family 17h, models
/// 00h to 2Fh and 50h to 5Fh (Zen), and 30h to 4Fh, 60h to 7Fh, and A0h to AFh (Zen 2).
pub open spec fn zen_or_zen2(cpu: PredCpu) -> bool {
    cpu.family == 0x17 && (cpu.model <= 0x7f || 0xa0 <= cpu.model <= 0xaf)
}

/// Whether an IBPB on processor `cpu` also clears branch type predictions (SRSO §4, §5): it
/// reports IBPB_BRTYPE; it's Zen or Zen 2, whose IBPB does without reporting it; or it's of family
/// 19h, Zen 3 or Zen 4, and takes SBPB, which AMD-SB-7005's microcode adds with that IBPB.
/// *Reading:* PRED_CMD's taking SBPB shows that microcode.
pub open spec fn ibpb_clears_types(cpu: PredCpu) -> bool {
    ||| ibpb_brtype(cpu.cpuid)
    ||| zen_or_zen2(cpu)
    ||| cpu.family == 0x19 && cpu.sbpb
}

/// Whether step `k`, one that carries a CPL, runs at CPL `cpl` in host mode. *Strict:* the writes
/// of SPEC_CTRL and PRED_CMD, LFENCE, VMRUN, and #VMEXIT carry none, so they never count.
pub open spec fn host_at_cpl(tr: Seq<PredStep>, k: int, cpl: u8) -> bool {
    0 <= k < tr.len() && !guest_at(tr, k) && match tr[k] {
        PredStep::Branch { cpl: c, .. } => c == cpl,
        PredStep::Call { cpl: c, .. } => c == cpl,
        PredStep::Jump { cpl: c } => c == cpl,
        PredStep::Plain { cpl: c } => c == cpl,
        PredStep::Verw { cpl: c, .. } => c == cpl,
        _ => false,
    }
}

/// Whether SRSO's protections keep the training of step `i` from steering the branch type
/// predicted at step `p` (SRSO §3): the processor reports SRSO_NO; `i` runs at host CPL 3 and
/// `p` at host CPL 0, with SRSO_USER_KERNEL_NO; or `i` runs in guest mode and `p` in host mode,
/// with SRSO_MSR_FIX and BpSpecReduce set.
pub open spec fn srso_shields(cpu: PredCpu, tr: Seq<PredStep>, i: int, p: int) -> bool {
    ||| srso_no(cpu.cpuid)
    ||| srso_user_kernel_no(cpu.cpuid) && host_at_cpl(tr, i, 3) && host_at_cpl(tr, p, 0)
    ||| srso_msr_fix(cpu.cpuid) && cpu.bp_spec_reduce && guest_at(tr, i) && !guest_at(tr, p)
}

/// Whether a host-mode IBPB that clears branch type predictions comes between steps `i` and `p`.
pub open spec fn types_cleared(cpu: PredCpu, tr: Seq<PredStep>, i: int, p: int) -> bool {
    ibpb_clears_types(cpu) && ibpb_between(cpu, tr, i, p)
}

/// Whether the return address predictor may still predict RET `r` to return where step `p`
/// pushed a return address: unless a step between them clears the predictor, steps between them
/// fill it without ERAPS, or, with ERAPS, `p` and `r` run in different modes.
pub open spec fn rap_keeps(cpu: PredCpu, tr: Seq<PredStep>, p: int, r: int) -> bool {
    &&& !rap_cleared(cpu, tr, p, r)
    &&& !(!eraps(cpu.cpuid) && rap_filled_between(tr, p, r))
    &&& !(eraps(cpu.cpuid) && guest_at(tr, p) != guest_at(tr, r))
}

/// Whether, by SRSO, the training of branch `i` may make the processor predict RET `r`, a later
/// one, to return where `i`'s training led it to push at instruction `p`, between them (SRSO §3,
/// §4): it may, unless SRSO's protections shield `p` from `i`, or a host-mode IBPB that clears
/// branch type predictions comes between `i` and `p`, or the return address predictor drops the
/// push before `r` (`rap_keeps`). The push outlives the redirect that corrects the prediction at
/// `p`, and an IBPB after it, unless the processor has IBPB_RET.
pub open spec fn may_srso(cpu: PredCpu, tr: Seq<PredStep>, i: int, p: int, r: int) -> bool {
    &&& 0 <= i < p < r < tr.len()
    &&& trains(tr, i) && !(tr[p] is Vmexit) && is_ret(tr, r)
    &&& !srso_shields(cpu, tr, i, p)
    &&& !types_cleared(cpu, tr, i, p)
    &&& rap_keeps(cpu, tr, p, r)
}

/// Whether TSA may affect processor `cpu` (TSA §6): it's of family 19h or later, unless it reports
/// TSA_SQ_NO, TSA_L1_NO, and, outside family 19h, which TSA-FILL doesn't affect, TSA_FILL_NO.
/// Earlier families TSA doesn't affect. *Strict:* every family from 19h on counts.
pub open spec fn tsa_affected(cpu: PredCpu) -> bool {
    &&& cpu.family >= 0x19
    &&& !(tsa_sq_no(cpu.cpuid) && tsa_l1_no(cpu.cpuid) && (cpu.family == 0x19 || tsa_fill_no(
        cpu.cpuid,
    )))
}

/// Whether a VERW at CPL 0 with a memory operand clears what TSA reads on processor `cpu` (TSA §5,
/// §6): it reports VERW_CLEAR, or it's of family 19h with the fixing microcode, which family 19h
/// never reports.
pub open spec fn verw_clears(cpu: PredCpu) -> bool {
    verw_clear(cpu.cpuid) || (cpu.family == 0x19 && cpu.tsa_fixed)
}

/// Whether the step just before step `v` is a host-mode VERW at CPL 0 with a memory operand.
pub open spec fn verw_before(tr: Seq<PredStep>, v: int) -> bool {
    1 <= v <= tr.len() && !guest_at(tr, v - 1) && match tr[v - 1] {
        PredStep::Verw { cpl, mem } => cpl == 0 && mem,
        _ => false,
    }
}

/// Whether VMRUN `v` may let the guest infer, by TSA, data that the host left in what TSA reads
/// (TSA §2, §3): on a processor that TSA affects, it may, unless the step just before it is a
/// host-mode VERW at CPL 0 with a memory operand on a processor whose VERW clears what TSA reads
/// (§5). *Strict:* only a VERW right before the VMRUN counts.
pub open spec fn tsa_exposed(cpu: PredCpu, tr: Seq<PredStep>, v: int) -> bool {
    &&& 0 <= v < tr.len() && tr[v] is Vmrun
    &&& tsa_affected(cpu)
    &&& !(verw_clears(cpu) && verw_before(tr, v))
}

/// Whether LFENCE is dispatch serializing on processor `cpu`: it reports LFenceAlwaysSerializing,
/// or DE_CFG's bit 1 reads back set (§7.6.3; AMD's speculation guidance, G-2).
pub open spec fn lfence_serializes(cpu: PredCpu) -> bool {
    lfence_always_serializing(cpu.cpuid) || cpu.de_cfg_lfence
}

/// Whether step `k` is dispatch serializing: an LFENCE where LFENCE is, or a write of SPEC_CTRL or
/// PRED_CMD (§3.2.9, §7.6.4).
pub open spec fn dispatch_serializing(cpu: PredCpu, tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && match tr[k] {
        PredStep::Lfence => lfence_serializes(cpu),
        PredStep::WrSpecCtrl { .. } => true,
        PredStep::WrPredCmd { .. } => true,
        _ => false,
    }
}

/// Whether step `b` may execute, speculatively too, before step `a`, an earlier one, retires: it
/// may, unless a dispatch-serializing step comes at or after `a` and before `b`, which keeps the
/// next instruction from executing until it and every instruction before it have retired (§7.6.4).
pub open spec fn may_overlap(cpu: PredCpu, tr: Seq<PredStep>, a: int, b: int) -> bool {
    &&& 0 <= a < b < tr.len()
    &&& !exists|s: int| a <= s < b && #[trigger] dispatch_serializing(cpu, tr, s)
}

} // verus!
