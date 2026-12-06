// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Indirect branch prediction under AMD's speculation controls (§3.2.9, §15.37.1), for one thread
//! of a processor that runs hv and its guests: which earlier branches may steer the prediction of
//! a later indirect branch, given SPEC_CTRL's IBRS as the host and the guest write it, across
//! VMRUN and #VMEXIT. AMD-only: VMX code doesn't use it.
//!
//! The model is a trace of the steps that matter, in program order (`PredStep`). Each step's mode
//! comes from the trace: guest mode after a VMRUN until the next #VMEXIT (`guest_at`). A branch
//! is in a more privileged prediction mode in host mode at CPL 0 to 2, and in a less privileged one
//! at CPL 3 or in guest mode (§3.2.9). *Strict:* that's narrower than §3.2.9's "CPL 0-2 or Host
//! mode", which overlaps its less privileged mode, and it still covers predictions that a guest
//! trains against hv's own branches.
//!
//! `may_steer` is permissive: an earlier branch may steer a later indirect JMP or CALL unless IBRS
//! prevents it (§3.2.9):
//! - a host-mode write of 1 to IBRS starts a window: indirect branches in a less privileged mode
//!   before the write don't steer those in a more privileged mode after it, while IBRS stays in
//!   effect. A #VMEXIT starts no window, so where IBRS is already 1, the host writes 1 again.
//!   *Strict:* a guest's write of IBRS starts none either;
//! - with IBRS always on (Fn8000_0008_EBX[16]) and IBRS in effect from the earlier branch to the
//!   later one, less privileged branches don't steer more privileged ones;
//! - with Same Mode IBRS (Fn8000_0008_EBX[19]) and IBRS in effect at the later branch, no earlier
//!   indirect branch steers it.
//!
//! All three need IBRS itself (Fn8000_0008_EBX[14]). A WRMSR that sets a reserved bit of SPEC_CTRL
//! faults and isn't a step (§3.2.9); one that sets IBRS where the processor doesn't report it sets
//! no reserved bit, and may complete without IBRS's protection, which none of the three credits
//! there. Automatic IBRS protects on its own (§3.1.7): with the host's EFER.AIBRSE set, on a
//! processor that supports it (Fn8000_0021_EAX[8]), less privileged indirect branches don't steer
//! those at host CPL 0, whatever SPEC_CTRL holds. *Reading:* §3.1.7 gives processes at CPL 0 "IBRS
//! protection" without saying from which branches, and with no write to start a window; the model
//! takes it as IBRS always on gives it, from every earlier indirect branch in a less privileged
//! mode. The host's EFER is the same at every host-mode step, since VMRUN saves it and #VMEXIT
//! restores it (§15.5.1, §15.6), and hv sets AIBRSE before the trace and doesn't change it.
//!
//! IBRS is in effect as SPEC_CTRL holds it (§15.37.1): with SPEC_CTRL virtualization, the host's
//! copy in host mode, and in guest mode the OR of the host's copy and the guest's, which VMRUN
//! loads from the VMCB and the guest's writes update; without it, the one MSR that both write.
//! *Reading:* §15.37.1 gives the OR "for most guests", naming SNP-active guests with BTB isolation
//! as the exception; the model reads it as every guest that isn't SNP-active, the only ones that
//! hv runs, so that a window or IBRS always on may carry across a guest's run.
//!
//! The model covers training and prediction by indirect JMPs and CALLs alone, the `Branch` steps
//! other than RETs, so it shows nothing about any other step. Left out: RETs, which IBRS doesn't
//! cover, as the steered branch or as the earlier one, so that `may_steer` allows them; branch type
//! confusion, where the predictor takes a direct branch or another instruction for an indirect
//! branch or a RET, which a return-predictor fill's direct CALLs may meet on processors without
//! BTC_NO; the return address predictor, and the clearing of it that Automatic IBRS adds at #VMEXIT
//! without ERAPS, and IBPB with IBPB_BRTYPE, which follow as a model of their own; Automatic IBRS
//! for processes at CPL 0 in guest mode, which hv doesn't rely on; SNP-active guests, which hv
//! doesn't run; and other threads, so STIBP too: SMT is off, and hv parks sibling threads for good.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
use crate::svm::caps::SvmCaps;
#[cfg(verus_only)]
use crate::svm::caps::spec_ctrl_virt;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// What CPUID reports of the speculation controls that the model uses, in Fn8000_0008_EBX and
/// Fn8000_0021_EAX.
pub struct PredCaps {
    /// Fn8000_0008_EBX.
    pub ebx: u32,
    /// Fn8000_0021_EAX.
    pub ext_eax: u32,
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

/// The processor that a trace runs on: its SVM capabilities, for SPEC_CTRL virtualization
/// (`svm::caps::spec_ctrl_virt`), what CPUID reports of its speculation controls, SPEC_CTRL where
/// the trace starts, and the host's EFER.
pub struct PredCpu {
    pub caps: SvmCaps,
    pub cpuid: PredCaps,
    pub spec_ctrl: u64,
    /// The host's EFER, the same at every host-mode step: VMRUN saves it and #VMEXIT restores it
    /// (§15.5.1, §15.6; `svm::regs::vmexit_overwrites`).
    pub host_efer: u64,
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

/// Whether step `k` is a branch in a less privileged prediction mode: CPL 3, or guest mode.
pub open spec fn less_privileged(tr: Seq<PredStep>, k: int) -> bool {
    0 <= k < tr.len() && match tr[k] {
        PredStep::Branch { cpl, .. } => guest_at(tr, k) || cpl == 3,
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

/// Whether IBRS keeps indirect branch `i` from steering indirect branch `j` on a processor with
/// IBRS (§3.2.9): a window between them, for a less privileged `i` and a more privileged `j`; IBRS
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

/// Whether Automatic IBRS keeps indirect branch `i` from steering indirect branch `j` (§3.1.7):
/// it's on for the host, `i` is less privileged, and `j` runs in host mode at CPL 0, whatever
/// SPEC_CTRL holds.
pub open spec fn auto_ibrs_protects(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    auto_ibrs_on(cpu) && less_privileged(tr, i) && host_cpl0(tr, j)
}

/// Whether IBRS or Automatic IBRS keeps indirect branch `i` from steering indirect branch `j`.
pub open spec fn protects(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    ibrs_protects(cpu, tr, i, j) || auto_ibrs_protects(cpu, tr, i, j)
}

/// Whether the prediction that branch `i` trained may steer the prediction of branch `j`, a later
/// one, on processor `cpu`: unless both are indirect JMPs or CALLs and IBRS or Automatic IBRS
/// keeps `i` from steering `j` (`protects`), it may.
pub open spec fn may_steer(cpu: PredCpu, tr: Seq<PredStep>, i: int, j: int) -> bool {
    &&& 0 <= i < j < tr.len()
    &&& tr[i] is Branch && tr[j] is Branch
    &&& !(indirect(tr, i) && indirect(tr, j) && protects(cpu, tr, i, j))
}

/// Whether step `s` writes SPEC_CTRL with IBRS clear.
pub open spec fn clears_ibrs(s: PredStep) -> bool {
    match s {
        PredStep::WrSpecCtrl { v } => !bit(v, 0),
        _ => false,
    }
}

} // verus!
