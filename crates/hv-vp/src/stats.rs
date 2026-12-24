// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Where hv's exit statistics count each kind of exit that SVM's backend reports (docs/abi.md,
//! "Diagnostics"): at the basic exit reason that VMX gives the same kind of exit (SDM Vol. 3D,
//! Appendix C), so that Stats' exits scope means the same on either backend, and at `EXIT_OTHER`
//! for a kind that VMX has no reason for. VMX's backend counts its own raw basic reason instead,
//! which is finer for the instructions that it reports as `VirtInstruction` and the exits that it
//! reports as `Unsupported`, so only SVM's instance of hv's `Backend::stats_reason` calls this.

use hv_abi_verus::diag::EXIT_OTHER;
use hv_virt::exit::Exit;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use spec::vmx_reason;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// SVM's VMEXIT_INVALID (-1), a VMRUN that its consistency checks refused, which the backend
/// reports as `Exit::Unsupported` with the exit code's low 32 bits.
pub const VMEXIT_INVALID: u32 = u32::MAX;

/// The index at which hv counts exit `exit` of SVM's backend: the basic exit reason that VMX gives
/// the same kind of exit, VMEXIT_INVALID at VM-entry failure's (33), and `EXIT_OTHER` for the kinds
/// that VMX has none for: the SVM instructions and RDPRU (`VirtInstruction`), and the exits that hv
/// doesn't support. None for an entry that the gate held back (`Exit::Gated`), which never reached
/// the processor, and which hv doesn't count on either backend.
pub fn svm_reason(exit: Exit) -> (r: Option<usize>)
    ensures
        (r is None) == (exit is Gated),
        r matches Some(i) ==> i <= EXIT_OTHER,
        r == vmx_reason(exit),
{
    match exit {
        Exit::Nmi | Exit::Exception { .. } | Exit::MachineCheck { entry: false } => Some(0),
        Exit::ExternalInterrupt => Some(1),
        Exit::TripleFault => Some(2),
        Exit::Init => Some(3),
        Exit::InterruptWindow => Some(7),
        Exit::NmiWindow => Some(8),
        Exit::Cpuid => Some(10),
        Exit::Getsec => Some(11),
        Exit::Hlt => Some(12),
        Exit::Invd => Some(13),
        Exit::Rdpmc => Some(15),
        Exit::Hypercall => Some(18),
        Exit::CrAccess { .. } => Some(28),
        Exit::PortIo { .. } => Some(30),
        Exit::Msr { write, .. } => Some(
            if write {
                32
            } else {
                31
            },
        ),
        Exit::Mwait => Some(36),
        Exit::Monitor => Some(39),
        Exit::Pause => Some(40),
        Exit::MachineCheck { entry: true } => Some(41),
        Exit::NestedFault { .. } => Some(48),
        Exit::NestedMisconfig { .. } => Some(49),
        Exit::TimerExpired => Some(52),
        Exit::Wbinvd => Some(54),
        Exit::Xsetbv => Some(55),
        Exit::Unsupported { reason } => Some(
            if reason == VMEXIT_INVALID {
                33
            } else {
                EXIT_OTHER
            },
        ),
        Exit::VirtInstruction => Some(EXIT_OTHER),
        Exit::Gated => None,
    }
}

} // verus!
