// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::diag::EXIT_OTHER;
use hv_hwspec::vmx::exit_info::*;
use hv_virt::exit::Exit;
use vstd::prelude::*;

use super::VMEXIT_INVALID;

verus! {

/// The basic exit reason that VMX gives the kind of exit `exit` (SDM Vol. 3D, Appendix C), as
/// hv-hwspec names it: VM-entry failure's invalid guest state for VMEXIT_INVALID, `EXIT_OTHER` for
/// a kind that VMX has no reason for, and None for an entry that the gate held back.
pub open spec fn vmx_reason(exit: Exit) -> Option<usize> {
    match exit {
        Exit::Nmi | Exit::Exception { .. } | Exit::MachineCheck { entry: false } => Some(
            EXIT_EXCEPTION_OR_NMI as usize,
        ),
        Exit::ExternalInterrupt => Some(EXIT_EXTERNAL_INTERRUPT as usize),
        Exit::TripleFault => Some(EXIT_TRIPLE_FAULT as usize),
        Exit::Init => Some(EXIT_INIT as usize),
        Exit::InterruptWindow => Some(EXIT_INTERRUPT_WINDOW as usize),
        Exit::NmiWindow => Some(EXIT_NMI_WINDOW as usize),
        Exit::Cpuid => Some(EXIT_CPUID as usize),
        Exit::Getsec => Some(EXIT_GETSEC as usize),
        Exit::Hlt => Some(EXIT_HLT as usize),
        Exit::Invd => Some(EXIT_INVD as usize),
        Exit::Rdpmc => Some(EXIT_RDPMC as usize),
        Exit::Hypercall => Some(EXIT_VMCALL as usize),
        Exit::CrAccess { .. } => Some(EXIT_CR_ACCESS as usize),
        Exit::PortIo { .. } => Some(EXIT_IO_INSTRUCTION as usize),
        Exit::Msr { write, .. } => Some(
            if write {
                EXIT_WRMSR as usize
            } else {
                EXIT_RDMSR as usize
            },
        ),
        Exit::Mwait => Some(EXIT_MWAIT as usize),
        Exit::Monitor => Some(EXIT_MONITOR as usize),
        Exit::Pause => Some(EXIT_PAUSE as usize),
        Exit::MachineCheck { entry: true } => Some(EXIT_MACHINE_CHECK as usize),
        Exit::NestedFault { .. } => Some(EXIT_EPT_VIOLATION as usize),
        Exit::NestedMisconfig { .. } => Some(EXIT_EPT_MISCONFIG as usize),
        Exit::TimerExpired => Some(EXIT_PREEMPTION_TIMER as usize),
        Exit::Wbinvd => Some(EXIT_WBINVD as usize),
        Exit::Xsetbv => Some(EXIT_XSETBV as usize),
        Exit::Unsupported { reason } => Some(
            if reason == VMEXIT_INVALID {
                EXIT_INVALID_GUEST_STATE as usize
            } else {
                EXIT_OTHER
            },
        ),
        Exit::VirtInstruction => Some(EXIT_OTHER),
        Exit::Gated => None,
    }
}

} // verus!
