// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Exits, normalized across backends, and where hv routes them
//! (docs/architecture/exits-and-interrupts.md). These are hv's own exit reasons; the exit
//! messages that hv sends a child's VMM use the TLFS layouts instead (hv-abi).

use vstd::prelude::*;

use crate::event::Injection;
use crate::nested::Rights;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Why a guest exited.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    /// A physical interrupt arrived; it stays pending at the CPU (no acknowledge-on-exit).
    ExternalInterrupt,
    /// An NMI arrived: one of hv's kicks, or one for the root.
    Nmi,
    /// The guest can take the interrupt, or the NMI, that waited for this window.
    InterruptWindow,
    NmiWindow,
    /// The guest timer expired.
    TimerExpired,
    /// A native INIT signal. hv's own INITs and SIPIs are signals of its ICR emulation.
    Init,
    /// The guest triple-faulted (SVM: shutdown).
    TripleFault,
    /// An exception that hv intercepts: its vector, its error code if it pushes one, and the
    /// payload that delivering it records, which the exit leaves out (`reflect`): for #DB, the
    /// debug conditions, active high, in the layout of VMX's pending debug exceptions; for #PF,
    /// the faulting address, for CR2; 0 otherwise. `software` marks INT1, INT3, and INTO, which
    /// exit on the instruction itself, with neither an error code nor a payload.
    Exception { vector: u8, error_code: Option<u32>, payload: u64, software: bool },
    Cpuid,
    Hlt,
    Mwait,
    Monitor,
    Pause,
    Invd,
    /// WBINVD or WBNOINVD.
    Wbinvd,
    Xsetbv,
    /// GETSEC (VMX only; SVM's SKINIT is a virtualization instruction).
    Getsec,
    /// A virtualization instruction other than the hypercall instruction.
    VirtInstruction,
    /// VMCALL (SVM: VMMCALL).
    Hypercall,
    CrAccess { cr: u8, op: CrOp },
    Msr { msr: u32, write: bool },
    /// Port I/O of `size` bytes (1, 2, or 4).
    PortIo { port: u16, size: u8, write: bool, string: bool, rep: bool },
    /// A guest-physical access that the nested tables don't allow (VMX: EPT violation; SVM:
    /// nested page fault).
    NestedFault { gpa: u64, access: Rights },
    /// A malformed nested paging structure (VMX: EPT misconfiguration; SVM: a nested page fault
    /// on a reserved bit).
    NestedMisconfig { gpa: u64 },
    /// An exit that hv never enables, by the backend's reason code.
    Unsupported { reason: u32 },
}

/// The operation of a control-register access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CrOp {
    /// MOV to the register from general register `gpr` (0 RAX, 1 RCX, …, 15 R15).
    Write { gpr: u8 },
    /// MOV from the register to general register `gpr`.
    Read { gpr: u8 },
    /// CLTS (CR0).
    Clts,
    /// LMSW with this source operand (CR0).
    Lmsw { source: u16 },
}

/// An exit and what the backend saved with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitInfo {
    pub exit: Exit,
    /// The length of the instruction that exited, which hv skips when it completes it.
    pub insn_len: u8,
    /// The event whose delivery the exit interrupted, which hv redelivers (`event::plan`).
    pub interrupted: Option<Injection>,
}

/// What hv does with an exit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Disposition {
    /// hv handles it from the VP's own state and its partition's policy, then re-enters.
    Handle,
    /// hv injects its own events that wait (`event::plan`), then re-enters.
    Deliver,
    /// At the root: hv serves its mailbox and pends an NMI that no request explains for the
    /// root, then re-enters.
    Nmi,
    /// The CPU returns to the root: to take a physical interrupt or, as the child's VMM, to handle
    /// the exit, or to inject the event for which it asked for a window.
    ToRoot,
    /// The root's hypercall: hv's dispatcher runs it, or injects #UD if the root's user mode
    /// issued it.
    Hypercall,
    /// hv ignores it and re-enters.
    Drop,
    /// hv resets the platform: the root failed, or hv's tables did, which the proofs rule out.
    Reset,
}

/// Where hv routes `exit` of a root VP (`root`) or a child VP. `covered` tells whether the
/// partition's MSR policy covers the MSR of an MSR exit, and `vmm_window` whether a window exit's
/// window is one that the child's VMM asked for (stage A), with no event of hv's own waiting for
/// it: the VMM owns its events, so the window goes to the VMM.
pub open spec fn spec_route(
    exit: Exit,
    root: bool,
    covered: bool,
    vmm_window: bool,
) -> Disposition {
    match (exit, root) {
        (Exit::InterruptWindow, false) if vmm_window => Disposition::ToRoot,
        (Exit::NmiWindow, false) if vmm_window => Disposition::ToRoot,
        (Exit::InterruptWindow | Exit::NmiWindow | Exit::TimerExpired, _) => Disposition::Deliver,
        (Exit::Init, _) => Disposition::Drop,
        (Exit::NestedMisconfig { .. }, _) => Disposition::Reset,
        (Exit::ExternalInterrupt, true) => Disposition::Drop,
        (Exit::Nmi, true) => Disposition::Nmi,
        (Exit::Hypercall, true) => Disposition::Hypercall,
        (Exit::TripleFault | Exit::Unsupported { .. }, true) => Disposition::Reset,
        (Exit::Msr { .. }, false) if !covered => Disposition::ToRoot,
        (
            Exit::ExternalInterrupt
            | Exit::Nmi
            | Exit::Hypercall
            | Exit::TripleFault
            | Exit::Unsupported { .. }
            | Exit::Hlt
            | Exit::PortIo { .. }
            | Exit::NestedFault { .. },
            false,
        ) => Disposition::ToRoot,
        _ => Disposition::Handle,
    }
}

#[verifier::when_used_as_spec(spec_route)]
pub fn route(exit: Exit, root: bool, covered: bool, vmm_window: bool) -> (d: Disposition)
    ensures
        d == route(exit, root, covered, vmm_window),
{
    match (exit, root) {
        (Exit::InterruptWindow, false) if vmm_window => Disposition::ToRoot,
        (Exit::NmiWindow, false) if vmm_window => Disposition::ToRoot,
        (Exit::InterruptWindow | Exit::NmiWindow | Exit::TimerExpired, _) => Disposition::Deliver,
        (Exit::Init, _) => Disposition::Drop,
        (Exit::NestedMisconfig { .. }, _) => Disposition::Reset,
        (Exit::ExternalInterrupt, true) => Disposition::Drop,
        (Exit::Nmi, true) => Disposition::Nmi,
        (Exit::Hypercall, true) => Disposition::Hypercall,
        (Exit::TripleFault | Exit::Unsupported { .. }, true) => Disposition::Reset,
        (Exit::Msr { .. }, false) if !covered => Disposition::ToRoot,
        (
            Exit::ExternalInterrupt
            | Exit::Nmi
            | Exit::Hypercall
            | Exit::TripleFault
            | Exit::Unsupported { .. }
            | Exit::Hlt
            | Exit::PortIo { .. }
            | Exit::NestedFault { .. },
            false,
        ) => Disposition::ToRoot,
        _ => Disposition::Handle,
    }
}

} // verus!
