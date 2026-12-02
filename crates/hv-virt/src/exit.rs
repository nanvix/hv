// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Exits, normalized across backends (docs/architecture/exits-and-interrupts.md). These are hv's
//! own exit reasons; the exit messages that hv sends a child's VMM use the TLFS layouts instead
//! (hv-abi).

use vstd::prelude::*;

use crate::event::Injection;
use crate::nested::Rights;

#[cfg(verus_keep_ghost)]
pub mod spec;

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
    /// An exception that hv intercepts, with its error code if it pushes one.
    Exception { vector: u8, error_code: Option<u32> },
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

} // verus!
