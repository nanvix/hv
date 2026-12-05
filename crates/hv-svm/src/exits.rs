// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What an exit means to hv (V8; docs/architecture/svm-control-blocks.md, "Exits"). The backend
//! reads what #VMEXIT reported: the exits that aren't intercepted instructions decode from the
//! exit code and EXITINFO (`decode`); for an intercepted instruction, whose bytes it decodes
//! (`insn`), it either completes it itself, as VMX would have run it natively, raises the fault
//! that it would have raised, delivers the event that it would have raised past it, or reports the
//! interface's exit, which hv's handlers take as on VMX.
//!
//! The completions are hooks, one file each, which keep the contract that `spec::handled` states:
//! - `cr`: MOV to and from CR0, CR4, and CR8, CLTS, LMSW, and SMSW (V8b, against hv-hwspec's
//!   `svm::cr`);
//! - `msr`: RDMSR and WRMSR, IA32_EFER's included (V8c);
//! - `vmmcall`: VMMCALL, the root's hypercall (V8c).
//!
//! Until those land, each hook reports what VMX would: its exit, or for a CR access, which VMX
//! runs natively unless it changes an owned bit, a refusal.

use hv_virt::event::Injection;
use hv_virt::exit::Exit;
use vstd::prelude::*;

pub mod cr;
pub mod decode;
pub mod insn;
pub mod msr;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod vmmcall;

verus! {

/// What the backend made of an intercepted instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Handled {
    /// The backend completed the instruction as the processor would have, and retired it
    /// (`Block::complete_insn`): the run path enters the guest again, after a gate check, without
    /// an exit.
    Completed,
    /// The interface's exit, which hv's handlers take as on VMX, with the guest's state as the
    /// exit left it.
    Exit(Exit),
    /// The instruction faults, as natively: the guest's state stays as the exit left it, RIP at the
    /// instruction, and the backend delivers the exception at its next entry, or reports it as
    /// interrupted if the gate holds that entry back (V9, V10).
    Raise { vector: u8, error_code: Option<u32> },
    /// The instruction raises this event natively, where hv's interface reports no exit, and the
    /// backend delivers it, as the processor would have: the guest's state stays as the exit left
    /// it, RIP at the instruction, and the run path makes the event the plan's injection and
    /// enters again, whose delivery takes RIP past the instruction (V9c). ICEBP's #DB, where the
    /// block doesn't intercept #DB, is one.
    Deliver(Injection),
    /// v0 doesn't support the instruction here: the backend puts back the state from before the
    /// entry and reports an unsupported exit, as for a failed check.
    Unsupported,
}

} // verus!
