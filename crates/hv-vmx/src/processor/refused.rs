// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the processor keeps of the exit with which its last entry ended unsupported (`Refused`,
//! `Cpu::refused`): why, and the exit's raw fields, as the VMCS reported them, which the decoder
//! reduces to an exit reason, and a put-back leaves no trace of in the block. hv logs the root's
//! as it stops (`Refused`'s line).

use core::fmt;

use vstd::prelude::*;

use crate::run;

#[cfg(test)]
mod tests;

verus! {

/// Why an entry ended with an unsupported exit after an exit that reached the processor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The decoder reported the exit as unsupported (`exits::decode`): an exit reason that hv
    /// doesn't take, or a delivery that the exit interrupted and that hv can't redeliver.
    Reported,
    /// The decoder took the exit as an access to CR0 or CR4, which the block's guest/host mask and
    /// read shadow say doesn't exit, or as an access to CR0 outside CPL 0 or in virtual-8086 mode
    /// (`exits::confirm_cr`).
    Cr,
    /// The entry put back the state from before it (`Cpu::restore`): the state that the exit saved
    /// isn't canonical, fails the entry checks, or breaks what a child's run keeps.
    PutBack,
}

/// An exit with which an entry ended unsupported (`Cpu::refused`): why, the exit's fields as `run`
/// read them, and its VM-exit instruction information (§30.2.5), which `run` doesn't read, or
/// `None` where VMREAD failed.
#[derive(Clone, Copy)]
pub struct Refused {
    pub why: Refusal,
    pub exit: run::Exit,
    pub instruction_info: Option<u32>,
}

/// The exit's line in hv's log: its reason, qualification, instruction length and information,
/// interruption information and error code, IDT-vectoring information and error code, guest-linear
/// and guest-physical addresses, and why the entry ended with it. Verus has no model of
/// `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let e = &self.exit;
        write!(
            f,
            "unsupported exit reason {:#x}, qualification {:#x}, instruction length {}, \
             instruction information ",
            e.reason, e.qualification, e.instruction_length,
        )?;
        match self.instruction_info {
            Some(info) => write!(f, "{info:#x}")?,
            None => f.write_str("unread")?,
        }
        write!(
            f,
            ", interruption information {:#x} (error code {:#x}), IDT-vectoring information {:#x} \
             (error code {:#x}), guest-linear address {:#x}, guest-physical address {:#x}: ",
            e.interruption_info,
            e.interruption_error_code,
            e.idt_vectoring_info,
            e.idt_vectoring_error_code,
            e.guest_linear,
            e.guest_physical,
        )?;
        let why = match self.why {
            Refusal::Reported => "the decoder reported the exit as unsupported",
            Refusal::Cr => {
                "the exit is a CR access that the block's controls say doesn't exit, or a CR0 \
                 access outside CPL 0 or in virtual-8086 mode"
            },
            Refusal::PutBack => {
                "the entry put back the state from before it: the state that the exit saved isn't \
                 canonical, fails the entry checks, or breaks what a child's run keeps"
            },
        };
        f.write_str(why)
    }
}

} // verus!
