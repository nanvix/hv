// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a run knows of an exit with which it ends unsupported (`Refused`): an exit that it gives up
//! on, which it hands hv's wiring right before it puts the block back (`Reentry::refused`), since
//! the put-back leaves nothing of that exit for hv's glue to read afterwards, or one that its
//! pipeline reports as unsupported. hv logs the root's (`Refused`'s line, then `Cause`'s).

use core::fmt;

use hv_guest::fetch::{Fetched, MAX_INSTRUCTION_LEN};
use hv_hwspec::insn::{Insn, Mode};
use hv_hwspec::svm::exit::VMEXIT_MSR;
use vstd::prelude::*;

use crate::decode::decode;

#[cfg(test)]
mod tests;

verus! {

/// Why a run ends with an unsupported exit after an exit that its pipeline took
/// (`Runner::after_exit`): it gives up on the exit, or the pipeline reports the exit as unsupported.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The exit pipeline asked for the state from before the entry back (`Route::PutBack`): the
    /// fetch or the decode failed, the bytes aren't an instruction of the kind that the exit names,
    /// the block doesn't allow the exit, or the exit interrupted an event that it can't take in.
    Route,
    /// The state that the pipeline left fails the entry checks.
    Checks,
    /// A child's guest gained a bit of IA32_DEBUGCTL, halted, or waited for a SIPI, since the run's
    /// start.
    Kept,
    /// The pipeline reported an exit that didn't enter the guest.
    NotEntered,
    /// The pipeline reported the exit as unsupported (`Exit::Unsupported`): an intercepted #TS, or an
    /// exit code that the backend doesn't know. The run ends with it as it is, without a put-back.
    Reported,
}

/// An exit with which a run ends unsupported, as the run knows it before it puts the block back,
/// if it does (`Block::refused`): why, the exit's code and words, whether the entry stepped the
/// guest, the guest's RIP at the exit, its code's mode (64-bit if `long`, and otherwise 32-bit if
/// `big`), its other registers as the pipeline left them, with RIP there too (`rip_after`), and
/// the bytes at RIP that the run fetched for the exit, if the exit pipeline asked for them
/// (`asked`, as `Block::needs_bytes` says): they're empty otherwise, with nothing read.
#[derive(Clone, Copy)]
pub struct Refused {
    pub why: Refusal,
    /// The exit code, EXITINFO1, EXITINFO2, and EXITINTINFO.
    pub code: u64,
    pub info1: u64,
    pub info2: u64,
    pub events: u64,
    pub stepped: bool,
    pub cs: u64,
    pub rip: u64,
    pub long: bool,
    pub big: bool,
    pub rip_after: u64,
    pub rflags: u64,
    pub rax: u64,
    pub rcx: u64,
    pub rdx: u64,
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub efer: u64,
    pub asked: bool,
    pub fetched: Fetched,
}

/// Why the run ended with its exit, `Refused`, for the second of its lines in hv's log.
pub struct Cause(pub Refused);

/// The exit's line in hv's log: its code and words, and where the guest was, with RDMSR's MSR, or
/// WRMSR's MSR and EDX:EAX, for an MSR exit, as EXITINFO1 tells them apart, and RAX, RCX, and RDX
/// otherwise. Verus has no model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let bits = match (self.long, self.big) {
            (true, _) => 64,
            (false, true) => 32,
            (false, false) => 16,
        };
        write!(
            f,
            "unsupported exit {:#x}, EXITINFO1 {:#x}, EXITINFO2 {:#x}, EXITINTINFO {:#x}, at \
             CS:RIP {:#x}:{:#x} in {bits}-bit code",
            self.code, self.info1, self.info2, self.events, self.cs, self.rip,
        )?;
        let (msr, edx, eax) = (self.rcx as u32, self.rdx as u32, self.rax as u32);
        match (self.code, self.info1) {
            (VMEXIT_MSR, 0) => write!(f, ": RDMSR of MSR {msr:#x}"),
            (VMEXIT_MSR, 1) => write!(f, ": WRMSR of MSR {msr:#x}, EDX:EAX {edx:#x}:{eax:#x}"),
            _ => write!(f, ", RAX {:#x}, RCX {:#x}, RDX {:#x}", self.rax, self.rcx, self.rdx),
        }
    }
}

/// The second line: why the run gave up, or that the pipeline reported the exit as unsupported,
/// where the pipeline moved RIP, the bytes that the run fetched at RIP and the instruction that
/// they decode to in the guest's mode, and the guest's RFLAGS, CR0, CR3, CR4, and EFER. Verus has
/// no model of `core::fmt`, so it skips this (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Cause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let r = &self.0;
        let why = match r.why {
            Refusal::Route => "the run gave up: the exit pipeline refused the exit",
            Refusal::Checks => "the run gave up: the state after the exit fails the entry checks",
            Refusal::Kept => "the run gave up: the child gained a bit of IA32_DEBUGCTL, halted, or waited for a SIPI",
            Refusal::NotEntered => "the run gave up: the exit that it reported didn't enter",
            Refusal::Reported => "the exit pipeline reported the exit as unsupported",
        };
        f.write_str(why)?;
        if r.stepped {
            f.write_str(", after a step")?;
        }
        if r.rip_after != r.rip {
            write!(f, ", which moved RIP to {:#x}", r.rip_after)?;
        }
        let bytes = &r.fetched.bytes[..r.fetched.len.min(MAX_INSTRUCTION_LEN)];
        write!(f, "; {} bytes at RIP", bytes.len())?;
        for b in bytes {
            write!(f, " {b:02x}")?;
        }
        let mode = if r.long {
            Mode::Long
        } else {
            Mode::Legacy { d: r.big }
        };
        match decode(&mode, bytes) {
            None => f.write_str(", which decode to no instruction")?,
            Some(d) => {
                let name = match &d.insn {
                    Insn::Cpuid => "CPUID",
                    Insn::Rdmsr => "RDMSR",
                    Insn::Wrmsr => "WRMSR",
                    Insn::Hlt => "HLT",
                    Insn::Vmmcall => "VMMCALL",
                    Insn::Xsetbv => "XSETBV",
                    Insn::Monitor => "MONITOR",
                    Insn::Mwait => "MWAIT",
                    Insn::Monitorx => "MONITORX",
                    Insn::Mwaitx => "MWAITX",
                    Insn::Rdpmc => "RDPMC",
                    Insn::Wbinvd => "WBINVD",
                    Insn::Wbnoinvd => "WBNOINVD",
                    Insn::Invd => "INVD",
                    Insn::Pause => "PAUSE",
                    Insn::MovFromCr { .. } => "MOV from a CR",
                    Insn::MovToCr { .. } => "MOV to a CR",
                    Insn::Clts => "CLTS",
                    Insn::Lmsw { .. } => "LMSW",
                    Insn::Smsw { .. } => "SMSW",
                    Insn::Icebp => "ICEBP",
                    Insn::IntN(_) => "INT n",
                    Insn::Int3 => "INT3",
                    Insn::Into => "INTO",
                };
                write!(f, ", which decode to {name} ({} bytes)", d.len)?;
            },
        }
        write!(
            f,
            "; RFLAGS {:#x}, CR0 {:#x}, CR3 {:#x}, CR4 {:#x}, EFER {:#x}",
            r.rflags, r.cr0, r.cr3, r.cr4, r.efer,
        )
    }
}

} // verus!
