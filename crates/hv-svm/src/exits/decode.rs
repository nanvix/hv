// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The exits that aren't intercepted instructions (V8d; docs/architecture/svm-control-blocks.md,
//! "Exits"), which the exit code, EXITINFO1, and EXITINFO2 tell, with DR6 for a #DB, and those of
//! the instructions that hv hides, which get #UD without a length. The others need the
//! instruction's bytes, which the run path fetches to decode it (V8e): the other intercepted
//! instructions, and INT3 and INTO, whose #BP and #OF exit on the instruction itself.

use hv_hwspec::svm::exit::{
    VMEXIT_CPUID, VMEXIT_CR0_READ, VMEXIT_CR0_SEL_WRITE, VMEXIT_CR0_WRITE, VMEXIT_CR4_READ,
    VMEXIT_CR4_WRITE, VMEXIT_CR8_READ, VMEXIT_CR8_WRITE, VMEXIT_EXCP0, VMEXIT_HLT, VMEXIT_ICEBP,
    VMEXIT_INIT, VMEXIT_INTR, VMEXIT_INVD, VMEXIT_INVLPGA, VMEXIT_INVLPGB, VMEXIT_IOIO,
    VMEXIT_IRET, VMEXIT_MSR, VMEXIT_NMI, VMEXIT_NPF, VMEXIT_RDPMC, VMEXIT_RDPRU, VMEXIT_SHUTDOWN,
    VMEXIT_SKINIT, VMEXIT_SMI, VMEXIT_VINTR, VMEXIT_VMLOAD, VMEXIT_VMMCALL, VMEXIT_VMRUN,
    VMEXIT_XSETBV,
};
use hv_virt::exit::Exit;
use hv_virt::nested::Rights;
#[cfg(verus_only)]
use hv_virt::reflect::DEBUG_CONDITIONS;
use vstd::prelude::*;

use crate::block::events::window_exit;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What the run path does with an exit (`decode`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decoded {
    /// Reports the interface's exit.
    Exit(Exit),
    /// Fetches the intercepted instruction's bytes, and decodes it (V8e).
    Instruction,
    /// Enters the guest again, after a gate check: the exit was an SMI, which SMM took in hv's
    /// context once GIF was set again.
    Again,
}

/// The conditions of a #DB whose handler would see DR6 `dr6`, as hv-virt's payload reports them
/// (`spec::debug_conditions`).
pub fn debug_conditions(dr6: u64) -> (c: u64)
    ensures
        c == spec::debug_conditions(dr6),
        c & !DEBUG_CONDITIONS == 0,
{
    assert(((dr6 & 0xe00f) | (!dr6 & 0x1_0800)) & !0x1_e80fu64 == 0) by (bit_vector);
    (dr6 & 0xe00f) | (!dr6 & 0x1_0800)
}

/// The exit of exception `vector`, with EXITINFO1 `info1` and EXITINFO2 `info2`, for a guest whose
/// DR6 is `dr6` after the exit (`spec::exception`).
// The comparisons spell the ranges as the specification states them.
#[allow(clippy::manual_range_contains)]
fn exception(vector: u64, info1: u64, info2: u64, dr6: u64) -> (d: Decoded)
    requires
        vector < 32,
    ensures
        d == spec::exception(vector, info1, info2, dr6),
        d matches Decoded::Exit(e) ==> e.wf(),
{
    if vector == 18 {
        Decoded::Exit(Exit::MachineCheck { entry: false })
    } else if vector == 3 || vector == 4 {
        Decoded::Instruction
    } else if vector == 8 || vector == 10 {
        Decoded::Exit(Exit::Unsupported { reason: (VMEXIT_EXCP0 + vector) as u32 })
    } else {
        let error_code = if (11 <= vector && vector <= 14) || vector == 17 || vector == 21 || vector
            == 30 {
            Some(info1 as u32)
        } else {
            None
        };
        let payload = if vector == 1 {
            debug_conditions(dr6)
        } else if vector == 14 {
            info2
        } else {
            0
        };
        Decoded::Exit(
            Exit::Exception { vector: vector as u8, error_code, payload, software: false },
        )
    }
}

/// The exit of a nested page fault with EXITINFO1 `info1` at guest-physical address `gpa`
/// (`spec::nested_fault`).
fn nested_fault(info1: u64, gpa: u64) -> (d: Decoded)
    ensures
        d == spec::nested_fault(info1, gpa),
{
    if info1 & 8 != 0 {
        Decoded::Exit(Exit::NestedMisconfig { gpa })
    } else {
        let (write, execute) = (info1 & 2 != 0, info1 & 0x10 != 0);
        let access = Rights { read: !write && !execute, write, execute };
        let final_translation = info1 & 0x1_0000_0000 != 0;
        Decoded::Exit(Exit::NestedFault { gpa, access, linear: None, final_translation })
    }
}

/// What the run path does with SVM exit `code`, with EXITINFO1 `info1` and EXITINFO2 `info2`, for
/// a guest whose DR6 is `dr6` after the exit (`spec::decode`).
// The comparisons spell the ranges of exit codes as the specification states them.
#[allow(clippy::manual_range_contains)]
pub fn decode(code: u64, info1: u64, info2: u64, dr6: u64) -> (d: Decoded)
    ensures
        d == spec::decode(code, info1, info2, dr6),
        d matches Decoded::Exit(e) ==> e.wf() && !(e is CrAccess),
{
    if VMEXIT_EXCP0 <= code && code < VMEXIT_EXCP0 + 32 {
        exception(code - VMEXIT_EXCP0, info1, info2, dr6)
    } else if code == VMEXIT_INTR {
        Decoded::Exit(Exit::ExternalInterrupt)
    } else if code == VMEXIT_NMI {
        Decoded::Exit(Exit::Nmi)
    } else if code == VMEXIT_SMI {
        Decoded::Again
    } else if code == VMEXIT_INIT {
        Decoded::Exit(Exit::Init)
    } else if code == VMEXIT_VINTR || code == VMEXIT_IRET {
        match window_exit(code) {
            Some(e) => Decoded::Exit(e),
            None => Decoded::Exit(Exit::Unsupported { reason: code as u32 }),
        }
    } else if code == VMEXIT_SHUTDOWN {
        Decoded::Exit(Exit::TripleFault)
    } else if code == VMEXIT_NPF {
        nested_fault(info1, info2)
    } else if code == VMEXIT_INVLPGA || code == VMEXIT_VMRUN || (VMEXIT_VMLOAD <= code && code
        <= VMEXIT_SKINIT) || code == VMEXIT_RDPRU || code == VMEXIT_INVLPGB {
        Decoded::Exit(Exit::VirtInstruction)
    } else if code == VMEXIT_CR0_READ || code == VMEXIT_CR4_READ || code == VMEXIT_CR8_READ || code
        == VMEXIT_CR0_WRITE || code == VMEXIT_CR4_WRITE || code == VMEXIT_CR8_WRITE || code
        == VMEXIT_CR0_SEL_WRITE || code == VMEXIT_RDPMC || code == VMEXIT_CPUID || (VMEXIT_INVD
        <= code && code <= VMEXIT_HLT) || code == VMEXIT_IOIO || code == VMEXIT_MSR || code
        == VMEXIT_VMMCALL || (VMEXIT_ICEBP <= code && code <= VMEXIT_XSETBV) {
        Decoded::Instruction
    } else {
        Decoded::Exit(Exit::Unsupported { reason: code as u32 })
    }
}

} // verus!
