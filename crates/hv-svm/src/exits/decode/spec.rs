// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the exits that aren't intercepted instructions are to hv's interface (`decode`).

use hv_hwspec::svm::exit::{
    VMEXIT_EXCP0, VMEXIT_INIT, VMEXIT_INTR, VMEXIT_IRET, VMEXIT_NMI, VMEXIT_NPF, VMEXIT_SHUTDOWN,
    VMEXIT_SMI, VMEXIT_VINTR, exception_exit, exception_reports_error_code, instruction_exit,
};
use hv_virt::exit::Exit;
use hv_virt::nested::Rights;
use vstd::prelude::*;

use super::Decoded;
use crate::block::events::spec::window_exit;

verus! {

/// The conditions of a #DB whose handler would see DR6 `dr6`, active high in hv-virt's payload
/// (`reflect::DEBUG_CONDITIONS`): B0 to B3, BD, BS, and BT as DR6 holds them, and BLD and RTM,
/// which DR6 holds active low, inverted. An intercepted #DB has already updated DR6 (§15.12.2), so
/// hv-virt's `debug_status` of DR6 and these conditions is DR6 itself.
pub open spec fn debug_conditions(dr6: u64) -> u64 {
    (dr6 & 0xe00f) | (!dr6 & 0x1_0800)
}

/// The exit of exception `vector`, below 32, with EXITINFO1 `info1` and EXITINFO2 `info2`, for a
/// guest whose DR6 is `dr6` after the exit (§15.12):
/// - a machine check is the interface's, after an entry;
/// - #BP and #OF exit on INT3 and INTO themselves, which are instructions;
/// - #TS's exit leaves its error code undefined, and no block intercepts it;
/// - #DF's error code is always 0, though its exit leaves EXITINFO1 undefined;
/// - the others report their error codes in EXITINFO1 (`exception_reports_error_code`), #PF its
///   address in EXITINFO2, and #DB its conditions in DR6.
pub open spec fn exception(vector: u64, info1: u64, info2: u64, dr6: u64) -> Decoded {
    if vector == 18 {
        Decoded::Exit(Exit::MachineCheck { entry: false })
    } else if vector == 3 || vector == 4 {
        Decoded::Instruction
    } else if vector == 10 {
        Decoded::Exit(Exit::Unsupported { reason: (VMEXIT_EXCP0 + vector) as u32 })
    } else {
        let error_code = if exception_reports_error_code(vector) {
            Some(info1 as u32)
        } else if vector == 8 {
            Some(0u32)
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
/// (§15.25.7, hv-hwspec's `npt::npf_exit_info1`): a malformed table where an entry sets a reserved
/// bit (RSV), and otherwise a fault of a write (RW), an instruction fetch (ID), or a read. NPF
/// reports no guest-linear address.
pub open spec fn nested_fault(info1: u64, gpa: u64) -> Decoded {
    if info1 & 8 != 0 {
        Decoded::Exit(Exit::NestedMisconfig { gpa })
    } else {
        let (write, execute) = (info1 & 2 != 0, info1 & 0x10 != 0);
        Decoded::Exit(
            Exit::NestedFault {
                gpa,
                access: Rights { read: !write && !execute, write, execute },
                linear: None,
            },
        )
    }
}

/// What the run path does with SVM exit `code`, with EXITINFO1 `info1` and EXITINFO2 `info2`, for a
/// guest whose DR6 is `dr6` after the exit: the interface's exit of an exception (`exception`), a
/// physical interrupt, NMI, or INIT, a window that the events report (`events::window_exit`), a
/// shutdown, which is a triple fault, or a nested page fault (`nested_fault`); the intercepted
/// instructions' decoding (`instruction_exit`); another entry after an SMI; and otherwise an
/// unsupported exit, VMEXIT_INVALID's among them.
pub open spec fn decode(code: u64, info1: u64, info2: u64, dr6: u64) -> Decoded {
    if exception_exit(code) {
        exception((code - VMEXIT_EXCP0) as u64, info1, info2, dr6)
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
    } else if instruction_exit(code) {
        Decoded::Instruction
    } else {
        Decoded::Exit(Exit::Unsupported { reason: code as u32 })
    }
}

} // verus!
