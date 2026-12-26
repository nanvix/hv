// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A single step pending in an interrupt shadow, a state that only a VMM writes (docs/abi.md,
//! "Registers"). After MOV SS, the #DB waits for the next instruction, and after STI, it comes at
//! once. DispatchVp refuses the VP and leaves its registers as they were:
//! - without RFLAGS.TF, on both vendors' processors, as Intel's VM entry does;
//! - with RFLAGS.TF, on AMD's alone, where hv can't tell which of the two instructions made the
//!   shadow. Intel's VM entry takes that state.
//!
//! Once its VMM ends the shadow, the VP runs: the #DB comes first, and then the VP goes on.

use hv_abi::hypercall::Status;
use hv_abi::register::{InterruptState, PendingDebugException, RegisterName};

use super::{DB_ENTRY, LOW, PORT, RUN, SHARED, SINGLE_STEP, STACK};
use crate::child::{dispatch, register, set_register, set_registers};
use crate::harness::Harness;
use crate::x86;

/// The VP's code at 0000:0A00, `mov al, 53h; out E9h, al; jmp $`, and what it writes.
const CODE: (usize, [u8; 6]) = (0xa00, [0xb0, 0x53, 0xe6, 0xe9, 0xeb, 0xfe]);
const CODE_BYTE: u64 = 0x53;
/// Its #DB handler at 0000:0A10, `mov al, 0DBh; out E9h, al; iret`, what it writes, and the IVT's
/// #DB entry, which points to it.
const HANDLER: (usize, [u8; 5]) = (0xa10, [0xb0, 0xdb, 0xe6, 0xe9, 0xcf]);
const HANDLER_BYTE: u64 = 0xdb;
const ENTRY: (usize, [u8; 4]) = (DB_ENTRY.0, [0x10, 0x0a, 0x00, 0x00]);
/// RFLAGS without TF: its reserved bit 1.
const FLAGS: u64 = 2;

/// Checks both states on VP 0 of `child`, which runs in real mode in the low page, as `own_exits`
/// leaves it, and puts the IVT's #DB entry back.
pub(super) fn run(h: &mut Harness, child: u64) {
    SHARED.write(LOW, CODE);
    SHARED.write(LOW, HANDLER);
    SHARED.write(LOW, ENTRY);
    RUN.set_gp([(0, 0), (4, STACK)]);
    let what = "DispatchVp refuses a VP with RFLAGS.TF and a single step pending in an interrupt \
                shadow, whose registers stay";
    if x86::vmmcall() {
        refused(h, child, SINGLE_STEP, what);
    } else {
        h.skip(what, "Intel's VM entry takes that state");
    }
    refused(
        h,
        child,
        FLAGS,
        "DispatchVp refuses a VP with a single step pending in an interrupt shadow without \
         RFLAGS.TF, whose registers stay",
    );
    let ended = set_register(child, RegisterName::INTERRUPT_STATE, 0) == Status::SUCCESS;
    let first = RUN.written(PORT, dispatch(child, 0));
    let pending = register(child, RegisterName::PENDING_DEBUG_EXCEPTION);
    let second = RUN.written(PORT, dispatch(child, 0));
    let what = "once its VMM ends the shadow, the VP takes the pending #DB and then runs on";
    if ended && first == Some(HANDLER_BYTE) && pending == Ok(0) && second == Some(CODE_BYTE) {
        h.check(what, true);
    } else {
        h.check(
            format_args!(
                "{what} (set {ended}, wrote {first:x?} and {second:x?}, {pending:x?} pending \
                 after the first)"
            ),
            false,
        );
    }
    SHARED.write(LOW, DB_ENTRY);
}

/// DispatchVp fails with INVALID_REGISTER_VALUE for the VP with RFLAGS `rflags` and a single step
/// pending in an interrupt shadow, and the VP keeps the registers that say so.
fn refused(h: &mut Harness, child: u64, rflags: u64, what: &str) {
    let state = [
        (RegisterName::RIP, CODE.0 as u64, 0),
        (RegisterName::RFLAGS, rflags, 0),
        (
            RegisterName::INTERRUPT_STATE,
            InterruptState::INTERRUPT_SHADOW,
            0,
        ),
        (
            RegisterName::PENDING_DEBUG_EXCEPTION,
            PendingDebugException::SINGLE_STEP,
            0,
        ),
    ];
    let set = set_registers(child, &state);
    let outcome = dispatch(child, 0);
    let kept = state
        .iter()
        .all(|&(name, value, _)| register(child, name) == Ok(value));
    if set == Status::SUCCESS && outcome == Err(Status::INVALID_REGISTER_VALUE) && kept {
        h.check(what, true);
    } else {
        h.check(
            format_args!("{what} (set {set:?}, got {outcome:?}, kept {kept})"),
            false,
        );
    }
}
