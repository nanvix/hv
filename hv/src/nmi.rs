// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! NMIs. An NMI is the kick that makes a CPU serve its mailbox (docs/architecture/root-partition.md),
//! so hv returns from NMIs, unlike from exceptions. It takes them on their own stack (IST2).
//!
//! NMIs merge and carry no vector, so an NMI may find no request to serve: a kick that a sender
//! repeated, or an NMI from the platform. hv ignores those until it runs the root, which will get
//! them instead. The handler must never fault: the fault's `iretq` would unblock NMIs, and a
//! nested NMI would reuse the same stack. hv's exception handlers stop hv instead of returning, so
//! a fault in the handler can't get that far.

use core::arch::global_asm;

use crate::smp;

global_asm!(
    ".global hv_nmi_entry",
    "hv_nmi_entry:",
    // The processor aligned the stack to 16 bytes and pushed five quadwords; with the nine
    // registers that the call may clobber, the stack is aligned again at the call. hv uses no SSE
    // or x87 state, so nothing else needs saving.
    ".irp register, rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11",
    "push \\register",
    ".endr",
    "cld",
    "call {handle}",
    ".irp register, r11,r10,r9,r8,rdi,rsi,rdx,rcx,rax",
    "pop \\register",
    ".endr",
    "iretq",
    handle = sym handle,
);

extern "C" fn handle() {
    smp::serve();
}
