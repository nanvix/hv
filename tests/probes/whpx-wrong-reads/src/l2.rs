// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! L2, which every CPU runs from its VMCB: it checks L1's text and the data pages through the nested
//! translation, as the hardware walks it. A VMMCALL ends each round of its checks, so that L1 runs
//! its own and reads L2's pages and the bytes at its RIP, as hv's exits make it read the root's. L2
//! has L1 print its lines, at VMMCALLs too.

use core::arch::asm;
use core::{fmt, ptr};

use crate::check::{self, View};

/// What L2 asks L1 for: to print a line, or the run's last one, given whether the run is clean, or to
/// flush L2's TLB.
pub enum Message<'a> {
    Line(fmt::Arguments<'a>),
    Last(fmt::Arguments<'a>, bool),
    Flush,
}

/// L2's start, with its CPU's index, which L1 passes in RDI.
pub extern "C" fn main(cpu: usize) -> ! {
    loop {
        check::inject(View::L2, cpu);
        check::l1_text(View::L2, cpu);
        check::data(cpu);
        vmmcall(ptr::null());
    }
}

/// Exits to L1 with `message`'s address in RAX, or null at a round's end. L1 runs on L2's map, so it
/// reads the message where it lies, and then resumes L2 past the VMMCALL with only the registers
/// that this declares clobbered changed.
pub fn vmmcall(message: *const Message) {
    // SAFETY: VMMCALL only exits to L1. RBX and RBP, which the compiler reserves, go through the
    // stack, which L1 leaves alone.
    unsafe {
        asm!("push rbx", "push rbp", "vmmcall", "pop rbp", "pop rbx", inout("rax") message => _,
            out("r12") _, out("r13") _, out("r14") _, out("r15") _, clobber_abi("C"));
    }
}
