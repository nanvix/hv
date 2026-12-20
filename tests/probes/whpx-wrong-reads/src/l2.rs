// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! L2, which every CPU runs from its VMCB: it checks L1's text and the data pages through the nested
//! translation, as the hardware walks it, and hands each word that reads otherwise to L1, through
//! its CPU's mailbox and a VMMCALL. A VMMCALL also ends each round of its checks, so that L1 runs
//! its own and reads L2's pages and the bytes at its RIP, as hv's exits make it read the root's.

use core::arch::asm;

use crate::MAX_CPUS;
use crate::check::{self, Mismatch, View};

/// What each CPU's L2 has for L1, which L1 takes at the VMMCALL that follows.
static mut MAILBOX: [Option<Mismatch>; MAX_CPUS] = [const { None }; MAX_CPUS];

/// L2's start, with its CPU's index, which L1 passes in RDI.
pub extern "C" fn main(cpu: usize) -> ! {
    loop {
        check::text(View::L2, cpu);
        check::data(cpu);
        check::inject(View::L2, cpu);
        vmmcall();
    }
}

/// Hands `mismatch` to L1, which reports it.
pub fn hand_over(cpu: usize, mismatch: Mismatch) {
    // SAFETY: only CPU `cpu`'s L2 writes its mailbox, and only that CPU's L1 reads it, at the exit
    // that follows.
    unsafe {
        (&raw mut MAILBOX)
            .cast::<Option<Mismatch>>()
            .add(cpu)
            .write(Some(mismatch))
    };
    vmmcall();
}

/// What CPU `cpu`'s L2 handed over at its last VMMCALL.
pub fn take(cpu: usize) -> Option<Mismatch> {
    // SAFETY: as in `hand_over`; L2 doesn't run while its CPU's L1 does.
    unsafe {
        (&raw mut MAILBOX)
            .cast::<Option<Mismatch>>()
            .add(cpu)
            .replace(None)
    }
}

/// Exits to L1, which resumes L2 past the VMMCALL with only the registers that this declares
/// clobbered changed.
fn vmmcall() {
    // SAFETY: VMMCALL only exits to L1. RBX and RBP, which the compiler reserves, go through the
    // stack, which L1 leaves alone.
    unsafe {
        asm!("push rbx", "push rbp", "vmmcall", "pop rbp", "pop rbx", out("r12") _, out("r13") _,
            out("r14") _, out("r15") _, clobber_abi("C"));
    }
}
