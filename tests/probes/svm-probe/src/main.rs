// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Throwaway nested-SVM probe (docs/nested-svm-probe.md, PLAN.md section 7.6): does QEMU TCG with
//! `+svm,+npt` give a hypervisor (L1) what an SVM backend needs to run a guest (L2)?
//!
//! It reuses the Verus spike probe's PVH entry, which QEMU's `-kernel` enters, and its COM1 and
//! `isa-debug-exit` code. L1 enables SVM, builds a VMCB and nested page tables that map the first GiB
//! but for a 2 MiB hole, and runs short L2 snippets (`guest`) on its own page tables and GDT. Each
//! check prints `PASS:`, `FAIL:`, or `INFO:`; QEMU then exits with 33 if every check passed, else 35.

#![no_std]
#![no_main]

mod guest;
mod idt;
mod probes;
#[path = "../../verus-spike/probe/src/pvh.rs"]
mod pvh;
#[path = "../../verus-spike/probe/src/serial.rs"]
mod serial;
mod svm;
mod x86;

use core::panic::PanicInfo;

/// Prints a line on COM1.
macro_rules! say {
    ($($arg:tt)*) => {{
        use core::fmt::Write as _;
        let _ = writeln!($crate::serial::Com1, $($arg)*);
    }};
}
pub(crate) use say;

fn main() -> ! {
    serial::exit_qemu(probes::run())
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    say!("svm-probe: {info}");
    serial::exit_qemu(false)
}
