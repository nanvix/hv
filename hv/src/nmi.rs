// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! NMIs. An NMI is the kick that makes a CPU serve its mailbox (docs/architecture/root-partition.md),
//! so hv returns from NMIs, unlike from exceptions. It takes them on their own stack (IST2). Once
//! another CPU reports a fatal error, though, the NMI stops the CPU for good (`stop`).
//!
//! The CPU's kick flag says whether a kick explains an NMI (`smp::take_kick`). An NMI that no kick
//! explains comes from the platform or the root, which hv owes it: its root vCPU gets it as a
//! virtual NMI (`root::nmi`), except on a parked CPU, which drops it for good, as a processor in
//! the wait-for-SIPI state does. The handler must never fault: the fault's `iretq` would unblock
//! NMIs, and a nested NMI would reuse the same stack. hv's exception handlers stop hv instead of
//! returning, except at the instructions of the fixup table, which the handler doesn't run, so a
//! fault in the handler can't get that far.
//!
//! An NMI that interrupts the VM-entry window (`hv_intrinsics::vmx`, from `hv_entry_window_start`
//! to `hv_entry_window_end`) returns to the window's start, so the check of the CPU's entry gate
//! repeats after it: whatever the NMI's handling acknowledged, and gated, keeps the CPU from
//! entering until its run loop takes it. `hv_vp::signal::window` models this and proves that,
//! with the rewind, a CPU never enters while it holds a signal whose kick it acknowledged. The
//! restart assumes that the NMI's handling leaves the current VMCS and `vm_enter`'s frame alone:
//! no request that the handler serves may load, clear, or write a VMCS.

use core::arch::global_asm;
use core::sync::atomic::Ordering;

use crate::{percpu, root, smp, stop, watchdog};

global_asm!(
    ".global hv_nmi_entry",
    "hv_nmi_entry:",
    // The processor aligned the stack to 16 bytes and pushed five quadwords; with the nine
    // registers that the call may clobber, the stack is aligned again at the call. hv uses no SSE
    // or x87 state, so nothing else needs saving.
    ".irp register, rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11",
    "push \\register",
    ".endr",
    // The processor's frame, above the nine registers, is the handler's argument.
    "lea rdi, [rsp + 72]",
    "cld",
    "call {handle}",
    ".irp register, r11,r10,r9,r8,rdi,rsi,rdx,rcx,rax",
    "pop \\register",
    ".endr",
    "iretq",
    handle = sym handle,
);

unsafe extern "C" {
    /// The bounds of the VM-entry window, in `hv_intrinsics::vmx`.
    static hv_entry_window_start: u8;
    static hv_entry_window_end: u8;
}

/// The frame that the processor pushes for an NMI in 64-bit mode (SDM Vol. 3A §7.14.2), which
/// `iretq` returns through.
#[repr(C)]
pub struct Frame {
    pub rip: u64,
    pub cs: u64,
    pub rflags: u64,
    pub rsp: u64,
    pub ss: u64,
}

extern "C" fn handle(frame: &mut Frame) {
    let cpu = percpu::current();
    // The handler may have interrupted a record that holds the log's lock: what it logs skips the
    // lock while the flag is set.
    cpu.in_nmi.store(true, Ordering::Relaxed);
    // The kick goes first: what a kicker stored before kicking, the watchdog's request to report
    // among them, is then visible below, even if its kick found this NMI already in flight.
    let kicked = smp::take_kick();
    // Once another CPU reports a fatal error, whose kick this may be, this CPU stops for good, with
    // NMIs blocked, wherever the NMI interrupted it.
    stop::park_if_stopping();
    // The watchdog found the CPU in hv for too long: it reports where the NMI interrupted it, and
    // stops hv. If the CPU went back to its partition since the check, the NMI is only a kick, and
    // so it is once hv is stopping: a CPU that reports a fatal error, and then waits to reset,
    // keeps its stamp, and a second report would cut the first one short.
    if cpu.report.swap(false, Ordering::Acquire) && !stop::stopping() && watchdog::stuck(cpu) {
        watchdog::report(cpu, frame);
    }
    smp::serve();
    // An NMI that no kick explains is the root's, which its vCPU gets.
    if !kicked {
        root::nmi(cpu);
    }
    rewind(frame);
    cpu.in_nmi.store(false, Ordering::Relaxed);
}

/// Moves an NMI that interrupted the VM-entry window back to the window's start. Only the RIP
/// changes: the window keeps RSP as it found it, and reads everything else again.
fn rewind(frame: &mut Frame) {
    let start = &raw const hv_entry_window_start as u64;
    let end = &raw const hv_entry_window_end as u64;
    if (start..end).contains(&frame.rip) {
        frame.rip = start;
    }
}
