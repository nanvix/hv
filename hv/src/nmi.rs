// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! NMIs. An NMI is the kick that makes a CPU serve its mailbox (docs/architecture/root-partition.md),
//! so hv returns from NMIs, unlike from exceptions. It takes them on their own stack (IST2).
//!
//! The CPU's kick flag says whether a kick explains an NMI (`smp::nmi`). An NMI that no kick
//! explains comes from the platform or the root, which hv owes it: its root vCPU gets it as a
//! virtual NMI (`root::nmi`), except on a parked CPU, which drops it for good, as a processor in
//! the wait-for-SIPI state does. Every NMI also serves the CPU's side of the EPT invalidation
//! protocol (`shootdown::nmi`), so the CPU acks unmaps and purges its TLB wherever it is in hv. The
//! handler must never fault: the fault's `iretq` would unblock NMIs, and a nested NMI would reuse
//! the same stack. hv's exception handlers stop hv instead of returning, except at the
//! instructions of the fixup table, which the handler doesn't run, so a fault in the handler can't
//! get that far.

use core::arch::global_asm;
use core::sync::atomic::Ordering;

use crate::{percpu, root, shootdown, smp};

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
    let cpu = percpu::current();
    // The handler may have interrupted a record that holds the log's lock: what it logs skips the
    // lock while the flag is set.
    cpu.in_nmi.store(true, Ordering::Relaxed);
    if !smp::nmi() {
        root::nmi(cpu);
    }
    shootdown::nmi();
    cpu.in_nmi.store(false, Ordering::Relaxed);
}
