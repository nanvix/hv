// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! NMIs. An NMI is the kick that makes a CPU serve its mailbox (docs/architecture/root-partition.md),
//! so hv returns from NMIs, unlike from exceptions. It takes them on their own stack (IST2). Once
//! another CPU reports a fatal error, though, the NMI stops the CPU for good (`stop`).
//!
//! The CPU's kick flag says whether a kick explains an NMI (`smp::take_kick`). An NMI that no kick
//! explains comes from the platform or the root, which hv owes it: its root vCPU gets it as a
//! virtual NMI (`root::nmi`), except on a parked CPU, which drops it for good, as a processor in
//! the wait-for-SIPI state does. Every NMI also serves the CPU's side of the EPT invalidation
//! protocol (`shootdown::nmi`), so the CPU acks unmaps and purges its TLB wherever it is in hv. The
//! handler must never fault: the fault's `iretq` would unblock NMIs, and a nested NMI would reuse
//! the same stack. hv's exception handlers stop hv instead of returning, except at the
//! instructions of the fixup table, which the handler doesn't run, so a fault in the handler can't
//! get that far.
//!
//! An NMI that interrupts the VM-entry window (`hv_intrinsics::vmx`, from `hv_entry_window_start`
//! to `hv_entry_window_end`) returns to the window's start, so the check of the CPU's entry gate
//! repeats after it: whatever the NMI's handling acknowledged, and gated, keeps the CPU from
//! entering until its run loop takes it. `hv_vp::signal::window` models this and proves that,
//! with the rewind, a CPU never enters while it holds a signal whose kick it acknowledged. The
//! restart assumes that the NMI's handling leaves the current VMCS and `vm_enter`'s frame alone:
//! no request that the handler serves may load, clear, or write a VMCS. The shootdown's INVEPT
//! touches no VMCS, and a rewound entry runs on the TLB that it flushed.
//!
//! The VMX trampoline runs two short spans of hv's code with the guest's IA32_SPEC_CTRL: in the
//! entry window, after it loads the guest's value, and after an exit, until it restores hv's. An
//! NMI in either span would run the handler without hv's speculation controls, so the handler
//! loads hv's value first, once hv has published it (`protect_spec_ctrl`) and the CPU has checked
//! that it can take it (`take_spec_ctrl`), and puts the interrupted value back last: the exit then
//! saves the guest's value, and a rewound entry loads it again. A CPU that can't take the value
//! runs no guest, so its handler leaves the MSR alone, rather than fault on it.

use core::arch::global_asm;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use hv_intrinsics::msr;

use crate::percpu::{MAX_CPUS, PerCpu};
use crate::{percpu, root, shootdown, smp, stop, watchdog};

/// IA32_SPEC_CTRL (SDM Vol. 4 Table 2-2).
const SPEC_CTRL: u32 = 0x48;

/// No IA32_SPEC_CTRL value: one with reserved bits set, which no write may load.
const NO_SPEC_CTRL: u64 = u64::MAX;

/// hv's IA32_SPEC_CTRL value, which the handler runs with, or [`NO_SPEC_CTRL`] until hv publishes
/// it.
static HV_SPEC_CTRL: AtomicU64 = AtomicU64::new(NO_SPEC_CTRL);

/// The CPUs, by index, that checked that they can take hv's IA32_SPEC_CTRL, whose handler runs
/// with it (`take_spec_ctrl`).
static TAKES_SPEC_CTRL: [AtomicBool; MAX_CPUS] = [const { AtomicBool::new(false) }; MAX_CPUS];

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
    // First, before any indirect branch.
    let cpu = percpu::current();
    let interrupted = enter_spec_ctrl(cpu);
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
    if !kicked {
        root::nmi(cpu);
    }
    shootdown::nmi();
    rewind(frame);
    cpu.in_nmi.store(false, Ordering::Relaxed);
    leave_spec_ctrl(interrupted);
}

/// Makes hv's NMI handler run with `value` in IA32_SPEC_CTRL, hv's own value, which the
/// speculation mitigations chose (`mitigation::share`), on each CPU that checks that it can take it
/// (`take_spec_ctrl`). It's published before any CPU first enters a guest, and only on processors
/// that have IA32_SPEC_CTRL: all of hv's CPUs use the same value. The VMX smoke test publishes the
/// value that its guests run with first.
pub fn protect_spec_ctrl(value: u64) {
    HV_SPEC_CTRL.store(value, Ordering::Relaxed);
}

/// Has hv's NMI handler run with hv's IA32_SPEC_CTRL on the CPU whose data is `cpu`, which checked
/// that it has the MSR, with each control that hv's value sets. Each CPU calls it for itself
/// before it first enters a guest.
pub fn take_spec_ctrl(cpu: &PerCpu) {
    TAKES_SPEC_CTRL[cpu.index as usize].store(true, Ordering::Relaxed);
}

/// Loads hv's IA32_SPEC_CTRL on the CPU whose data is `cpu`, once published, if the CPU took it,
/// unless the interrupted code ran with it. Returns the interrupted value that
/// [`leave_spec_ctrl`] puts back, if it differs.
fn enter_spec_ctrl(cpu: &PerCpu) -> Option<u64> {
    let hv = HV_SPEC_CTRL.load(Ordering::Relaxed);
    let takes = TAKES_SPEC_CTRL
        .get(cpu.index as usize)
        .is_some_and(|t| t.load(Ordering::Relaxed));
    if hv == NO_SPEC_CTRL || !takes {
        return None;
    }
    // SAFETY: the CPU took hv's value, so it has IA32_SPEC_CTRL with each control that the value
    // sets, and reading the MSR has no side effect.
    let interrupted = unsafe { msr::read(SPEC_CTRL) };
    if interrupted == hv {
        return None;
    }
    // SAFETY: hv's value is the one that hv chose for its own code.
    unsafe { msr::write(SPEC_CTRL, hv) };
    Some(interrupted)
}

/// Puts back the IA32_SPEC_CTRL value that the NMI interrupted, if [`enter_spec_ctrl`] replaced it.
fn leave_spec_ctrl(interrupted: Option<u64>) {
    if let Some(value) = interrupted {
        // SAFETY: the value was in the MSR when the NMI arrived, and the interrupted code expects
        // it there.
        unsafe { msr::write(SPEC_CTRL, value) };
    }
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
