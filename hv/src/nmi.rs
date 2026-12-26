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
//! NMI in either span would run hv's code without hv's speculation controls. So the entry, in
//! assembly, loads hv's value before the handler runs any return or indirect branch, once the CPU
//! has checked that it can take it (`protect_spec_ctrl`), and fences, so that nothing runs ahead
//! of that decision. It puts the interrupted value back once the handler has returned, with only
//! the registers and `iretq` left: the exit then saves the guest's value, and a rewound entry
//! loads it again. A CPU that can't take hv's value runs no guest, so its entry leaves the MSR
//! alone, rather than fault on it.
//!
//! Where a CPU clears the branch history after its exits from children, rather than run with
//! BHI_DIS_S (`hv_vmx::cpu::Mitigations::clear_bhb`), an NMI after an exit but before that clear
//! would run hv's code on the history that the child left. So the entry, with hv's IA32_SPEC_CTRL
//! in place, runs the same clear before the handler on such a CPU (`protect_bhb`), and fences on
//! either path, so that nothing runs ahead of that decision either.

use core::arch::global_asm;
use core::mem::offset_of;
use core::sync::atomic::{AtomicU64, Ordering};

use hv_vmx::cpu::BhbClear;

use crate::percpu::{MAX_CPUS, PerCpu};
use crate::{percpu, root, shootdown, smi, smp, stop, watchdog};

/// IA32_SPEC_CTRL (SDM Vol. 4 Table 2-2).
const SPEC_CTRL: u32 = 0x48;

/// No IA32_SPEC_CTRL value: one with reserved bits set, which no write may load.
const NO_SPEC_CTRL: u64 = u64::MAX;

/// The IA32_SPEC_CTRL value that each CPU's NMI entry runs the handler with, by CPU index: hv's
/// own, once the CPU checked that it can take it, or [`NO_SPEC_CTRL`] until then
/// (`protect_spec_ctrl`).
static HV_SPEC_CTRL: [AtomicU64; MAX_CPUS] = [const { AtomicU64::new(NO_SPEC_CTRL) }; MAX_CPUS];

/// The branch-history clear that each CPU's NMI entry runs before the handler, by CPU index: the
/// sequence's outer loop count in bits 63:32 and its inner one in bits 31:0, or 0 for none
/// (`protect_bhb`). Both counts of a clear are above 0 (`BhbClear::loops`), which the sequence
/// relies on: a zero count would wrap its loop, which would then run about 2^32 times.
static HV_BHB: [AtomicU64; MAX_CPUS] = [const { AtomicU64::new(0) }; MAX_CPUS];

global_asm!(
    ".global hv_nmi_entry",
    "hv_nmi_entry:",
    // The processor aligned the stack to 16 bytes and pushed five quadwords; with the nine
    // registers that the call may clobber, and two more quadwords, the stack is aligned again at
    // the call. hv uses no SSE or x87 state, so nothing else needs saving.
    ".irp register, rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11",
    "push \\register",
    ".endr",
    // The lower of the two quadwords holds the IA32_SPEC_CTRL value to put back, if any.
    "sub rsp, 16",
    "mov qword ptr [rsp], {none}",
    // Before any return or indirect branch: the value of this CPU, by the index at the start of
    // its data, which its GS base points at.
    "mov eax, dword ptr gs:[{index}]",
    "lea rsi, [rip + {values}]",
    "mov rsi, qword ptr [rsi + rax * 8]",
    "cmp rsi, {none}",
    "je 2f",
    // Unless the interrupted code ran with hv's value, keep its value and load hv's.
    "mov ecx, {spec_ctrl}",
    "rdmsr",
    "shl rdx, 32",
    "or rax, rdx",
    "cmp rax, rsi",
    "je 2f",
    "mov qword ptr [rsp], rax",
    "mov eax, esi",
    "mov rdx, rsi",
    "shr rdx, 32",
    "wrmsr",
    // Nothing runs ahead of the decision, on either path, or of the write.
    "2:",
    "lfence",
    // The branch history that the interrupted code left, cleared on a CPU that clears it after
    // its exits, as the exit does (Intel's Branch History Injection guidance, ID 824191, listings
    // 1 and 2), with this CPU's loop counts: an NMI may come before the exit's clear.
    "mov eax, dword ptr gs:[{index}]",
    "lea rsi, [rip + {bhb}]",
    "mov rsi, qword ptr [rsi + rax * 8]",
    "test rsi, rsi",
    "jz 9f",
    "mov rcx, rsi",
    "shr rcx, 32",
    "call 4f",
    "jmp 9f",
    ".balign 64",
    "4:",
    "call 5f",
    "ret",
    ".balign 64",
    "5:",
    "mov eax, esi",
    "6:",
    "jmp 7f",
    "nop",
    "7:",
    "sub eax, 1",
    "jnz 6b",
    "sub ecx, 1",
    "jnz 4b",
    "ret",
    // Both paths fence, so that nothing runs ahead of the decision on the history.
    "9:",
    "lfence",
    // The processor's frame, above the nine registers and the two quadwords, is the handler's
    // argument.
    "lea rdi, [rsp + 88]",
    "cld",
    "call {handle}",
    // The interrupted value goes back last, with only the registers and `iretq` left.
    "mov rax, qword ptr [rsp]",
    "cmp rax, {none}",
    "je 3f",
    "mov rdx, rax",
    "shr rdx, 32",
    "mov ecx, {spec_ctrl}",
    "wrmsr",
    "3:",
    "add rsp, 16",
    ".irp register, r11,r10,r9,r8,rdi,rsi,rdx,rcx,rax",
    "pop \\register",
    ".endr",
    "iretq",
    none = const NO_SPEC_CTRL as i64,
    index = const offset_of!(PerCpu, index),
    values = sym HV_SPEC_CTRL,
    bhb = sym HV_BHB,
    spec_ctrl = const SPEC_CTRL,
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
    // Another CPU may have this one wait here while the firmware's SMI handler runs, or this one may
    // have a command for it to give. A CPU that waits goes on once hv stops, too.
    smi::nmi(cpu);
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
    shootdown::nmi();
    rewind(frame);
    cpu.in_nmi.store(false, Ordering::Relaxed);
}

/// Has hv's NMI handler on the CPU whose data is `cpu` run with `value` in IA32_SPEC_CTRL, or
/// leave the MSR alone if there's none: hv's own value, which the CPU's VMX entry and exit restore
/// (`hv_vmx::cpu::Mitigations::spec_ctrl`), and which the CPU checked that it can take, since it
/// has the MSR with each control that the value sets. Each CPU calls it for itself, before it
/// first enters a guest.
pub fn protect_spec_ctrl(cpu: &PerCpu, value: Option<u64>) {
    if let Some(v) = HV_SPEC_CTRL.get(cpu.index as usize) {
        v.store(value.unwrap_or(NO_SPEC_CTRL), Ordering::Relaxed);
    }
}

/// Has hv's NMI entry on the CPU whose data is `cpu` clear the branch history with `clear` before
/// the handler runs, as the CPU's VMX exits from children do
/// (`hv_vmx::cpu::Mitigations::clear_bhb`), or not if there's none. Each CPU calls it for itself,
/// before it first enters a guest.
pub fn protect_bhb(cpu: &PerCpu, clear: Option<BhbClear>) {
    let loops = clear.map_or(0, |c| {
        let (outer, inner) = c.loops();
        (u64::from(outer) << 32) | u64::from(inner)
    });
    if let Some(v) = HV_BHB.get(cpu.index as usize) {
        v.store(loops, Ordering::Relaxed);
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
