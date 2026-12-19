// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The exception stubs and handler. Every exception is fatal in hv, with two exceptions. A #GP at
//! an instruction that hv's fixup table lists (`.hv_fixup`, which `hv_intrinsics::msr::try_write`
//! and `try_read` add their WRMSR and RDMSR to) resumes at the address that the table gives for it.
//! A general-detect #DB at a MOV to or from a debug register in hv's code resumes at that MOV
//! (`general_detect`): under SVM, a guest's DR7.GD survives #VMEXIT, so hv's first access of a
//! debug register after the exit raises it, before the access runs. Otherwise the handler logs a
//! diagnostic and stops hv. That includes #SX, which an INIT raises on a CPU with SVM enabled,
//! whether it reached hv or a guest (`hv_svm::cpu::enable` sets VM_CR.R_INIT). NMIs aren't
//! exceptions in this sense: vector 2's entry is the NMI handler, which returns (`nmi`).
//!
//! Each vector's stub pushes an error code of 0 unless the processor pushed one, then the vector,
//! and jumps to a common stub that saves the general-purpose registers and calls the handler
//! with the frame that they form. If the handler returns, the stub restores the registers from
//! the frame and returns from the exception.

use core::arch::global_asm;
use core::slice;

use hv_intrinsics::{cr, dr};

use crate::log::error;
use crate::{gdt, mce, stop};

/// The exception vectors.
pub const VECTORS: usize = 32;
const DEBUG: u64 = 1;
const GENERAL_PROTECTION: u64 = 13;
const PAGE_FAULT: u64 = 14;
const MACHINE_CHECK: u64 = 18;
/// AMD's security exception (#SX), and its error code for an INIT that VM_CR.R_INIT redirected
/// (APM Vol. 2 §15.28).
const SECURITY: u64 = 30;
const SECURITY_INIT: u64 = 1;

/// The vectors' mnemonics (SDM Vol. 3A §7.15; #HV, #VC, and #SX are AMD's).
const NAMES: [&str; VECTORS] = [
    "#DE", "#DB", "NMI", "#BP", "#OF", "#BR", "#UD", "#NM", "#DF", "reserved", "#TS", "#NP", "#SS",
    "#GP", "#PF", "reserved", "#MF", "#AC", "#MC", "#XM", "#VE", "#CP", "reserved", "reserved",
    "reserved", "reserved", "reserved", "reserved", "#HV", "#VC", "#SX", "reserved",
];

/// The registers at the exception: the ones that the stubs save, then the frame that the
/// processor pushed.
#[repr(C)]
struct Frame {
    r15: u64,
    r14: u64,
    r13: u64,
    r12: u64,
    r11: u64,
    r10: u64,
    r9: u64,
    r8: u64,
    rbp: u64,
    rdi: u64,
    rsi: u64,
    rdx: u64,
    rcx: u64,
    rbx: u64,
    rax: u64,
    vector: u64,
    error_code: u64,
    rip: u64,
    cs: u64,
    rflags: u64,
    rsp: u64,
    ss: u64,
}

global_asm!(
    ".macro exception_stub vector, error_code",
    ".balign 16",
    "exception_stub_\\vector:",
    ".if \\error_code == 0",
    "push 0",
    ".endif",
    "push \\vector",
    "jmp exception_common",
    ".endm",
    // The processor pushes an error code for #DF, #TS, #NP, #SS, #GP, #PF, #AC, #CP, #VC, and #SX.
    ".irp vector, 0,1,3,4,5,6,7,9,15,16,18,19,20,22,23,24,25,26,27,28,31",
    "exception_stub \\vector, 0",
    ".endr",
    ".irp vector, 8,10,11,12,13,14,17,21,29,30",
    "exception_stub \\vector, 1",
    ".endr",
    // The common stub saves the general-purpose registers and calls `handle` with the frame. The
    // processor aligned the stack to 16 bytes before it pushed its frame, so with the error code,
    // the vector, and the registers, 22 quadwords in all, it's aligned again at the call. If
    // `handle` returns, the stub restores the registers, drops the vector and the error code, and
    // returns to the frame's RIP.
    "exception_common:",
    ".irp register, rax,rbx,rcx,rdx,rsi,rdi,rbp,r8,r9,r10,r11,r12,r13,r14,r15",
    "push \\register",
    ".endr",
    "mov rdi, rsp",
    "cld",
    "call {handle}",
    ".irp register, r15,r14,r13,r12,r11,r10,r9,r8,rbp,rdi,rsi,rdx,rcx,rbx,rax",
    "pop \\register",
    ".endr",
    "add rsp, 16",
    "iretq",
    ".pushsection .rodata.hv_exception_stubs, \"a\"",
    ".balign 8",
    ".global hv_exception_stubs",
    "hv_exception_stubs:",
    ".quad exception_stub_0, exception_stub_1, hv_nmi_entry",
    ".irp vector, 3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
    ".quad exception_stub_\\vector",
    ".endr",
    ".popsection",
    handle = sym handle,
);

unsafe extern "C" {
    /// The address of each vector's entry.
    static hv_exception_stubs: [u64; VECTORS];
    /// The fixup table, from the linker script: pairs of the address of an instruction whose #GP
    /// hv recovers from and the address where hv then resumes.
    static __hv_fixup_start: [u64; 2];
    static __hv_fixup_end: [u64; 2];
    /// hv's code, from the linker script: from its start up to its read-only data.
    static __hv_start: u8;
    static __rodata_start: u8;
}

/// DR6's BD (bit 13): the #DB is a general-detect fault, an access of a debug register while DR7.GD
/// was set (APM Vol. 2 §13.1.3.5).
const DR6_BD: u64 = 1 << 13;

/// DR6's value at reset, on AMD's processors and Intel's, which the handler leaves after a
/// general-detect #DB.
const DR6_RESET: u64 = 0xffff_0ff0;

/// The address of the MOV at which the handler last resumed a general-detect #DB, so that the
/// test-db hook can tell which of its MOVs took it.
#[cfg(feature = "test-db")]
pub static RESUMED_AT: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// The address of each vector's entry: its stub, or for NMIs, the NMI handler's.
pub fn stubs() -> [u64; VECTORS] {
    // SAFETY: the assembly above defines the table, which nothing writes.
    unsafe { hv_exception_stubs }
}

/// Resumes after a #GP that hv recovers from, at the address that the fixup table gives for the
/// faulting instruction, and after a general-detect #DB at hv's MOV of a debug register, at that
/// MOV; stops hv at any other exception.
extern "C" fn handle(frame: &mut Frame) {
    if general_detect(frame) {
        #[cfg(feature = "test-db")]
        RESUMED_AT.store(frame.rip, core::sync::atomic::Ordering::Relaxed);
        // Delivering the #DB cleared DR7.GD, so this write and the resumed MOV complete. The next
        // VMRUN loads the guest's own DR6 from its VMCB.
        dr::write_dr6(DR6_RESET);
        return;
    }
    match fixup(frame) {
        Some(resume) => frame.rip = resume,
        None => stop::fatal(|| report(frame)),
    }
}

/// Where hv resumes after the exception of `frame`: only a #GP in hv's own code (its code
/// selector) at an instruction that the fixup table lists exactly.
fn fixup(frame: &Frame) -> Option<u64> {
    if frame.vector != GENERAL_PROTECTION || frame.cs != u64::from(gdt::CODE_SELECTOR) {
        return None;
    }
    let start = &raw const __hv_fixup_start;
    let end = &raw const __hv_fixup_end;
    // The symbols are distinct statics, so the length comes from their addresses.
    let len = (end as usize - start as usize) / size_of::<[u64; 2]>();
    // SAFETY: the linker script places the table between the two symbols, in hv's read-only
    // data, as whole pairs of 8-byte-aligned quadwords, which nothing writes.
    let table = unsafe { slice::from_raw_parts(start, len) };
    table
        .iter()
        .find(|&&[fault, _]| fault == frame.rip)
        .map(|&[_, resume]| resume)
}

/// Whether the exception of `frame` is a general-detect #DB at a MOV to or from a debug register in
/// hv's own code (its code selector): DR6.BD set, and the bytes at RIP `0F 21` or `0F 23` after at
/// most one REX prefix, a MOV that hasn't run, since general detect is a fault. hv sets no DR7.GD
/// but in its test-db hook, and no TF or breakpoint of its own, and #VMEXIT disables every
/// breakpoint in DR7 but keeps its other bits (`hv_hwspec::svm::regs`), so such a #DB comes only
/// from a guest's GD that a #VMEXIT left in the processor: delivering it cleared GD, and the
/// guest's DR7, GD included, stays in its VMCB for its next run. DR6's other bits can't decide,
/// since they may hold the guest's sticky status bits. On VMX, a VM exit loads DR7 with 400H, which
/// clears GD.
fn general_detect(frame: &Frame) -> bool {
    if frame.vector != DEBUG || frame.cs != u64::from(gdt::CODE_SELECTOR) {
        return false;
    }
    if dr::read_dr6() & DR6_BD == 0 {
        return false;
    }
    let (start, end) = (
        &raw const __hv_start as u64,
        &raw const __rodata_start as u64,
    );
    if frame.rip < start || frame.rip.saturating_add(3) > end {
        return false;
    }
    let code = frame.rip as *const u8;
    // SAFETY: the three bytes lie in hv's code, which hv's page tables map, and which nothing
    // writes.
    let bytes = unsafe { [code.read(), code.add(1).read(), code.add(2).read()] };
    let opcode = if bytes[0] & 0xf0 == 0x40 {
        [bytes[1], bytes[2]]
    } else {
        [bytes[0], bytes[1]]
    };
    opcode == [0x0f, 0x21] || opcode == [0x0f, 0x23]
}

fn report(f: &Frame) {
    // A fault while reporting would overwrite CR2, so it's read first.
    let cr2 = cr::read_cr2();
    let name = NAMES.get(f.vector as usize).copied().unwrap_or("?");
    error!(
        "exception {} ({name}), error code {:#x}, at {:#x}",
        f.vector, f.error_code, f.rip
    );
    if f.vector == PAGE_FAULT {
        error!("page-fault address {cr2:#x}");
    }
    if f.vector == SECURITY && f.error_code == SECURITY_INIT {
        error!("an INIT, which VM_CR.R_INIT turns into #SX");
    }
    error!(
        "cs {:#x}, rflags {:#x}, rsp {:#x}, ss {:#x}",
        f.cs, f.rflags, f.rsp, f.ss
    );
    let (cr0, cr3, cr4) = (cr::read_cr0(), cr::read_cr3(), cr::read_cr4());
    error!("cr0 {cr0:#x}, cr3 {cr3:#x}, cr4 {cr4:#x}");
    error!(
        "rax {:#018x} rbx {:#018x} rcx {:#018x} rdx {:#018x}",
        f.rax, f.rbx, f.rcx, f.rdx
    );
    error!(
        "rsi {:#018x} rdi {:#018x} rbp {:#018x} r8  {:#018x}",
        f.rsi, f.rdi, f.rbp, f.r8
    );
    error!(
        "r9  {:#018x} r10 {:#018x} r11 {:#018x} r12 {:#018x}",
        f.r9, f.r10, f.r11, f.r12
    );
    error!(
        "r13 {:#018x} r14 {:#018x} r15 {:#018x}",
        f.r13, f.r14, f.r15
    );
    // Last, since a fault while it reads them would end the report.
    if f.vector == MACHINE_CHECK {
        mce::report();
    }
}
