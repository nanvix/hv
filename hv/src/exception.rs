// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The exception stubs and handler. Every exception is fatal in hv for now: the handler logs a
//! diagnostic and stops hv. NMIs aren't exceptions in this sense: vector 2's entry is the NMI
//! handler, which returns (`nmi`).
//!
//! Each vector's stub pushes an error code of 0 unless the processor pushed one, then the vector,
//! and jumps to a common stub that saves the general-purpose registers and calls the handler
//! with the frame that they form.

use core::arch::global_asm;

use hv_intrinsics::cr;

use crate::log::error;
use crate::stop;

/// The exception vectors.
pub const VECTORS: usize = 32;
const PAGE_FAULT: u64 = 14;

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
    // the vector, and the registers, 22 quadwords in all, it's aligned again at the call.
    "exception_common:",
    ".irp register, rax,rbx,rcx,rdx,rsi,rdi,rbp,r8,r9,r10,r11,r12,r13,r14,r15",
    "push \\register",
    ".endr",
    "mov rdi, rsp",
    "cld",
    "call {handle}",
    "ud2",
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
}

/// The address of each vector's entry: its stub, or for NMIs, the NMI handler's.
pub fn stubs() -> [u64; VECTORS] {
    // SAFETY: the assembly above defines the table, which nothing writes.
    unsafe { hv_exception_stubs }
}

extern "C" fn handle(frame: &Frame) -> ! {
    stop::fatal(|| report(frame))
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
}
