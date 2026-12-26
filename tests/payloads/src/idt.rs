// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The IDT. Every vector's stub pushes the vector, after a zero error code where the CPU pushes
//! none, and joins a common handler, which saves the registers and calls [`handle`].
//!
//! An exception that a guarded instruction raised resumes after it ([`catch`](crate::catch)). Any
//! other one is fatal: the payload prints the registers and fails the run.

use core::arch::{asm, global_asm};
use core::cell::UnsafeCell;

use crate::console::println;
use crate::{catch, exit, irq, nmi, x86};

/// Each vector's stub is this long (`idt_stubs`).
const STUB_SIZE: u64 = 16;
/// The 64-bit code selector, in the boot GDT.
const CODE: u64 = 0x08;
/// A present 64-bit interrupt gate with DPL 0.
const INTERRUPT_GATE: u64 = 0x8e;
/// The names of the registers that the common handler saves, in [`Frame::gprs`] order.
const GPRS: [&str; 15] = [
    "r15", "r14", "r13", "r12", "r11", "r10", "r9", "r8", "rbp", "rdi", "rsi", "rdx", "rcx", "rbx",
    "rax",
];
/// R10's and R11's indexes in [`Frame::gprs`].
const R10: usize = 5;
const R11: usize = 4;
/// The NMI's vector.
const NMI: u64 = 2;

/// An IDT gate descriptor (SDM Vol. 3A, section 7.14.1), as its two quadwords.
type Gate = [u64; 2];

/// The IDT, which [`init`] fills.
struct Idt(UnsafeCell<[Gate; 256]>);

// SAFETY: only `init` writes the IDT, before anything else uses it.
unsafe impl Sync for Idt {}

static IDT: Idt = Idt(UnsafeCell::new([[0; 2]; 256]));

/// The common handler's frame: the registers it saves, then the stub's and the CPU's pushes.
#[repr(C)]
struct Frame {
    gprs: [u64; 15],
    vector: u64,
    error: u64,
    rip: u64,
    cs: u64,
    rflags: u64,
    rsp: u64,
    ss: u64,
}

/// The LIDT operand.
#[repr(C, packed)]
struct Pointer {
    limit: u16,
    base: u64,
}

/// Fills the IDT with interrupt gates to every vector's stub, and loads it.
pub fn init() {
    unsafe extern "C" {
        static idt_stubs: u8;
    }
    let stubs = &raw const idt_stubs as u64;
    // SAFETY: nothing else uses the IDT until `init` loads it.
    let idt = unsafe { &mut *IDT.0.get() };
    for (vector, gate) in (0..).zip(idt.iter_mut()) {
        let offset = stubs + vector * STUB_SIZE;
        let low =
            offset & 0xffff | CODE << 16 | INTERRUPT_GATE << 40 | (offset >> 16 & 0xffff) << 48;
        *gate = [low, offset >> 32];
    }
    load();
}

/// Loads the IDT on this CPU, once the BSP has filled it.
pub fn load() {
    let pointer = Pointer {
        limit: (size_of::<[Gate; 256]>() - 1) as u16,
        base: IDT.0.get() as u64,
    };
    // SAFETY: the IDT is complete and static; LIDT only reads its operand.
    unsafe { asm!("lidt [{}]", in(reg) &pointer, options(readonly, nostack, preserves_flags)) };
}

/// The common handler's Rust half. For an NMI, it returns the address of the flag that the NMI's
/// exit clears (`idt_nmi_exit`), and 0 for every other vector.
extern "C" fn handle(frame: &mut Frame) -> u64 {
    // An NMI can arrive just as a guarded instruction is about to run.
    if frame.vector == NMI {
        unsafe extern "C" {
            static idt_nmi_window: u8;
            static idt_nmi_iret: u8;
        }
        let window = &raw const idt_nmi_window as u64..=&raw const idt_nmi_iret as u64;
        return nmi::handle(frame.rip, window.contains(&frame.rip)).as_ptr() as u64;
    }
    // So can an interrupt, while the BSP waits for its IPIs with interrupts on.
    match frame.vector {
        irq::VECTOR => {
            irq::handle();
            return 0;
        }
        irq::LEVEL => {
            irq::handle_level();
            return 0;
        }
        irq::SPURIOUS => return 0,
        _ => {}
    }
    if let Some(resume) = catch::fixup(frame.rip) {
        frame.gprs[R10] = frame.vector + 1;
        frame.gprs[R11] = frame.error;
        frame.rip = resume;
        return 0;
    }
    println!(
        "payloads: unexpected exception {} (error {:#x}) at {:#x}:{:#x}",
        frame.vector, frame.error, frame.cs, frame.rip
    );
    println!(
        "payloads: rflags {:#x}, rsp {:#x}:{:#x}, cr2 {:#x}",
        frame.rflags,
        frame.ss,
        frame.rsp,
        x86::cr2()
    );
    for (names, values) in GPRS.chunks(5).zip(frame.gprs.chunks(5)) {
        let [a, b, c, d, e] = [0, 1, 2, 3, 4].map(|i| (names[i], values[i]));
        println!(
            "payloads: {} {:#x}, {} {:#x}, {} {:#x}, {} {:#x}, {} {:#x}",
            a.0, a.1, b.0, b.1, c.0, c.1, d.0, d.1, e.0, e.1
        );
    }
    exit::exit(false)
}

global_asm!(
    r#"
    .section .text.idt, "ax"
    .balign 16
    .global idt_stubs
idt_stubs:
    .set idt_vector, 0
    .rept 256
    .balign 16
    /* The CPU pushes an error code for #DF, #TS, #NP, #SS, #GP, #PF, #AC, #CP, #VC, and #SX. */
    .if ((idt_vector == 8) | (idt_vector == 10) | (idt_vector == 11) | (idt_vector == 12) | (idt_vector == 13) | (idt_vector == 14) | (idt_vector == 17) | (idt_vector == 21) | (idt_vector == 29) | (idt_vector == 30)) == 0
    push 0
    .endif
    .byte 0x68                      /* push imm32: the vector */
    .long idt_vector
    jmp idt_common
    .set idt_vector, idt_vector + 1
    .endr

    /* Restores the registers that idt_common saved, and drops the vector and the error code. */
    .macro idt_restore
    pop r15
    pop r14
    pop r13
    pop r12
    pop r11
    pop r10
    pop r9
    pop r8
    pop rbp
    pop rdi
    pop rsi
    pop rdx
    pop rcx
    pop rbx
    pop rax
    add rsp, 16
    .endm

idt_common:
    push rax
    push rbx
    push rcx
    push rdx
    push rsi
    push rdi
    push rbp
    push r8
    push r9
    push r10
    push r11
    push r12
    push r13
    push r14
    push r15
    /* The CPU aligned the stack before its pushes, and 22 quadwords keep it aligned. */
    mov rdi, rsp
    cld
    call {handle}
    test rax, rax
    jnz idt_nmi_exit
    idt_restore
    iretq

    /*
     * An NMI's exit. It clears the CPU's NMI flag (nmi.rs), which covers the handler until here,
     * and from idt_nmi_window to the IRET, the interrupted address marks an NMI as nested.
     */
idt_nmi_exit:
    mov byte ptr [rax], 0
    .global idt_nmi_window
idt_nmi_window:
    idt_restore
    .global idt_nmi_iret
idt_nmi_iret:
    iretq
"#,
    handle = sym handle,
);
