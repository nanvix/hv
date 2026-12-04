// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! L1's IDT, where an exception ends the run and vector [`IPI`] counts an interrupt, and the IDT
//! that L2 gets for the virtual-interrupt check.

use core::arch::{asm, global_asm};
use core::sync::atomic::{AtomicU32, Ordering};

use crate::say;

/// The vector of the probe's self-IPIs.
pub const IPI: u8 = 0x40;
/// How many [`IPI`] interrupts L1 has taken.
pub static IRQS: AtomicU32 = AtomicU32::new(0);

/// An IDT: 256 16-byte gates.
#[repr(C, align(4096))]
pub struct Idt([u64; 512]);

static mut IDT: Idt = Idt([0; 512]);
/// L2's IDT.
pub static mut GUEST_IDT: Idt = Idt([0; 512]);

unsafe extern "C" {
    fn exception_stubs();
    fn irq_stub();
    fn spurious_stub();
}

/// Points `idt`'s gate `vector` at `handler`: a present 64-bit interrupt gate in the code segment of
/// the PVH entry's GDT.
pub fn gate(idt: *mut Idt, vector: u8, handler: u64) {
    let low = (handler & 0xffff) | 0x08 << 16 | 0x8e << 40 | (handler >> 16 & 0xffff) << 48;
    let gate = idt.cast::<u64>().wrapping_add(2 * usize::from(vector));
    // SAFETY: `idt` points at an IDT, which holds 2 words for each of the 256 vectors.
    unsafe {
        gate.write(low);
        gate.add(1).write(handler >> 32);
    }
}

/// Loads L1's IDT.
pub fn init() {
    let idt = &raw mut IDT;
    for vector in 0..32 {
        gate(
            idt,
            vector,
            exception_stubs as *const () as u64 + 16 * u64::from(vector),
        );
    }
    gate(idt, IPI, irq_stub as *const () as u64);
    gate(idt, 0xff, spurious_stub as *const () as u64);
    let mut pointer = [0u8; 10];
    pointer[..2].copy_from_slice(&0xfffu16.to_le_bytes());
    pointer[2..].copy_from_slice(&(idt as u64).to_le_bytes());
    // SAFETY: the IDT is static, and its gates point at the stubs below.
    unsafe { asm!("lidt [{}]", in(reg) pointer.as_ptr(), options(nostack, preserves_flags)) };
}

/// Ends the run on an exception in L1: the vector, then the frame's first two words, which are the
/// error code and RIP, or RIP and CS.
extern "C" fn exception(vector: u64, first: u64, second: u64) -> ! {
    say!("FAIL: L1 exception {vector}: {first:#x} {second:#x}");
    crate::serial::exit_qemu(false)
}

global_asm!(
    r#"
    .section .text
    .balign 16
    /* One 16-byte stub for each exception: its return address gives the vector. */
    .global exception_stubs
exception_stubs:
    .rept 32
    .balign 16
    call exception_common
    .endr
exception_common:
    pop rdi
    lea rax, [rip + exception_stubs]
    sub rdi, rax
    shr rdi, 4
    mov rsi, [rsp]
    mov rdx, [rsp + 8]
    and rsp, -16
    call {exception}
    ud2

    .balign 16
    .global irq_stub
irq_stub:
    push rax
    lock inc dword ptr [rip + {irqs}]
    movabs rax, 0xfee000b0          /* the local APIC's EOI register */
    mov dword ptr [rax], 0
    pop rax
    iretq

    .global spurious_stub
spurious_stub:
    iretq
"#,
    exception = sym exception,
    irqs = sym IRQS,
);

/// How many [`IPI`] interrupts L1 has taken.
pub fn irqs() -> u32 {
    IRQS.load(Ordering::SeqCst)
}
