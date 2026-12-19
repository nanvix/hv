// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The L2 snippets. They run on L1's page tables and GDT, which reach them through the identity
//! nested map, and each ends in an intercepted HLT. The `_at` labels mark an instruction that exits,
//! and the `_next` labels the one after it.

use core::arch::global_asm;

use crate::svm::{HOLE, SMALL};

/// The address that `guest_hole` reads, in the nested map's hole.
pub const HOLE_READ: u64 = HOLE + 0x10_0000;

/// Where a snippet leaves its result.
pub static mut OUT: u64 = 0;

#[repr(C, align(4096))]
pub struct Stack([u8; 16384]);

pub static mut STACK: Stack = Stack([0; 16384]);

/// The top of L2's stack.
pub fn stack_top() -> u64 {
    (&raw mut STACK) as u64 + 16384
}

/// A snippet's address.
pub fn at(label: unsafe extern "C" fn()) -> u64 {
    label as usize as u64
}

unsafe extern "C" {
    /// CPUID leaf 8000_000Ah.
    pub fn guest_cpuid();
    pub fn guest_cpuid_at();
    pub fn guest_cpuid_next();
    /// OUT 80h, AL (2 bytes), then MOV DX, 80h and IN AL, DX (1 byte).
    pub fn guest_io();
    pub fn guest_io_out_at();
    pub fn guest_io_in_at();
    /// A read in the nested map's hole.
    pub fn guest_hole();
    /// MOV CR3, RAX, with the CR3 that it reads.
    pub fn guest_cr3();
    /// A read of SMALL's first page into OUT.
    pub fn guest_small();
    /// RDTSC into OUT.
    pub fn guest_tsc();
    /// STI, then HLT after the interrupt shadow.
    pub fn guest_sti();
    /// The handler for L2's vector 30h, which records 30h in OUT.
    pub fn guest_vector_30();
}

global_asm!(
    r#"
    .section .text
    .balign 16
    .global guest_cpuid, guest_cpuid_at, guest_cpuid_next
guest_cpuid:
    mov eax, 0x8000000a
    xor ecx, ecx
guest_cpuid_at:
    cpuid
guest_cpuid_next:
    hlt

    .global guest_io, guest_io_out_at, guest_io_in_at
guest_io:
    mov al, 0x42
guest_io_out_at:
    out 0x80, al
    /* L1 keeps none of L2's registers but RAX and RSP across an exit, so DX is set after it. */
    mov dx, 0x80
guest_io_in_at:
    in al, dx
    hlt

    .global guest_hole
guest_hole:
    mov rax, qword ptr [{hole}]
    hlt

    .global guest_cr3
guest_cr3:
    mov rax, cr3
    mov cr3, rax
    hlt

    .global guest_small
guest_small:
    mov rax, qword ptr [{small}]
    mov qword ptr [rip + {out}], rax
    hlt

    .global guest_tsc
guest_tsc:
    rdtsc
    shl rdx, 32
    or rax, rdx
    mov qword ptr [rip + {out}], rax
    hlt

    .global guest_sti
guest_sti:
    sti
    nop
    nop
    hlt

    .global guest_vector_30
guest_vector_30:
    mov qword ptr [rip + {out}], 0x30
    hlt
"#,
    hole = const HOLE_READ,
    small = const SMALL,
    out = sym OUT,
);
