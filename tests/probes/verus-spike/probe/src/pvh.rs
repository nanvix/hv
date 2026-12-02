// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The PVH entry point of the `x86_64-unknown-none` build. QEMU's `-kernel` loads this ELF and
//! enters `pvh_start` in 32-bit protected mode with paging off (the Xen PVH boot ABI). The
//! trampoline identity-maps the first GiB with 2 MiB pages, switches to long mode, and calls
//! `pvh_main`.

use core::arch::global_asm;

global_asm!(
    r#"
    .section .note.Xen, "a", @note
    .balign 4
    .long 4, 8, 18                  /* name size, descriptor size, XEN_ELFNOTE_PHYS32_ENTRY */
    .asciz "Xen"
    .quad pvh_start

    .section .text.pvh, "ax"
    .code32
    .global pvh_start
pvh_start:
    mov esp, offset stack_top       /* PVH leaves ESP undefined: set it before the pushes */
    mov eax, offset pml4
    mov cr3, eax
    mov eax, cr4
    or eax, 1 << 5                  /* CR4.PAE */
    mov cr4, eax
    mov ecx, 0xc0000080             /* IA32_EFER */
    rdmsr
    or eax, 1 << 8                  /* EFER.LME */
    wrmsr
    mov eax, cr0
    or eax, 1 << 31                 /* CR0.PG */
    mov cr0, eax
    lgdt [gdt_pointer]
    mov eax, offset long_mode
    push 0x08
    push eax
    retf

    .code64
long_mode:
    mov ax, 0x10
    mov ds, ax
    mov es, ax
    mov ss, ax
    mov rsp, offset stack_top
    call {main}

    .section .data.pvh, "aw"
    .balign 4096
pml4:
    .quad pdpt + 0x03               /* present, writable */
    .fill 511, 8, 0
pdpt:
    .quad pd + 0x03
    .fill 511, 8, 0
pd:
    .set page, 0
    .rept 512
    .quad (page << 21) | 0x83       /* present, writable, 2 MiB */
    .set page, page + 1
    .endr
gdt:
    .quad 0
    .quad 0x00af9a000000ffff        /* 0x08: 64-bit code */
    .quad 0x00cf92000000ffff        /* 0x10: data */
gdt_pointer:
    .word gdt_pointer - gdt - 1
    .quad gdt

    .section .bss.pvh, "aw", @nobits
    .balign 16
    .skip 64 * 1024
stack_top:
"#,
    main = sym pvh_main,
);

extern "C" fn pvh_main() -> ! {
    crate::main()
}
