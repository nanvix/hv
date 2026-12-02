// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entry points.
//!
//! QEMU's `-kernel` loads the payload at its link address and enters `pvh_start` through the Xen
//! PVH note, in 32-bit protected mode with paging off and EBX pointing at the PVH start info. That
//! code identity-maps the first GiB and enters long mode. Every entry then reaches `start64`, which
//! zeroes `.bss`, applies the image's relative relocations (it's a static PIE), loads the payload's
//! GDT, and calls [`crate::start`] on the boot stack.

use core::arch::global_asm;

/// The boot protocols, as the entry code passes them to [`crate::start`].
const PVH: u32 = 1;

global_asm!(
    r#"
    .section .note.Xen, "a", @note
    .balign 4
    .long 4, 8, 18                  /* name size, descriptor size, XEN_ELFNOTE_PHYS32_ENTRY */
    .asciz "Xen"
    .quad PVH_ENTRY

    .section .text.boot, "ax"
    .code32
    .global pvh_start
pvh_start:
    /* The PVH loader put the image at its link address, so the absolute symbols hold. */
    mov eax, offset BOOT_DATA       /* the PML4 */
    mov cr3, eax
    lgdt [eax + boot_gdtr_offset]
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
    mov eax, offset PVH_ENTRY
    lea eax, [eax + pvh_long_offset]
    push 0x08
    push eax
    retf
    .code64
pvh_long:
    mov edi, {pvh}
    mov esi, ebx
    jmp start64
    .set pvh_long_offset, pvh_long - pvh_start

    /* EDI: the boot protocol. RSI: its boot information. */
start64:
    cld
    mov r12d, edi
    mov r13, rsi
    lea rdi, [rip + __bss_start]
    lea rcx, [rip + __bss_end]
    sub rcx, rdi
    xor eax, eax
    rep stosb
    /* R8: how far the image is from its link address. */
    lea r8, [rip + __image_start]
    mov rax, offset PAYLOAD_BASE
    sub r8, rax
    lea r9, [rip + __rela_start]
    lea r10, [rip + __rela_end]
2:
    cmp r9, r10
    jae 4f
    cmp qword ptr [r9 + 8], 8       /* r_info: R_X86_64_RELATIVE, the only kind a static PIE has */
    jne 3f
    mov rax, [r9 + 16]              /* r_addend */
    add rax, r8
    mov rcx, [r9]                   /* r_offset */
    mov [rcx + r8], rax
    add r9, 24
    jmp 2b
3:
    ud2
4:
    lea rsp, [rip + boot_stack_top]
    lea rax, [rip + boot_gdt]
    mov [rip + boot_gdtr + 2], rax
    lgdt [rip + boot_gdtr]
    lea rax, [rip + 5f]
    push 0x08
    push rax
    retfq
5:
    mov ax, 0x10
    mov ds, ax
    mov es, ax
    mov ss, ax
    xor eax, eax
    mov fs, ax
    mov gs, ax
    mov edi, r12d
    mov rsi, r13
    call {start}
    ud2

    /*
     * The PVH entry's page tables, which identity-map the first GiB with 2 MiB pages, and the GDT.
     * The 32-bit code uses them at their link addresses: BOOT_DATA is this block's.
     */
    .section .data.boot, "aw"
    .balign 4096
    .global boot_data
boot_data:
    .quad BOOT_DATA + (pvh_pdpt - boot_data) + 0x03 /* present, writable */
    .fill 511, 8, 0
pvh_pdpt:
    .quad BOOT_DATA + (pvh_pd - boot_data) + 0x03
    .fill 511, 8, 0
pvh_pd:
    .set pvh_page, 0
    .rept 512
    .quad (pvh_page << 21) | 0x83   /* present, writable, 2 MiB */
    .set pvh_page, pvh_page + 1
    .endr
boot_gdt:
    .quad 0
    .quad 0x00af9b000000ffff        /* 0x08: 64-bit code, accessed */
    .quad 0x00cf93000000ffff        /* 0x10: data, accessed */
boot_gdtr:
    .short boot_gdtr - boot_gdt - 1
    .quad BOOT_DATA + (boot_gdt - boot_data) /* start64 sets the base it runs with */
    .set boot_gdtr_offset, boot_gdtr - boot_data

    .section .bss.boot, "aw", @nobits
    .balign 16
    .skip 64 * 1024
boot_stack_top:
"#,
    pvh = const PVH,
    start = sym crate::start,
);
