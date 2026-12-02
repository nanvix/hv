// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entry points.
//!
//! The payload runs at a fixed virtual address in the top 2 GiB, as the target's kernel code model
//! expects, wherever its loader put it in physical memory (`payloads.ld`). QEMU's `-kernel` loads
//! it at its preferred physical address and enters `pvh_start` through the Xen PVH note, in 32-bit
//! protected mode with paging off and EBX pointing at the PVH start info. That code enters long
//! mode on static page tables that identity-map the first GiB.
//!
//! Every entry then reaches `phys64`, which runs at the image's physical address, identity-mapped.
//! It zeroes `.bss` and builds the boot page tables: the first 4 GiB identity-mapped, and the image
//! at its virtual address. On those, `virt64` loads the payload's GDT and calls [`crate::start`] on
//! the boot stack.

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
    /* The PVH loader put the image at its preferred physical address, where the *_PHYS hold. */
    mov eax, offset BOOT_DATA_PHYS  /* the PVH page tables' PML4 */
    mov cr3, eax
    lgdt [eax + pvh_gdtr_offset]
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
    /* PVH leaves ESP undefined, so this enters 64-bit mode through a far pointer, not a stack. */
    mov eax, offset BOOT_DATA_PHYS
    jmp fword ptr [eax + pvh_far_offset]
    .code64
pvh_long:
    mov edi, {pvh}
    mov esi, ebx
    .set pvh_long_offset, pvh_long - pvh_start

    /* EDI: the boot protocol. RSI: its boot information. */
phys64:
    cld
    mov r12d, edi
    mov r13, rsi
    lea rdi, [rip + __bss_start]
    lea rcx, [rip + __bss_end]
    sub rcx, rdi
    xor eax, eax
    rep stosb
    /* The first 4 GiB, identity-mapped with 2 MiB pages. */
    lea rdi, [rip + boot_pd]
    mov eax, 0x83                   /* present, writable, 2 MiB */
    mov ecx, 4 * 512
2:
    mov [rdi], rax
    add rax, 0x200000
    add rdi, 8
    loop 2b
    lea rax, [rip + boot_pd + 0x03] /* present, writable */
    lea rdi, [rip + boot_pdpt]
    mov ecx, 4
3:
    mov [rdi], rax
    add rax, 0x1000
    add rdi, 8
    loop 3b
    lea rax, [rip + boot_pdpt + 0x03]
    mov [rip + boot_pml4], rax
    /* The image at its virtual address, PML4 entry 511 and PDPT entry 510, with 2 MiB pages. */
    lea rax, [rip + boot_image_pdpt + 0x03]
    mov [rip + boot_pml4 + 511 * 8], rax
    lea rax, [rip + boot_image_pd + 0x03]
    mov [rip + boot_image_pdpt + 510 * 8], rax
    lea rax, [rip + __image_start]
    test eax, 0x1fffff              /* the 2 MiB pages need a 2 MiB-aligned image */
    jnz 5f
    or rax, 0x83
    lea rdi, [rip + boot_image_pd]
    mov ecx, offset IMAGE_PAGES
4:
    mov [rdi], rax
    add rax, 0x200000
    add rdi, 8
    loop 4b
    lea rax, [rip + boot_pml4]
    mov cr3, rax
    movabs rax, offset virt64
    jmp rax
5:
    ud2

virt64:
    lea rsp, [rip + boot_stack_top]
    lgdt [rip + boot_gdtr]
    lea rax, [rip + 6f]
    push 0x08
    push rax
    retfq
6:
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
     * The PVH entry's page tables, which identity-map the first GiB with 2 MiB pages, its GDTR and
     * far pointer, and the GDT. The 32-bit code finds them at BOOT_DATA_PHYS, this block's physical
     * address.
     */
    .section .data.boot, "aw"
    .balign 4096
    .global boot_data
boot_data:
    .quad BOOT_DATA_PHYS + (pvh_pdpt - boot_data) + 0x03 /* present, writable */
    .fill 511, 8, 0
pvh_pdpt:
    .quad BOOT_DATA_PHYS + (pvh_pd - boot_data) + 0x03
    .fill 511, 8, 0
pvh_pd:
    .set pvh_page, 0
    .rept 512
    .quad (pvh_page << 21) | 0x83   /* present, writable, 2 MiB */
    .set pvh_page, pvh_page + 1
    .endr
pvh_gdtr:
    .short boot_gdt_end - boot_gdt - 1
    .long BOOT_DATA_PHYS + (boot_gdt - boot_data)
pvh_far:
    .long PVH_ENTRY + pvh_long_offset
    .short 0x08
    .set pvh_gdtr_offset, pvh_gdtr - boot_data
    .set pvh_far_offset, pvh_far - boot_data
    .balign 8
boot_gdt:
    .quad 0
    .quad 0x00af9b000000ffff        /* 0x08: 64-bit code, accessed */
    .quad 0x00cf93000000ffff        /* 0x10: data, accessed */
boot_gdt_end:
boot_gdtr:
    .short boot_gdt_end - boot_gdt - 1
    .quad boot_gdt

    .section .bss.boot, "aw", @nobits
    .balign 4096
boot_pml4:
    .skip 4096
boot_pdpt:
    .skip 4096
boot_pd:
    .skip 4 * 4096
boot_image_pdpt:
    .skip 4096
boot_image_pd:
    .skip 4096
    .skip 64 * 1024
boot_stack_top:
"#,
    pvh = const PVH,
    start = sym crate::start,
);
