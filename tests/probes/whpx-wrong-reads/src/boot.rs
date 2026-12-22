// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The PVH entry, which QEMU's `-kernel` enters in 32-bit protected mode with paging off and EBX
//! holding the start info's address (the Xen PVH boot ABI), and the trampoline, which the APs start
//! in, in real mode, after INIT and SIPI. The BSP copies the trampoline to its page and joins it in
//! protected mode, so every CPU enters long mode the same way: on page tables that identity-map the
//! first 4 GiB in 2 MiB pages, the last GiB uncached for the local APIC, and with a stack and an
//! index of its own, the BSP's 0.

use core::arch::global_asm;
use core::ffi::{CStr, c_char};
use core::hint::spin_loop;
use core::sync::atomic::{AtomicU32, Ordering};

use crate::{MAX_CPUS, STACK_SIZE, time};

/// The page that the trampoline runs from: SIPI vector 8.
const TRAMPOLINE: u64 = 0x8000;
/// The local APIC's registers, where QEMU leaves them: the spurious-interrupt vector register and
/// the interrupt command register's low half, which a destination shorthand needs alone.
const SVR: u64 = 0xfee0_00f0;
const ICR_LOW: u64 = 0xfee0_0300;
/// The start info's magic number, and where it holds the command line's address.
const START_MAGIC: u32 = 0x336e_c578;
const START_CMDLINE: u64 = 24;

/// The start info's address, which the PVH entry stores.
static mut START_INFO: u32 = 0;
/// How many CPUs have entered long mode: each takes the count as its index.
static STARTED: AtomicU32 = AtomicU32::new(0);

unsafe extern "C" {
    static l1_pml4: u8;
    static l1_pdpt: u8;
    static l1_pd: u8;
}

/// The entries of the page tables on `address`'s walk, top down, each by its address and value:
/// L1's map of the first 4 GiB to themselves, which L2 runs on too.
pub fn walk(address: u64) -> [(u64, u64); 3] {
    let tables = [&raw const l1_pml4, &raw const l1_pdpt, &raw const l1_pd];
    let [pml4, pdpt, pd] = tables.map(|table| table as u64);
    let gib = address >> 30;
    let large = (address & !0x1f_ffff) | 0xe3 | (gib / 3 * 0x18);
    let pdpte = (pdpt + 8 * gib, (pd + 4096 * gib) | 0x23);
    [
        (pml4, pdpt | 0x23),
        pdpte,
        (pd + 8 * (address >> 21), large),
    ]
}

/// The command line (QEMU's `-append`), which the start info points to, or an empty one.
pub fn cmdline() -> &'static str {
    // SAFETY: the PVH entry stored the start info's address, and the start info and its command
    // line, a C string, lie in RAM below 4 GiB, which the page tables map, away from the
    // trampoline's page. Nothing writes them.
    unsafe {
        let info = u64::from(START_INFO);
        let valid = info != 0 && (info as *const u32).read() == START_MAGIC;
        let address = if valid {
            ((info + START_CMDLINE) as *const u64).read_unaligned()
        } else {
            0
        };
        let line = (address != 0).then(|| CStr::from_ptr(address as *const c_char));
        line.and_then(|line| line.to_str().ok()).unwrap_or("")
    }
}

fn apic_write(register: u64, value: u32) {
    // SAFETY: the page tables map the local APIC's page uncached, and `register` is one of its
    // registers.
    unsafe { (register as *mut u32).write_volatile(value) };
}

/// Sends an IPI to every CPU but this one, and waits for the APIC to deliver it.
fn ipi(command: u32) {
    apic_write(ICR_LOW, 0x000c_0000 | command);
    // SAFETY: as in `apic_write`.
    while unsafe { (ICR_LOW as *const u32).read_volatile() } & 1 << 12 != 0 {
        spin_loop();
    }
}

/// Starts every AP with INIT and two SIPIs, as the SDM and the APM describe, and waits until
/// `expected` CPUs run, the BSP included, or 5 seconds have passed. Returns how many run.
pub fn start_aps(expected: usize) -> usize {
    apic_write(SVR, 0x1ff);
    ipi(0x4500); // INIT, asserted
    time::wait(time::ms(10));
    for _ in 0..2 {
        ipi(0x4600 | (TRAMPOLINE >> 12) as u32); // SIPI
        time::wait(time::ms(1));
    }
    let started = || (STARTED.load(Ordering::Acquire) as usize).min(MAX_CPUS);
    let deadline = time::rdtsc() + time::ms(5000);
    while started() < expected && time::rdtsc() < deadline {
        spin_loop();
    }
    started()
}

global_asm!(
    r#"
    .section .note.Xen, "a", @note
    .balign 4
    .long 4, 8, 18                  /* name size, descriptor size, XEN_ELFNOTE_PHYS32_ENTRY */
    .asciz "Xen"
    .quad pvh_start

    .section .text.boot, "ax"
    .code32
    .global pvh_start
pvh_start:
    mov dword ptr [{start_info}], ebx
    cld
    mov esi, offset ap_trampoline
    mov edi, {base}
    mov ecx, offset ap_trampoline_end
    sub ecx, esi
    rep movsb
    lgdt [t_gdt_pointer]
    jmp fword ptr [t_far32]

    /* The trampoline, which runs from its page at {base}: real mode for the APs, then 32-bit
       protected mode for every CPU, then long mode. Aligned, so that its copy's GDT is too. */
    .code16
    .balign 16
    .global ap_trampoline, ap_trampoline_end
ap_trampoline:
    cli
    xor ax, ax
    mov ds, ax
    lgdt [t_gdt_pointer]
    mov eax, cr0
    and eax, ~(3 << 29)             /* CR0.CD and CR0.NW, which INIT sets */
    or eax, 1                       /* CR0.PE */
    mov cr0, eax
    jmp fword ptr [t_far32]

    .code32
ap_trampoline32:
    mov ax, 0x10
    mov ds, ax
    mov es, ax
    mov ss, ax
    mov eax, offset l1_pml4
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
    jmp fword ptr [t_far64]

    .balign 8
ap_gdt:
    .quad 0
    .quad 0x00cf9a000000ffff        /* 0x08: 32-bit code */
    .quad 0x00cf92000000ffff        /* 0x10: data */
    .quad 0x00af9a000000ffff        /* 0x18: 64-bit code */
ap_gdt_pointer:
    .word ap_gdt_pointer - ap_gdt - 1
    .long {base} + (ap_gdt - ap_trampoline)
ap_far32:
    .long {base} + (ap_trampoline32 - ap_trampoline)
    .word 0x08
ap_far64:
    .long cpu_entry
    .word 0x18
ap_trampoline_end:
    /* The addresses of the trampoline's data in its page. */
    .set t_gdt_pointer, {base} + (ap_gdt_pointer - ap_trampoline)
    .set t_far32, {base} + (ap_far32 - ap_trampoline)
    .set t_far64, {base} + (ap_far64 - ap_trampoline)

    /* Every CPU, in the image: its index, its stack, and the image's GDT. */
    .code64
cpu_entry:
    mov eax, 1
    lock xadd dword ptr [rip + {started}], eax
    cmp eax, {max_cpus}
    jae 3f
    mov edi, eax
    lea rsp, [rip + {stacks}]
    lea rax, [rdi + 1]
    imul rax, rax, {stack_size}
    add rsp, rax
    lgdt [rip + gdt_pointer]
    push 0x08
    lea rax, [rip + 2f]
    push rax
    retfq
2:
    mov ax, 0x10
    mov ds, ax
    mov es, ax
    mov ss, ax
    call {cpu_main}
3:
    cli
    hlt
    jmp 3b

    .section .data.boot, "aw"
    /* Each entry has its accessed bit set, and a 2 MiB page's its dirty bit too, so that no walk
       writes them, and `walk` gives them all. */
    .balign 4096
    .global l1_pml4, l1_pdpt, l1_pd
l1_pml4:
    .quad l1_pdpt + 0x23            /* present, writable, accessed */
    .fill 511, 8, 0
l1_pdpt:
    .quad l1_pd + 0x23, l1_pd + 0x1023, l1_pd + 0x2023, l1_pd + 0x3023
    .fill 508, 8, 0
l1_pd:
    .set page, 0
    .rept 2048                      /* and dirty, 2 MiB, and the 4th GiB uncached */
    .quad (page << 21) | 0xe3 | (page / 1536) * 0x18
    .set page, page + 1
    .endr
gdt:
    .quad 0
    .quad 0x00af9a000000ffff        /* 0x08: 64-bit code */
    .quad 0x00cf92000000ffff        /* 0x10: data */
gdt_pointer:
    .word gdt_pointer - gdt - 1
    .quad gdt
"#,
    start_info = sym START_INFO,
    started = sym STARTED,
    stacks = sym crate::STACKS,
    stack_size = const STACK_SIZE,
    max_cpus = const MAX_CPUS,
    base = const TRAMPOLINE,
    cpu_main = sym crate::cpu_main,
);
