// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entry points and the boot information they pass on.
//!
//! The payload runs at a fixed virtual address in the top 2 GiB, as the target's kernel code model
//! expects, wherever its loader put it in physical memory (`payloads.ld`). It has two entries:
//!
//! - QEMU's `-kernel` loads it at its preferred physical address and enters `pvh_start` through the
//!   Xen PVH note, in 32-bit protected mode with paging off and EBX pointing at the PVH start info.
//!   That code enters long mode on static page tables that identity-map the first GiB.
//! - A Linux boot-protocol loader, such as hv's root loader, enters `linux_start64` ([`linux`]).
//!
//! Both reach `phys64`, which runs at the image's physical address, identity-mapped. It zeroes
//! `.bss` and builds the boot page tables: the first 4 GiB identity-mapped, and the image at its
//! virtual address. On those, `virt64` loads the payload's GDT and calls [`crate::start`] on the
//! boot stack.

pub mod linux;

use core::arch::global_asm;
use core::{fmt, ptr, slice};

/// The PVH boot protocol, as the entry code passes it to [`crate::start`].
const PVH: u32 = 1;

/// The PVH start info's magic number.
const PVH_MAGIC: u32 = 0x336e_c578;
/// The longest command line that the payload reads.
const CMDLINE_MAX: usize = 4096;

/// How the loader booted the payload.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Protocol {
    Pvh,
    Linux,
}

impl fmt::Display for Protocol {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            Self::Pvh => "PVH",
            Self::Linux => "the Linux boot protocol",
        })
    }
}

/// What the loader passed to the payload.
pub struct Info {
    pub protocol: Protocol,
    /// The command line, without its terminating NUL.
    pub cmdline: &'static [u8],
}

/// Xen's `hvm_start_info`, the PVH start info, up to the fields that the payload reads.
#[repr(C)]
struct StartInfo {
    magic: u32,
    _version: u32,
    _flags: u32,
    _nr_modules: u32,
    _modlist_paddr: u64,
    cmdline_paddr: u64,
}

impl Info {
    /// Reads the boot information that `protocol`'s loader left at `info`.
    pub fn parse(protocol: u32, info: usize) -> Result<Self, &'static str> {
        match protocol {
            // SAFETY: the PVH loader passed its start info, which the boot page tables
            // identity-map, like everything it points at.
            PVH => unsafe { pvh(info) },
            // SAFETY: the Linux boot-protocol loader passed its zero page, which the boot page
            // tables identity-map, like everything it points at.
            linux::PROTOCOL => unsafe { linux::info(info) },
            _ => Err("unknown boot protocol"),
        }
    }
}

/// Reads the PVH start info at `start_info`.
///
/// # Safety
///
/// `start_info` is the start info that the PVH loader passed, mapped like everything it points at.
unsafe fn pvh(start_info: usize) -> Result<Info, &'static str> {
    // SAFETY: the caller guarantees the start info is mapped.
    let start = unsafe { ptr::read_unaligned(start_info as *const StartInfo) };
    if start.magic != PVH_MAGIC {
        return Err("the PVH start info has a bad magic number");
    }
    Ok(Info {
        protocol: Protocol::Pvh,
        // SAFETY: the start info has no command line, or points at one in mapped memory.
        cmdline: unsafe { c_string(start.cmdline_paddr as usize) }?,
    })
}

/// The string at `address`, up to its terminating NUL, or an empty one if `address` is 0. A string
/// without a NUL in its first [`CMDLINE_MAX`] bytes is an error.
///
/// # Safety
///
/// `address` is 0 or points at memory that stays mapped and unchanged up to a NUL, or for
/// [`CMDLINE_MAX`] bytes if there's none.
unsafe fn c_string(address: usize) -> Result<&'static [u8], &'static str> {
    if address == 0 {
        return Ok(&[]);
    }
    let start = address as *const u8;
    // SAFETY: the caller guarantees the bytes are mapped up to the NUL, where the scan stops, or
    // up to CMDLINE_MAX.
    let len = (0..CMDLINE_MAX).find(|&i| unsafe { ptr::read(start.add(i)) } == 0);
    let len = len.ok_or("the command line has no terminating NUL")?;
    // SAFETY: the `len` bytes before the NUL are mapped and stay unchanged.
    Ok(unsafe { slice::from_raw_parts(start, len) })
}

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
    .global phys64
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
