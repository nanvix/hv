// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The Linux boot protocol (the kernel's `Documentation/arch/x86/boot.rst`), through which hv's root
//! loader boots the payload: the setup header, the entry points, and the zero page.
//!
//! The payload supports only the 64-bit entry, 0x200 bytes into the image, which the loader enters
//! in long mode with RSI pointing at the zero page. The setup sector sits right below the image
//! (`payloads.ld`), so the loadable segments, laid out by physical address, form the bzImage. The
//! header asks for a 2 MiB-aligned image, as the boot page tables need it. A loader may put it at
//! any other page, as OpenVMM does, at 1 MiB: then the entry code moves it up to the next such
//! address, as the protocol has a relocatable kernel do.

use core::arch::global_asm;
use core::ptr;

use super::{Info, MemoryMap, Protocol, Region};

/// The boot protocol, as the entry code passes it to [`crate::start`].
pub const PROTOCOL: u32 = 2;

/// The zero page's size, and its fields that the payload reads, by offset.
const ZERO_PAGE_SIZE: u64 = 4096;
const ACPI_RSDP_ADDR: usize = 0x070;
const EXT_CMD_LINE_PTR: usize = 0x0c8;
const E820_ENTRIES: usize = 0x1e8;
const HEADER: usize = 0x202;
const CMD_LINE_PTR: usize = 0x228;
const E820_TABLE: usize = 0x2d0;
/// The zero page's E820 entries: 20 bytes each, and at most 128.
const E820_ENTRY_SIZE: usize = 20;
const E820_MAX: usize = 128;

/// RFLAGS and the segment registers as the loader entered the payload, and where it put the image.
#[repr(C)]
pub struct Entry {
    pub rflags: u64,
    pub cs: u16,
    pub ds: u16,
    pub es: u16,
    pub ss: u16,
    /// The image's physical address then, before the entry code moved it, if it did.
    pub image: u64,
}

unsafe extern "C" {
    /// Written by the 64-bit entry before anything else runs.
    static linux_entry: Entry;
}

/// The state that the loader entered the payload with.
pub fn entry() -> &'static Entry {
    // SAFETY: the entry code wrote it before calling Rust, and nothing writes it since.
    unsafe { &linux_entry }
}

/// Reads the zero page at `zero_page`.
///
/// # Safety
///
/// `zero_page` is the zero page that the loader passed, identity-mapped like everything it points
/// at.
pub unsafe fn info(zero_page: usize) -> Result<Info, &'static str> {
    // SAFETY: the caller guarantees the zero page is mapped, and every offset lies within it.
    let read = |offset, size| unsafe { field(zero_page, offset, size) };
    if read(HEADER, 4) != u64::from(u32::from_le_bytes(*b"HdrS")) {
        return Err("the zero page lacks the setup header");
    }
    let mut memory = MemoryMap::new();
    let entries = (read(E820_ENTRIES, 1) as usize).min(E820_MAX);
    for entry in (0..entries).map(|i| E820_TABLE + i * E820_ENTRY_SIZE) {
        memory.push(Region {
            base: read(entry, 8),
            size: read(entry + 8, 8),
            kind: read(entry + 16, 4) as u32,
        });
    }
    let cmdline = read(CMD_LINE_PTR, 4) | read(EXT_CMD_LINE_PTR, 4) << 32;
    Ok(Info {
        protocol: Protocol::Linux,
        address: zero_page as u64,
        size: ZERO_PAGE_SIZE,
        // SAFETY: the loader passed a command line in mapped memory, or none.
        cmdline: unsafe { super::c_string(cmdline as usize) }?,
        memory,
        rsdp: read(ACPI_RSDP_ADDR, 8),
        module: None,
    })
}

/// The little-endian field of `size` bytes at `offset` in the zero page at `zero_page`.
///
/// # Safety
///
/// The field lies in the mapped zero page.
unsafe fn field(zero_page: usize, offset: usize, size: usize) -> u64 {
    let mut value = [0; 8];
    // SAFETY: the caller guarantees the field is mapped, and `size` is at most 8.
    unsafe {
        ptr::copy_nonoverlapping((zero_page + offset) as *const u8, value.as_mut_ptr(), size);
    }
    u64::from_le_bytes(value)
}

global_asm!(
    r#"
    /* The setup sector, which the loader reads but doesn't load. */
    .section .setup, "a"
    .org 0x1f1
    .byte 7                         /* setup_sects: the image starts 0x1000 bytes into the file */
    .short 0                        /* root_flags */
    .long LINUX_SYSSIZE             /* syssize: the image's bytes in the file, in 16-byte units */
    .short 0                        /* ram_size */
    .short 0xffff                   /* vid_mode: normal */
    .short 0                        /* root_dev */
    .short 0xaa55                   /* boot_flag */
    .byte 0xeb, 2f - 1f             /* jump: over the header */
1:
    .ascii "HdrS"                   /* header */
    .short 0x020c                   /* version: 2.12 */
    .long 0                         /* realmode_swtch */
    .short 0                        /* start_sys_seg */
    .short 0                        /* kernel_version */
    .byte 0                         /* type_of_loader */
    .byte 0x01                      /* loadflags: LOADED_HIGH */
    .short 0                        /* setup_move_size */
    .long PHYS_BASE                 /* code32_start */
    .long 0                         /* ramdisk_image */
    .long 0                         /* ramdisk_size */
    .long 0                         /* bootsect_kludge */
    .short 0                        /* heap_end_ptr */
    .byte 0                         /* ext_loader_ver */
    .byte 0                         /* ext_loader_type */
    .long 0                         /* cmd_line_ptr */
    .long 0x7fffffff                /* initrd_addr_max */
    .long 0x200000                  /* kernel_alignment */
    .byte 1                         /* relocatable_kernel */
    .byte 12                        /* min_alignment: a page, since the entry moves the image */
    .short 0x0001                   /* xloadflags: XLF_KERNEL_64 */
    .long 2047                      /* cmdline_size */
    .long 0                         /* hardware_subarch */
    .quad 0                         /* hardware_subarch_data */
    .long 0                         /* payload_offset */
    .long 0                         /* payload_length */
    .quad 0                         /* setup_data */
    .quad PHYS_BASE                 /* pref_address */
    .long LINUX_INIT_SIZE           /* init_size: the image in memory, with .bss */
    .long 0                         /* handover_offset */
2:
    .org 0x1000

    .section .text.head, "ax"
    .code32
    /* The 32-bit entry, which the payload doesn't support. */
linux_start32:
    cli
3:
    hlt
    jmp 3b

    .org 0x200, 0xcc
    .code64
    /* The 64-bit entry: in long mode, with RSI pointing at the zero page. */
    .global linux_start64
linux_start64:
    /* Record the entry state before anything changes it. PUSHF writes RFLAGS right into the record:
     * the boot stack lies past the loaded file, in memory that may not be the image's yet. */
    lea rsp, [rip + linux_entry + 8]
    pushfq
    cli                             /* no IDT yet: the record keeps the loader's IF */
    mov word ptr [rip + linux_entry + 8], cs
    mov word ptr [rip + linux_entry + 10], ds
    mov word ptr [rip + linux_entry + 12], es
    mov word ptr [rip + linux_entry + 14], ss
    lea rax, [rip + __image_start]
    mov [rip + linux_entry + 16], rax
    /* RDX: how far the image is below a 2 MiB-aligned address. */
    mov rdx, rax
    neg rdx
    and edx, 0x1fffff
    jz 4f
    /* Copy it there, but for its .bss, last byte first, since the two may overlap. The copy starts
     * a page above the image's start at least, so past this code. */
    mov rbx, rsi
    lea rsi, [rip + __data_end]
    mov rcx, rsi
    sub rcx, rax
    dec rsi
    lea rdi, [rsi + rdx]
    std
    rep movsb
    cld
    mov rsi, rbx
4:
    lea rax, [rip + phys64]
    add rax, rdx
    mov edi, {protocol}
    jmp rax

    .section .data.linux, "aw"
    .balign 8
    .global linux_entry
linux_entry:
    .fill 24, 1, 0
"#,
    protocol = const PROTOCOL,
);
