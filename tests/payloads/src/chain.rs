// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A Linux boot-protocol loader, for native runs. It boots the payload's own flat image, which
//! QEMU passes as the PVH module, the way hv's root loader would (docs/PLAN.md section 4.2,
//! `linux-direct-boot`), at an address other than the image's preferred one: with a zero page that
//! holds the image's setup header, the command line, the memory map, and the RSDP, on the
//! identity-mapped boot page tables, with CS = 0x10 and DS = ES = SS = 0x18 of a flat GDT,
//! interrupts off, no IDT, and RSI pointing at the zero page. That runs the Linux entry natively.
//! hv's root loader aligns the image, though, and this one doesn't, so here the entry also moves it.

use core::arch::asm;
use core::slice;

use crate::acpi;
use crate::boot::{self, Info};
use crate::console::println;

/// Where the image goes: away from the payload, and off the 2 MiB alignment that its
/// kernel_alignment asks for, as OpenVMM's address for a child's kernel is. So the image first moves
/// itself up to the next such address, `START`, from which it takes its init_size. It moves by one
/// page, the least it can, so that the copy overlaps the original.
const LOAD: u64 = 0x11f_f000;
const START: u64 = LOAD.next_multiple_of(0x20_0000);
/// The 64-bit entry, this far into the protected-mode part.
const ENTRY: usize = 0x200;
/// The boot block: the zero page, the command line, and the GDT, each in its own page.
const BLOCK: u64 = 0xf0_0000;
const BLOCK_SIZE: u64 = 0x3000;
const CMDLINE: usize = 0x1000;
const GDT: usize = 0x2000;
/// The setup header's fields that the loader reads or writes, by offset in the image and in the
/// zero page (the kernel's `Documentation/arch/x86/boot.rst`).
const SETUP_SECTS: usize = 0x1f1;
const SYSSIZE: usize = 0x1f4;
const BOOT_FLAG: usize = 0x1fe;
const JUMP: usize = 0x201;
const HEADER: usize = 0x202;
const VERSION: usize = 0x206;
const TYPE_OF_LOADER: usize = 0x210;
const CMD_LINE_PTR: usize = 0x228;
const XLOADFLAGS: usize = 0x236;
const INIT_SIZE: usize = 0x260;
/// The zero page's ACPI RSDP address.
const ACPI_RSDP_ADDR: usize = 0x070;
/// The header's end can't lie past this.
const HEADER_MAX: usize = 0x290;
/// The zero page's memory map: its entry count, and its 20-byte entries.
const E820_ENTRIES: usize = 0x1e8;
const E820_TABLE: usize = 0x2d0;
const E820_MAX: usize = 128;
/// XLF_KERNEL_64: the image has the 64-bit entry, 0x200 bytes into it.
const KERNEL_64: u64 = 1 << 0;
/// The GDT: 64-bit code at 0x10 (`__BOOT_CS`), and data at 0x18 (`__BOOT_DS`), both flat.
const GDT_ENTRIES: [u64; 4] = [0, 0, 0x00af_9b00_0000_ffff, 0x00cf_9300_0000_ffff];

/// Boots the PVH loader's first module through the Linux boot protocol, with the payload's
/// command line and memory map. Returns why it can't.
pub fn boot(info: &Info) -> &'static str {
    let Some((address, size)) = info.module else {
        return "the PVH loader passed no module";
    };
    // SAFETY: the PVH loader put the module in RAM, which the boot page tables identity-map.
    let image = unsafe { slice::from_raw_parts(address as *const u8, size as usize) };
    let field = |offset: usize, len: usize| {
        let mut value = [0; 8];
        if let Some(bytes) = image.get(offset..offset + len) {
            value[..len].copy_from_slice(bytes);
        }
        u64::from_le_bytes(value)
    };
    let header_end = HEADER + field(JUMP, 1) as usize;
    let valid = field(BOOT_FLAG, 2) == 0xaa55
        && field(HEADER, 4) == u64::from(u32::from_le_bytes(*b"HdrS"))
        && (HEADER + 4..=HEADER_MAX).contains(&header_end);
    if !valid {
        return "the module isn't a bzImage";
    }
    if field(VERSION, 2) < 0x20c || field(XLOADFLAGS, 2) & KERNEL_64 == 0 {
        return "the bzImage has no 64-bit entry";
    }
    let offset = (field(SETUP_SECTS, 1) as usize + 1) * 512;
    let Some(available) = image.len().checked_sub(offset) else {
        return "the bzImage has no protected-mode part";
    };
    // syssize counts 16-byte paragraphs, so the file can end up to 15 bytes into the last one.
    let expected = field(SYSSIZE, 4) as usize * 16;
    if expected > available + 15 {
        return "the bzImage is truncated";
    }
    let len = expected.min(available);
    if len <= ENTRY {
        return "the bzImage ends before its 64-bit entry";
    }
    let init_size = field(INIT_SIZE, 4).max(len as u64);
    let cmdline = (info.cmdline.as_ptr() as u64, info.cmdline.len() as u64 + 1);
    let used = [
        (boot::image_base(), boot::image_size()),
        (address, size),
        (info.address, info.size),
        cmdline,
    ];
    let free = |base: u64, len: u64| {
        let mut ram = info.memory.regions().iter().filter(|r| r.is_ram());
        ram.any(|region| region.holds(base, len))
            && used
                .iter()
                .all(|&(used, size)| used + size <= base || base + len <= used)
    };
    if !free(LOAD, START - LOAD + init_size) || !free(BLOCK, BLOCK_SIZE) {
        return "the image or its zero page doesn't fit at 18 MiB";
    }
    // SAFETY: the block is RAM that nothing else uses, which the boot page tables identity-map.
    let block = unsafe { slice::from_raw_parts_mut(BLOCK as *mut u8, BLOCK_SIZE as usize) };
    block.fill(0);
    block[SETUP_SECTS..header_end].copy_from_slice(&image[SETUP_SECTS..header_end]);
    block[TYPE_OF_LOADER] = 0xff;
    let rsdp = acpi::rsdp(info.rsdp);
    block[ACPI_RSDP_ADDR..ACPI_RSDP_ADDR + 8].copy_from_slice(&rsdp.to_le_bytes());
    let cmdline_ptr = (BLOCK as usize + CMDLINE) as u32;
    block[CMD_LINE_PTR..CMD_LINE_PTR + 4].copy_from_slice(&cmdline_ptr.to_le_bytes());
    let regions = &info.memory.regions()[..info.memory.regions().len().min(E820_MAX)];
    block[E820_ENTRIES] = regions.len() as u8;
    let table = block[E820_TABLE..].as_chunks_mut::<20>().0;
    for (region, entry) in regions.iter().zip(table) {
        entry[..8].copy_from_slice(&region.base.to_le_bytes());
        entry[8..16].copy_from_slice(&region.size.to_le_bytes());
        entry[16..].copy_from_slice(&region.kind.to_le_bytes());
    }
    let words = info.cmdline.len().min(CMDLINE - 1);
    block[CMDLINE..CMDLINE + words].copy_from_slice(&info.cmdline[..words]);
    let gdt = block[GDT..].as_chunks_mut::<8>().0;
    for (descriptor, slot) in GDT_ENTRIES.iter().zip(gdt) {
        *slot = descriptor.to_le_bytes();
    }
    // SAFETY: [LOAD, START + init_size) is RAM that nothing else uses, identity-mapped, and `len` is
    // at most init_size.
    let load = unsafe { slice::from_raw_parts_mut(LOAD as *mut u8, len) };
    load.copy_from_slice(&image[offset..offset + len]);
    println!("payloads: booting the module through the Linux boot protocol at {LOAD:#x}");
    // SAFETY: the image's 64-bit entry lies in the copied bytes, and its zero page is ready.
    unsafe { enter(LOAD + ENTRY as u64, BLOCK) }
}

/// Enters the 64-bit entry `entry` the way hv's root loader does: on the boot block's GDT, with
/// CS = 0x10 and DS = ES = SS = 0x18, interrupts off, no IDT, and RSI = `zero_page`.
///
/// # Safety
///
/// `entry` is the 64-bit entry of a Linux boot-protocol image in RAM, identity-mapped, and
/// `zero_page` its zero page.
unsafe fn enter(entry: u64, zero_page: u64) -> ! {
    #[repr(C, packed)]
    struct Pointer {
        limit: u16,
        base: u64,
    }
    let gdtr = Pointer {
        limit: (size_of_val(&GDT_ENTRIES) - 1) as u16,
        base: BLOCK + GDT as u64,
    };
    let idtr = Pointer { limit: 0, base: 0 };
    // SAFETY: the caller guarantees the entry and its zero page; the GDT is in the boot block.
    unsafe {
        asm!(
            "cli",
            "lgdt [{gdtr}]",
            "lidt [{idtr}]",
            "mov ds, ax",
            "mov es, ax",
            "mov ss, ax",
            "push 0x10",
            "push {entry}",
            "retfq",
            gdtr = in(reg) &gdtr,
            idtr = in(reg) &idtr,
            entry = in(reg) entry,
            in("rax") 0x18,
            in("rsi") zero_page,
            options(noreturn),
        )
    }
}
