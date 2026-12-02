// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The processor state in which the root kernel starts: the 64-bit boot protocol's entry
//! (boot.rst, "64-bit Boot Protocol"), as data that hv loads into the root's first vCPU.
//!
//! The kernel starts in long mode at its 64-bit entry point, 0x200 past its load address, with
//! interrupts disabled and RSI pointing at the boot parameters. It needs a GDT with flat segments
//! for `__BOOT_CS` and `__BOOT_DS`, and page tables that map its window, the boot parameters, and
//! the command line to themselves. The kernel loads its own GDT and page tables early on.

use vstd::prelude::*;

use crate::bytes::write_u64;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The 64-bit entry point's offset from the kernel's load address.
pub const ENTRY_64: u64 = 0x200;

/// `__BOOT_CS`: the selector of the kernel's code segment.
pub const BOOT_CS: u16 = 0x10;

/// `__BOOT_DS`: the selector of the kernel's data segment, for DS, ES, and SS.
pub const BOOT_DS: u16 = 0x18;

/// The GDT's size: two null descriptors, then those of `__BOOT_CS` and `__BOOT_DS`.
pub const GDT_SIZE: usize = 32;

/// A flat 64-bit code segment: execute/read, accessed, present, long mode, 4 KiB granularity.
pub const CODE_DESCRIPTOR: u64 = 0x00af_9b00_0000_ffff;

/// A flat data segment: read/write, accessed, present, 32-bit, 4 KiB granularity.
pub const DATA_DESCRIPTOR: u64 = 0x00cf_9300_0000_ffff;

/// The code segment's access rights: its descriptor's bits 40-47 and 52-55, as bits 0-7 and
/// 12-15, the layout of VMX's guest access-rights fields.
pub const CODE_RIGHTS: u16 = 0xa09b;

/// The data segment's access rights.
pub const DATA_RIGHTS: u16 = 0xc093;

/// CR0: PE, MP, ET, NE, WP, and PG.
pub const CR0: u64 = 0x8001_0033;

/// CR4: PAE, for 4-level paging.
pub const CR4: u64 = 0x20;

/// EFER: LME and LMA, for long mode.
pub const EFER: u64 = 0x500;

/// RFLAGS: only the reserved bit 1, so interrupts are disabled.
pub const RFLAGS: u64 = 0x2;

/// A segment register as loading its selector leaves it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    pub selector: u16,
    pub base: u64,
    /// The limit, in bytes.
    pub limit: u32,
    /// The access rights, as [`CODE_RIGHTS`] lays them out.
    pub rights: u16,
}

/// The processor state at the kernel's 64-bit entry point. The other general-purpose registers
/// don't matter, and FS, GS, LDTR, TR, and the IDT aren't used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    pub rip: u64,
    /// The boot parameters.
    pub rsi: u64,
    pub rflags: u64,
    pub cr0: u64,
    /// The PML4 of hv's page tables.
    pub cr3: u64,
    pub cr4: u64,
    pub efer: u64,
    pub gdt_base: u64,
    pub gdt_limit: u16,
    /// CS.
    pub code: Segment,
    /// DS, ES, and SS.
    pub data: Segment,
}

/// The state in which the kernel loaded at `kernel` starts, with its boot parameters at
/// `boot_params`, hv's page tables at `tables`, and hv's GDT at `gdt`.
pub fn entry(kernel: u64, boot_params: u64, tables: u64, gdt: u64) -> (e: Entry)
    requires
        kernel + ENTRY_64 <= u64::MAX,
    ensures
        e == spec::entry(kernel, boot_params, tables, gdt),
{
    Entry {
        rip: kernel + ENTRY_64,
        rsi: boot_params,
        rflags: RFLAGS,
        cr0: CR0,
        cr3: tables,
        cr4: CR4,
        efer: EFER,
        gdt_base: gdt,
        gdt_limit: GDT_SIZE as u16 - 1,
        code: Segment { selector: BOOT_CS, base: 0, limit: 0xffff_ffff, rights: CODE_RIGHTS },
        data: Segment { selector: BOOT_DS, base: 0, limit: 0xffff_ffff, rights: DATA_RIGHTS },
    }
}

/// Writes the GDT at `off` in `b`.
pub fn write_gdt(b: &mut [u8], off: usize)
    requires
        off + GDT_SIZE <= old(b).len(),
    ensures
        spec::gdt(final(b)@, off as int),
        crate::bytes::spec::unchanged(old(b)@, final(b)@, off as int, GDT_SIZE as int),
{
    write_u64(b, off, 0);
    write_u64(b, off + 8, 0);
    write_u64(b, off + 16, CODE_DESCRIPTOR);
    write_u64(b, off + 24, DATA_DESCRIPTOR);
}

} // verus!
