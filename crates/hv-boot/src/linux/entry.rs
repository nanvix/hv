// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The processor state in which the root kernel starts: the 64-bit boot protocol's entry
//! (boot.rst, "64-bit Boot Protocol"), as data that hv loads into the root's first vCPU.
//!
//! The kernel starts in long mode at its 64-bit entry point, 0x200 past its load address, with
//! interrupts disabled and RSI pointing at the boot parameters. It needs a GDT with flat segments
//! for `__BOOT_CS` and `__BOOT_DS`, and page tables that map its window, the boot parameters, and
//! the command line to themselves. hv's tables map the first 4 GiB, which hold the boot and
//! firmware blocks and the low memory of the kernel's paging trampoline, and every 1 GiB region
//! that the kernel's window touches, with 2 MiB pages. The kernel loads its own GDT and page
//! tables early on.

use vstd::prelude::*;

use super::layout::END_4G;
use super::place::Span;
use crate::bytes::write_u64;
pub use crate::linux::header::ENTRY_64;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_only)]
use super::layout::PAGE;

verus! {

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

/// The page tables' size: a PML4, a page of page-directory pointers, and [`MAX_PDS`] page
/// directories.
pub const TABLES_SIZE: usize = 0xb000;

/// Where the page-directory pointers are, from the PML4.
pub const PDPT: usize = 0x1000;

/// Where the page directories are, from the PML4.
pub const PD: usize = 0x2000;

/// The page directories: four for the first 4 GiB, and up to five for the 1 GiB regions of a
/// kernel window above 4 GiB, which `init_size`, a 32-bit field, keeps under 4 GiB long.
pub const MAX_PDS: usize = 9;

/// A present, writable entry that points at a table.
pub const TABLE: u64 = 0x3;

/// A present, writable entry that maps a 2 MiB page.
pub const LARGE: u64 = 0x83;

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
/// `boot_params`, hv's page tables at the page-aligned `tables`, which CR3 locates, and hv's GDT
/// at `gdt`.
pub fn entry(kernel: u64, boot_params: u64, tables: u64, gdt: u64) -> (e: Entry)
    requires
        kernel + ENTRY_64 <= u64::MAX,
        tables % PAGE == 0,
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

/// The first 1 GiB region above 4 GiB that the tables map for the kernel's window `window`, and
/// how many page directories they use.
fn regions(window: Span) -> (r: (u64, usize))
    requires
        spec::window(window),
    ensures
        r.0 == spec::high(window) <= 511,
        r.1 == spec::pds(window),
        4 <= r.1 <= MAX_PDS,
{
    let first = window.start / 0x4000_0000;
    let high = if first > 4 {
        first
    } else {
        4
    };
    if window.end <= END_4G {
        return (high, 4);
    }
    proof {
        proofs::lemma_pds(window);
    }
    (high, ((window.end - 1) / 0x4000_0000 + 1 - high) as usize + 4)
}

/// The 1 GiB region that page directory `p` maps, where `high` is the first one above 4 GiB.
fn region(high: u64, p: usize) -> (r: u64)
    requires
        high <= 0x200,
        p <= MAX_PDS,
    ensures
        r == spec::region_from(high as int, p as int),
{
    if p < 4 {
        p as u64
    } else {
        high + (p - 4) as u64
    }
}

/// Writes the page tables at `off` in `b`, whose [`TABLES_SIZE`] bytes there are zeros and lie
/// at the page-aligned physical address `phys`, as the processor finds paging structures: they
/// map the first 4 GiB and the 1 GiB regions of `window`, the kernel's window, to themselves.
pub fn write_tables(b: &mut [u8], off: usize, phys: u64, window: Span)
    requires
        off + TABLES_SIZE <= old(b).len(),
        forall|i: int| off <= i < off + TABLES_SIZE ==> #[trigger] old(b)@[i] == 0,
        phys % PAGE == 0,
        phys + TABLES_SIZE <= END_4G,
        spec::window(window),
    ensures
        spec::tables(final(b)@, off as int, phys as int, window),
        crate::bytes::spec::unchanged(old(b)@, final(b)@, off as int, TABLES_SIZE as int),
{
    let (high, pds) = regions(window);
    write_u64(b, off, phys + PDPT as u64 + TABLE);
    let ghost pml4 = b@;
    let mut p = 0;
    while p < pds
        invariant
            off + TABLES_SIZE <= b.len(),
            phys + TABLES_SIZE <= END_4G,
            spec::window(window),
            high == spec::high(window) <= 511,
            pds == spec::pds(window),
            4 <= pds <= MAX_PDS,
            p <= pds,
            proofs::pointers(b@, pml4, off as int, phys as int, window, p as int),
        decreases pds - p,
    {
        proof {
            proofs::lemma_region(window, p as int);
        }
        let g = region(high, p);
        let ghost before = b@;
        write_u64(b, off + PDPT + 8 * g as usize, phys + (PD + 0x1000 * p) as u64 + TABLE);
        proof {
            proofs::lemma_pointer(before, b@, pml4, off as int, phys as int, window, p as int);
        }
        p += 1;
    }
    let ghost pointed = b@;
    let mut s = 0;
    while s < 512 * pds
        invariant
            off + TABLES_SIZE <= b.len(),
            spec::window(window),
            high == spec::high(window) <= 511,
            pds == spec::pds(window),
            4 <= pds <= MAX_PDS,
            s <= 512 * pds,
            proofs::pages(b@, pointed, off as int, window, s as int),
        decreases 512 * pds - s,
    {
        proof {
            proofs::lemma_region(window, s as int / 512);
        }
        let g = region(high, s / 512);
        let ghost before = b@;
        write_u64(b, off + PD + 8 * s, (g * 512 + (s % 512) as u64) * 0x20_0000 + LARGE);
        proof {
            proofs::lemma_page(before, b@, pointed, off as int, window, s as int);
        }
        s += 1;
    }
    proof {
        proofs::lemma_tables(b@, pml4, pointed, old(b)@, off as int, phys as int, window);
    }
}

} // verus!
