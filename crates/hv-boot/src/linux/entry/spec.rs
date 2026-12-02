// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the kernel's entry state, GDT, and page tables hold.

use vstd::prelude::*;

use super::{
    BOOT_CS, BOOT_DS, CODE_DESCRIPTOR, CODE_RIGHTS, CR0, CR4, DATA_DESCRIPTOR, DATA_RIGHTS, EFER,
    ENTRY_64, Entry, GDT_SIZE, LARGE, PD, PDPT, RFLAGS, Segment, TABLE, TABLES_SIZE,
};
use crate::bytes::spec::le_u64;
use crate::linux::layout::{END_4G, PLACE_END};
use crate::linux::place::Span;

verus! {

/// The state that the 64-bit boot protocol requires at the entry point, 0x200 past the load
/// address `kernel`: long mode with paging through hv's `tables`, interrupts disabled, RSI at the
/// boot parameters, hv's GDT loaded, CS = `__BOOT_CS`, and DS, ES, and SS = `__BOOT_DS`, both
/// flat.
pub open spec fn entry(kernel: u64, boot_params: u64, tables: u64, gdt: u64) -> Entry {
    Entry {
        rip: (kernel + ENTRY_64) as u64,
        rsi: boot_params,
        rflags: RFLAGS,
        cr0: CR0,
        cr3: tables,
        cr4: CR4,
        efer: EFER,
        gdt_base: gdt,
        gdt_limit: (GDT_SIZE - 1) as u16,
        code: Segment { selector: BOOT_CS, base: 0, limit: 0xffff_ffff, rights: CODE_RIGHTS },
        data: Segment { selector: BOOT_DS, base: 0, limit: 0xffff_ffff, rights: DATA_RIGHTS },
    }
}

/// `b` holds, at `off`, the GDT: two null descriptors, then the code and data segments'.
pub open spec fn gdt(b: Seq<u8>, off: int) -> bool {
    &&& le_u64(b, off) == 0
    &&& le_u64(b, off + 8) == 0
    &&& le_u64(b, off + 16) == CODE_DESCRIPTOR
    &&& le_u64(b, off + 24) == DATA_DESCRIPTOR
}

/// The kernel's window as hv places it: nonempty, below 512 GiB, and under 4 GiB long.
pub open spec fn window(w: Span) -> bool {
    &&& w.start < w.end <= PLACE_END
    &&& w.end - w.start <= u32::MAX
}

/// The first 1 GiB region above 4 GiB that the tables map: the window's first, or the one at
/// 4 GiB.
pub open spec fn high(w: Span) -> int {
    if w.start as int / 0x4000_0000 > 4 {
        w.start as int / 0x4000_0000
    } else {
        4
    }
}

/// How many page directories the tables use: four for the first 4 GiB, and one for each 1 GiB
/// region of the window above them.
pub open spec fn pds(w: Span) -> int {
    if w.end <= END_4G {
        4
    } else {
        (w.end - 1) / 0x4000_0000 + 1 - high(w) + 4
    }
}

/// The 1 GiB region that page directory `p` maps, where `high` is the first one above 4 GiB.
pub open spec fn region_from(high: int, p: int) -> int {
    if p < 4 {
        p
    } else {
        high + p - 4
    }
}

/// The 1 GiB region that page directory `p` maps.
pub open spec fn region(w: Span, p: int) -> int {
    region_from(high(w), p)
}

/// The tables map the 1 GiB region `g`.
pub open spec fn mapped(w: Span, g: int) -> bool {
    0 <= g < 4 || high(w) <= g < high(w) + pds(w) - 4
}

/// The 2 MiB page that the page directories' entry `s` maps, counting their entries in order.
pub open spec fn large(w: Span, s: int) -> int {
    region(w, s / 512) * 512 + s % 512
}

/// The tables' bytes that hv writes, from the PML4: its first entry, the pointers of the mapped
/// regions, and the page directories in use.
pub open spec fn written(w: Span, i: int) -> bool {
    ||| 0 <= i < 8
    ||| PDPT <= i < PD && mapped(w, (i - PDPT) / 8)
    ||| PD <= i < PD + 0x1000 * pds(w)
}

/// `b` holds, at `off`, page tables at the physical address `phys` that map the first 4 GiB and
/// the 1 GiB regions of the kernel's window `w` to themselves, with 2 MiB pages: the PML4's first
/// entry points at the page-directory pointers, the pointer of each mapped region at its page
/// directory, and each page directory's entries at its region's pages, in order. The other bytes
/// are zeros.
pub open spec fn tables(b: Seq<u8>, off: int, phys: int, w: Span) -> bool {
    &&& le_u64(b, off) == phys + PDPT + TABLE
    &&& forall|p: int|
        0 <= p < pds(w) ==> #[trigger] le_u64(b, off + PDPT + 8 * region(w, p)) == phys + PD
            + 0x1000 * p + TABLE
    &&& forall|s: int|
        0 <= s < 512 * pds(w) ==> #[trigger] le_u64(b, off + PD + 8 * s) == large(w, s) * 0x20_0000
            + LARGE
    &&& forall|i: int| 0 <= i < TABLES_SIZE && !written(w, i) ==> #[trigger] b[off + i] == 0
}

} // verus!
