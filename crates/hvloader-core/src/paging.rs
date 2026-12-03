//! The initial page tables that hv starts on.
//!
//! 4-level paging: `[0, identity_end)` is identity-mapped with 2 MiB pages, and hv's segments are
//! mapped with 4 KiB pages. Every mapping is supervisor-only and executable, with PAT entry 0; only
//! the leaf entries restrict writes. The tables live in one range of frames, the PML4 first.

use core::ops::Range;

use hv_abi::boot::PAGE_SIZE;

/// A page table.
pub type Table = [u64; 512];

/// The end of the lower half with 4-level paging; identity maps end at or below it.
pub const LOWER_HALF_END: u64 = 1 << 47;

/// The size of the identity map's pages.
pub const LARGE_PAGE_SIZE: u64 = 1 << 21;

const PRESENT: u64 = 1 << 0;
const WRITABLE: u64 = 1 << 1;
const LARGE: u64 = 1 << 7;
const ADDRESS: u64 = 0x000f_ffff_ffff_f000;

/// The bytes that an entry maps at each level: PT, PD, PDPT, and PML4.
const ENTRY_SPAN: [u64; 4] = [1 << 12, 1 << 21, 1 << 30, 1 << 39];

/// The number of tables that identity-mapping `[0, identity_end)` and mapping the pages in `image`
/// need, at most.
pub fn table_count(identity_end: u64, image: Range<u64>) -> usize {
    let identity = 0..identity_end;
    let [_, pt, pd, pdpt] = ENTRY_SPAN;
    1 + blocks(&identity, pdpt)
        + blocks(&identity, pd)
        + blocks(&image, pdpt)
        + blocks(&image, pd)
        + blocks(&image, pt)
}

/// The number of `size`-aligned blocks of `size` bytes that `range` touches.
fn blocks(range: &Range<u64>, size: u64) -> usize {
    if range.is_empty() {
        return 0;
    }
    ((range.end - 1) / size - range.start / size + 1) as usize
}

/// Builds page tables in zeroed frames.
pub struct Builder<'a> {
    tables: &'a mut [Table],
    base: u64,
    used: usize,
}

impl<'a> Builder<'a> {
    /// Starts with an empty PML4 in `tables[0]`. `tables` are zeroed, sized by [`table_count`], and
    /// start at physical address `base`.
    pub fn new(tables: &'a mut [Table], base: u64) -> Self {
        Self {
            tables,
            base,
            used: 1,
        }
    }

    /// Identity-maps `[0, end)`, read-write; `end` is a multiple of [`LARGE_PAGE_SIZE`], at most
    /// [`LOWER_HALF_END`].
    pub fn identity_map(&mut self, end: u64) {
        assert!(end.is_multiple_of(LARGE_PAGE_SIZE) && end <= LOWER_HALF_END);
        for address in (0..end).step_by(LARGE_PAGE_SIZE as usize) {
            self.map(address, address, 1, LARGE | WRITABLE);
        }
    }

    /// Maps the pages of `virt` to the physical pages that start at `phys`.
    pub fn map_pages(&mut self, virt: Range<u64>, phys: u64, writable: bool) {
        let flags = if writable { WRITABLE } else { 0 };
        for page in virt.clone().step_by(PAGE_SIZE as usize) {
            self.map(page, phys + (page - virt.start), 0, flags);
        }
    }

    fn map(&mut self, virt: u64, phys: u64, level: usize, flags: u64) {
        let mut table = 0;
        for upper in (level + 1..ENTRY_SPAN.len()).rev() {
            table = self.next_table(table, index(virt, upper));
        }
        self.tables[table][index(virt, level)] = phys | flags | PRESENT;
    }

    /// The table that `tables[table][index]` points to, which this allocates if it's absent.
    fn next_table(&mut self, table: usize, index: usize) -> usize {
        let entry = self.tables[table][index];
        if entry & PRESENT != 0 {
            return ((entry & ADDRESS) - self.base) as usize / PAGE_SIZE as usize;
        }
        let next = self.used;
        assert!(next < self.tables.len(), "table_count covers every table");
        self.used += 1;
        self.tables[table][index] = (self.base + next as u64 * PAGE_SIZE) | WRITABLE | PRESENT;
        next
    }
}

fn index(virt: u64, level: usize) -> usize {
    ((virt / ENTRY_SPAN[level]) % 512) as usize
}

#[cfg(test)]
mod tests;
