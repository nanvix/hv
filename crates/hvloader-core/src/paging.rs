//! The initial page tables that hv starts on.
//!
//! 4-level paging: [`Identity`] says what they identity-map, and hv's segments are mapped with 4 KiB
//! pages. Every mapping is supervisor-only and executable; only the leaf entries restrict writes.
//! All use PAT entry 0, so that the MTRRs decide the memory types, but for the identity map's 1 GiB
//! pages, which use entry 3. The tables live in one range of frames, the PML4 first.

use core::fmt;
use core::ops::Range;

use hv_abi::boot::PAGE_SIZE;
use hv_boot::map::{Kind, holds_memory};

/// A page table.
pub type Table = [u64; 512];

/// The end of the lower half with 4-level paging; identity maps end at or below it.
pub const LOWER_HALF_END: u64 = 1 << 47;

/// The identity map covers at least the first 4 GiB, which hold the local APIC and other MMIO.
const MIN_IDENTITY_END: u64 = 4 << 30;

/// The size of the identity map's smaller pages.
const LARGE_PAGE_SIZE: u64 = 1 << 21;

/// The size of the identity map's larger pages.
const HUGE_PAGE_SIZE: u64 = 1 << 30;

const PRESENT: u64 = 1 << 0;
const WRITABLE: u64 = 1 << 1;
/// PWT and PCD, which select PAT entry 3.
const UNCACHED: u64 = 1 << 3 | 1 << 4;
const LARGE: u64 = 1 << 7;
const ADDRESS: u64 = 0x000f_ffff_ffff_f000;

/// The bytes that an entry maps at each level: PT, PD, PDPT, and PML4.
const ENTRY_SPAN: [u64; 4] = [1 << 12, 1 << 21, 1 << 30, 1 << 39];

/// What the tables identity-map: `[0, end)`, which holds the first 4 GiB, all of the memory, the
/// framebuffer, and the other ranges that the firmware's memory map lists below 128 TiB.
///
/// The gigabytes that hold any of the first three take 2 MiB pages. Past them lie only MMIO and
/// addresses that nothing answers, and each whole gigabyte takes one page, where the processor has
/// 1 GiB pages. So the tables stay small however far the firmware's map reaches. The MTRRs may give
/// such a page several memory types, and then the processor's behavior is undefined, unless the
/// page itself asks for the strictest of them (SDM Vol. 3A §14.11.9; APM Vol. 2 §7.7.4). So it's
/// UC, which suits all that hv reads there: the registers and the configuration space of devices.
/// The framebuffer's gigabytes keep the smaller pages, since the MTRRs may make it write-combining.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Identity {
    end: u64,
    memory_end: u64,
    framebuffer: Range<u64>,
    huge_pages: bool,
}

impl Identity {
    /// The map for a machine whose memory map lists `ranges`, with the `framebuffer`, which is empty
    /// if there's none. It may take 1 GiB pages if `huge_pages`: the processor has them, and PAT
    /// entry 3 is UC. A range without memory past 128 TiB is left out, since hv needs nothing there.
    pub fn new(
        ranges: impl IntoIterator<Item = (Kind, Range<u64>)>,
        framebuffer: Range<u64>,
        huge_pages: bool,
    ) -> Result<Self, TooHigh> {
        let below = |what, range: &Range<u64>| {
            let range = range.clone();
            (range.end <= LOWER_HALF_END)
                .then_some(range.end)
                .ok_or(TooHigh { what, range })
        };
        let mut memory_end = MIN_IDENTITY_END;
        let mut end = below("the framebuffer", &framebuffer)?;
        for (kind, range) in ranges {
            if holds_memory(kind) {
                memory_end = memory_end.max(below("memory", &range)?);
            } else if range.start < LOWER_HALF_END {
                end = end.max(range.end.min(LOWER_HALF_END));
            }
        }
        Ok(Self {
            end: end.max(memory_end).next_multiple_of(LARGE_PAGE_SIZE),
            memory_end,
            framebuffer,
            huge_pages,
        })
    }

    /// The end of the map, a multiple of 2 MiB, at most [`LOWER_HALF_END`].
    pub fn end(&self) -> u64 {
        self.end
    }

    /// The gigabytes that the map holds, the last one in part if the map ends within it: where each
    /// starts, and whether one page maps it.
    fn gigabytes(&self) -> impl Iterator<Item = (u64, bool)> {
        (0..self.end)
            .step_by(HUGE_PAGE_SIZE as usize)
            .map(move |start| (start, self.huge(start)))
    }

    /// Whether one page maps the gigabyte at `start`: the map holds all of it, past the memory and
    /// apart from the framebuffer.
    fn huge(&self, start: u64) -> bool {
        let end = start + HUGE_PAGE_SIZE;
        let apart = self.framebuffer.end <= start || end <= self.framebuffer.start;
        self.huge_pages && end <= self.end && self.memory_end <= start && apart
    }
}

/// What the tables would have to map past 128 TiB, where the lower half ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TooHigh {
    what: &'static str,
    range: Range<u64>,
}

impl fmt::Display for TooHigh {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Range { start, end } = self.range;
        write!(
            f,
            "{} at {start:#x}..{end:#x} ends above 128 TiB",
            self.what
        )
    }
}

/// The number of tables that `identity` and mapping the pages in `image` need, at most.
pub fn table_count(identity: &Identity, image: Range<u64>) -> usize {
    let [_, pt, pd, pdpt] = ENTRY_SPAN;
    1 + blocks(&(0..identity.end), pdpt)
        + identity.gigabytes().filter(|(_, huge)| !huge).count()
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

    /// Maps what `identity` says, read-write.
    pub fn identity_map(&mut self, identity: &Identity) {
        for (start, huge) in identity.gigabytes() {
            if huge {
                self.map(start, start, 2, LARGE | UNCACHED | WRITABLE);
                continue;
            }
            let end = identity.end.min(start + HUGE_PAGE_SIZE);
            for address in (start..end).step_by(LARGE_PAGE_SIZE as usize) {
                self.map(address, address, 1, LARGE | WRITABLE);
            }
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
