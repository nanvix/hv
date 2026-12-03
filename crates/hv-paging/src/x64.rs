// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The x86-64 format: the entries of 4-level and 5-level paging (SDM Vol. 3A §5.5), which hv's own
//! page tables use.

use vstd::prelude::*;

use crate::format::{Entry, Format};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What an entry that maps a page says besides the page's address (§5.6, §5.9.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attrs {
    /// R/W: the page is writable.
    pub writable: bool,
    /// U/S: user-mode accesses may use the page.
    pub user: bool,
    /// XD: instruction fetches may not use the page.
    pub no_execute: bool,
    /// G: the translation is global.
    pub global: bool,
    /// The PAT entry that selects the page's memory type, 0 to 7: 4 * PAT + 2 * PCD + PWT.
    pub pat: u8,
}

/// The entries of 4-level and 5-level paging. Entries that reference a table set R/W and U/S, so
/// that a page's rights are those of its own entry, and every entry sets the accessed flag, and
/// a page's entry the dirty flag too, so that the processor never writes them (§5.8).
pub struct X64;

/// P, R/W, U/S, and A: an entry that references a table.
const TABLE: u64 = 0x27;

/// Bits 51:12, the address of a table or of a 4 KiB page.
const ADDR: u64 = 0x000f_ffff_ffff_f000;

/// The address field of a page's entry at `level`.
fn page_addr_mask(level: u64) -> (mask: u64)
    ensures
        mask == spec::page_addr_mask(level as nat),
{
    if level == 2 {
        0x000f_ffff_ffe0_0000
    } else if level == 3 {
        0x000f_ffff_c000_0000
    } else {
        ADDR
    }
}

/// The flags of an entry at `level` that maps a page with `attrs`.
fn page_flags(attrs: Attrs, level: u64) -> (flags: u64)
    requires
        attrs.pat < 8,
    ensures
        flags == spec::page_flags(attrs, level as nat),
{
    let pat = attrs.pat as u64;
    let writable: u64 = if attrs.writable {
        0x2
    } else {
        0
    };
    let user: u64 = if attrs.user {
        0x4
    } else {
        0
    };
    let size: u64 = if level == 1 {
        (pat & 4) << 5
    } else {
        0x80 | ((pat & 4) << 10)
    };
    let global: u64 = if attrs.global {
        0x100
    } else {
        0
    };
    let no_execute: u64 = if attrs.no_execute {
        0x8000_0000_0000_0000
    } else {
        0
    };
    0x61 | writable | user | ((pat & 3) << 3) | size | global | no_execute
}

impl Format for X64 {
    type Attrs = Attrs;

    open spec fn interp(entry: u64, level: nat) -> Entry<Attrs> {
        spec::interp(entry, level)
    }

    open spec fn wf(entry: u64, level: nat) -> bool {
        entry == spec::encoding(spec::interp(entry, level), level)
    }

    open spec fn attrs_wf(attrs: Attrs) -> bool {
        attrs.pat < 8
    }

    fn decode(entry: u64, level: u64) -> (e: Entry<Attrs>) {
        if entry & 1 == 0 {
            Entry::Absent
        } else if level == 1 || ((level == 2 || level == 3) && entry & 0x80 != 0) {
            let high: u64 = if level == 1 {
                (entry >> 7) & 1
            } else {
                (entry >> 12) & 1
            };
            let attrs = Attrs {
                writable: entry & 0x2 != 0,
                user: entry & 0x4 != 0,
                no_execute: entry >> 63 != 0,
                global: entry & 0x100 != 0,
                pat: (((entry >> 3) & 3) | (high << 2)) as u8,
            };
            Entry::Page { addr: entry & page_addr_mask(level), attrs }
        } else {
            Entry::Table { addr: entry & ADDR }
        }
    }

    fn encode(e: Entry<Attrs>, level: u64) -> (entry: u64) {
        let entry = match e {
            Entry::Absent => 0,
            Entry::Table { addr } => addr | TABLE,
            Entry::Page { addr, attrs } => addr | page_flags(attrs, level),
        };
        proof {
            proofs::lemma_encoding(e, level as nat);
        }
        entry
    }
}

} // verus!
