// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The NPT format: the entries of AMD's nested page tables (AMD64 APM Vol. 2 §15.25), which the
//! address spaces of hv's partitions use under SVM. A nested walk runs in the host's paging mode,
//! so NPT entries are the entries of 4-level x86-64 paging, as hv runs it (`x64`, APM Vol. 2
//! §5.4), and the walk treats every access as a user access.

use vstd::prelude::*;

use crate::format::{Entry, Format};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What an NPT entry that maps a page says besides the page's address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attrs {
    /// R/W (bit 1): writes may use the page.
    pub writable: bool,
    /// NX (bit 63): instruction fetches may not use the page.
    pub no_execute: bool,
    /// The entry of the host's PAT that selects the page's memory type, 0 to 7: 4 * PAT + 2 * PCD
    /// + PWT.
    pub pat: u8,
    /// Bit 11, one of the bits that the processor ignores: a mark that software keeps in the
    /// page's entry, such as the one that tells a large mapping's pages from 4 KiB mappings.
    pub mark: bool,
}

/// The entries of NPT. Every entry sets U/S, since nested walks are user accesses, and entries
/// that reference a table set R/W, so that a page's rights are those of its own entry. Every
/// entry sets the accessed flag, and a page's entry the dirty flag too, so that the processor
/// never writes them. G stays clear.
pub struct Npt;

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
    let size: u64 = if level == 1 {
        (pat & 4) << 5
    } else {
        0x80 | ((pat & 4) << 10)
    };
    let mark: u64 = if attrs.mark {
        0x800
    } else {
        0
    };
    let no_execute: u64 = if attrs.no_execute {
        0x8000_0000_0000_0000
    } else {
        0
    };
    0x65 | writable | ((pat & 3) << 3) | size | mark | no_execute
}

impl Format for Npt {
    type Attrs = Attrs;

    open spec fn interp(entry: u64, level: nat) -> Entry<Attrs> {
        spec::interp(entry, level)
    }

    /// hv's encoding of what the entry means (`spec::encoding`).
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
                no_execute: entry >> 63 != 0,
                pat: (((entry >> 3) & 3) | (high << 2)) as u8,
                mark: entry & 0x800 != 0,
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
