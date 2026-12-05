// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The EPT format: the entries of 4-level EPT (SDM Vol. 3C §31.3.2), which the address spaces of
//! hv's partitions use.

use vstd::prelude::*;

use crate::format::{Entry, Format};
use crate::nested::{MemType, Nested, Rights};

#[cfg(verus_keep_ghost)]
pub mod cache;
#[cfg(verus_keep_ghost)]
pub mod model;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_keep_ghost)]
pub mod trace;

verus! {

/// What an EPT entry that maps a page says besides the page's address (§31.3.2, §31.3.7.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attrs {
    /// Bit 0: reads may use the page.
    pub read: bool,
    /// Bit 1: writes may use the page.
    pub write: bool,
    /// Bit 2: instruction fetches may use the page.
    pub execute: bool,
    /// Bits 5:3, the EPT memory type: UC (0), WC (1), WT (4), WP (5), or WB (6).
    pub memtype: u8,
    /// Bit 6, IPAT: the page's memory type ignores the guest's PAT.
    pub ipat: bool,
    /// Bit 11, which the processor ignores (§31.3.2): a mark that software keeps in the page's
    /// entry, such as the one that tells a large mapping's pages from 4 KiB mappings.
    pub mark: bool,
}

/// The entries of 4-level EPT. Entries that reference a table permit every access, so that a
/// page's permissions are those of its own entry. A page's entry permits reads, which rules out
/// write-only pages, which the processor never supports, and execute-only ones, which it may not.
/// The accessed and dirty flags stay clear: hv's EPT pointers don't enable them. Bit 11 of a
/// page's entry, which the processor ignores, carries software's mark.
pub struct Ept;

/// Read, write, and execute: an entry that references a table.
const TABLE: u64 = 0x7;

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
        attrs.memtype < 8,
    ensures
        flags == spec::page_flags(attrs, level as nat),
{
    let read: u64 = if attrs.read {
        0x1
    } else {
        0
    };
    let write: u64 = if attrs.write {
        0x2
    } else {
        0
    };
    let execute: u64 = if attrs.execute {
        0x4
    } else {
        0
    };
    let ipat: u64 = if attrs.ipat {
        0x40
    } else {
        0
    };
    let size: u64 = if level == 1 {
        0
    } else {
        0x80
    };
    let mark: u64 = if attrs.mark {
        0x800
    } else {
        0
    };
    read | write | execute | ((attrs.memtype as u64) << 3) | ipat | size | mark
}

impl Format for Ept {
    type Attrs = Attrs;

    open spec fn interp(entry: u64, level: nat) -> Entry<Attrs> {
        spec::interp(entry, level)
    }

    /// hv's encoding of what the entry means, with valid attributes if it maps a page: EPT
    /// reserves the other memory types, and hv's pages are readable.
    open spec fn wf(entry: u64, level: nat) -> bool {
        &&& entry == spec::encoding(spec::interp(entry, level), level)
        &&& spec::interp(entry, level) matches Entry::Page { attrs, .. } ==> spec::attrs_ok(attrs)
    }

    open spec fn attrs_wf(attrs: Attrs) -> bool {
        spec::attrs_ok(attrs)
    }

    fn decode(entry: u64, level: u64) -> (e: Entry<Attrs>) {
        if entry & 7 == 0 {
            Entry::Absent
        } else if level == 1 || ((level == 2 || level == 3) && entry & 0x80 != 0) {
            let attrs = Attrs {
                read: entry & 0x1 != 0,
                write: entry & 0x2 != 0,
                execute: entry & 0x4 != 0,
                memtype: ((entry >> 3) & 7) as u8,
                ipat: entry & 0x40 != 0,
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

/// EPT as a nested format: a page's entry holds its rights in bits 2:0 and its memory type in
/// bits 5:3, which the guest's PAT combines with unless IPAT (bit 6) is set (§31.3.7.2), and
/// software's mark in bit 11.
impl Nested for Ept {
    open spec fn rights(attrs: Attrs) -> Rights {
        Rights { read: attrs.read, write: attrs.write, execute: attrs.execute }
    }

    open spec fn memtype(attrs: Attrs) -> Option<MemType> {
        MemType::of_code(attrs.memtype)
    }

    open spec fn guest_pat(attrs: Attrs) -> bool {
        !attrs.ipat
    }

    open spec fn mark(attrs: Attrs) -> bool {
        attrs.mark
    }

    open spec fn overrides_pat() -> bool {
        true
    }

    open spec fn page(rights: Rights, memtype: MemType, guest_pat: bool, mark: bool) -> Attrs {
        Attrs {
            read: rights.read,
            write: rights.write,
            execute: rights.execute,
            memtype: memtype.spec_code(),
            ipat: !guest_pat,
            mark,
        }
    }

    proof fn lemma_page(rights: Rights, memtype: MemType, guest_pat: bool, mark: bool) {
        crate::nested::proofs::lemma_code(memtype);
    }

    fn make_page(rights: Rights, memtype: MemType, guest_pat: bool, mark: bool) -> (attrs: Attrs) {
        Attrs {
            read: rights.read,
            write: rights.write,
            execute: rights.execute,
            memtype: memtype.code(),
            ipat: !guest_pat,
            mark,
        }
    }

    fn rights_of(attrs: Attrs) -> (rights: Rights) {
        Rights { read: attrs.read, write: attrs.write, execute: attrs.execute }
    }

    fn memtype_of(attrs: Attrs) -> (m: Option<MemType>) {
        MemType::from_code(attrs.memtype)
    }

    fn marked(attrs: Attrs) -> (mark: bool) {
        attrs.mark
    }
}

} // verus!
