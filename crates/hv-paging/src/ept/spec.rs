// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The meaning and the encoding of EPT entries, bit by bit (SDM Vol. 3C §31.3.2, Tables 31-1 to
//! 31-7).

use vstd::prelude::*;

use hv_hwspec::addr::Perms;
use hv_hwspec::ept::{EptResult, EptTranslation, ept_leaf_translation};

use super::*;
use crate::table::Leaf;

verus! {

/// The address field of a page's entry at `level`: bits 51:12 of an EPT PTE, 51:21 of an EPT PDE,
/// and 51:30 of an EPT PDPTE.
pub open spec fn page_addr_mask(level: nat) -> u64 {
    if level == 2 {
        0x000f_ffff_ffe0_0000
    } else if level == 3 {
        0x000f_ffff_c000_0000
    } else {
        0x000f_ffff_ffff_f000
    }
}

/// Whether a present entry at `level` maps a page: an EPT PTE, or an EPT PDE or PDPTE with bit 7
/// set.
pub open spec fn is_page(entry: u64, level: nat) -> bool {
    level == 1 || ((level == 2 || level == 3) && entry & 0x80 != 0)
}

/// What `entry` means at `level`: absent unless one of bits 2:0 is set; a page's entry carries
/// its permissions (bits 2:0), its memory type (bits 5:3), IPAT (bit 6), and software's mark
/// (bit 11).
pub open spec fn interp(entry: u64, level: nat) -> Entry<Attrs> {
    if entry & 7 == 0 {
        Entry::Absent
    } else if is_page(entry, level) {
        Entry::Page {
            addr: entry & page_addr_mask(level),
            attrs: Attrs {
                read: entry & 0x1 != 0,
                write: entry & 0x2 != 0,
                execute: entry & 0x4 != 0,
                memtype: ((entry >> 3) & 7) as u8,
                ipat: entry & 0x40 != 0,
                mark: entry & 0x800 != 0,
            },
        }
    } else {
        Entry::Table { addr: entry & 0x000f_ffff_ffff_f000 }
    }
}

/// The flags of an entry at `level` that maps a page with `attrs`: its permissions, memory type,
/// IPAT, and mark, and bit 7 above level 1.
pub open spec fn page_flags(attrs: Attrs, level: nat) -> u64 {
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

/// The entry that hv writes for `e` at `level`: 0 when absent, read, write, and execute for a
/// table, and the page's flags for a page.
pub open spec fn encoding(e: Entry<Attrs>, level: nat) -> u64 {
    match e {
        Entry::Absent => 0,
        Entry::Table { addr } => addr | 0x7,
        Entry::Page { addr, attrs } => addr | page_flags(attrs, level),
    }
}

/// Whether hv writes pages with `attrs`: readable, with a memory type that EPT defines: UC (0), WC
/// (1), WT (4), WP (5), or WB (6).
pub open spec fn attrs_ok(attrs: Attrs) -> bool {
    &&& attrs.read
    &&& (attrs.memtype == 0 || attrs.memtype == 1 || attrs.memtype == 4 || attrs.memtype == 5
        || attrs.memtype == 6)
}

/// The accesses that a page with `attrs` permits.
pub open spec fn perms(attrs: Attrs) -> Perms {
    Perms { read: attrs.read, write: attrs.write, execute: attrs.execute }
}

/// What a processor caches for `leaf` (§31.4.1): the translation of hv's entry for it.
pub open spec fn translation(leaf: Leaf<Attrs>) -> EptTranslation {
    ept_leaf_translation(
        encoding(Entry::Page { addr: leaf.addr, attrs: leaf.attrs }, leaf.level as nat),
        leaf.level as nat,
        perms(leaf.attrs),
    )
}

/// What hardware's walk finds where the view finds `leaf`: an EPT violation where it finds no
/// page.
pub open spec fn walk_result(leaf: Option<Leaf<Attrs>>) -> EptResult {
    match leaf {
        Some(leaf) => EptResult::Translated(translation(leaf)),
        None => EptResult::Violation,
    }
}

} // verus!
