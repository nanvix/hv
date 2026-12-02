// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The meaning and the encoding of x86-64 page-table entries, bit by bit (SDM Vol. 3A §5.5.4,
//! Tables 5-15 to 5-20).

use vstd::prelude::*;

use hv_hwspec::paging::{Rights, Translation, WalkResult, leaf_translation};

use super::*;
use crate::table::Leaf;

verus! {

/// The address field of a page's entry at `level`: bits 51:12 of a PTE, 51:21 of a PDE, and
/// 51:30 of a PDPTE.
pub open spec fn page_addr_mask(level: nat) -> u64 {
    if level == 2 {
        0x000f_ffff_ffe0_0000
    } else if level == 3 {
        0x000f_ffff_c000_0000
    } else {
        0x000f_ffff_ffff_f000
    }
}

/// Whether a present entry at `level` maps a page: a PTE, or a PDE or PDPTE with PS (bit 7) set.
pub open spec fn is_page(entry: u64, level: nat) -> bool {
    level == 1 || ((level == 2 || level == 3) && entry & 0x80 != 0)
}

/// The PAT index of a page's entry at `level`: PWT (bit 3), PCD (bit 4), and PAT, which is bit 7
/// of a PTE and bit 12 of a PDE or PDPTE (§5.9.2).
pub open spec fn pat_index(entry: u64, level: nat) -> u64 {
    let high = if level == 1 {
        (entry >> 7) & 1
    } else {
        (entry >> 12) & 1
    };
    ((entry >> 3) & 3) | (high << 2)
}

/// What `entry` means at `level`: absent unless P (bit 0) is set; a page's entry carries its R/W
/// (bit 1), U/S (bit 2), G (bit 8), and XD (bit 63) flags and its PAT index.
pub open spec fn interp(entry: u64, level: nat) -> Entry<Attrs> {
    if entry & 1 == 0 {
        Entry::Absent
    } else if is_page(entry, level) {
        Entry::Page {
            addr: entry & page_addr_mask(level),
            attrs: Attrs {
                writable: entry & 0x2 != 0,
                user: entry & 0x4 != 0,
                no_execute: entry >> 63 != 0,
                global: entry & 0x100 != 0,
                pat: pat_index(entry, level) as u8,
            },
        }
    } else {
        Entry::Table { addr: entry & 0x000f_ffff_ffff_f000 }
    }
}

/// The flags of an entry at `level` that maps a page with `attrs`: P, A, and D (bits 0, 5, and
/// 6), PS above level 1, and the attributes.
pub open spec fn page_flags(attrs: Attrs, level: nat) -> u64 {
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

/// The entry that hv writes for `e` at `level`: 0 when absent, P, R/W, U/S, and A for a table, and
/// the page's flags for a page.
pub open spec fn encoding(e: Entry<Attrs>, level: nat) -> u64 {
    match e {
        Entry::Absent => 0,
        Entry::Table { addr } => addr | 0x27,
        Entry::Page { addr, attrs } => addr | page_flags(attrs, level),
    }
}

/// The rights that a page with `attrs` grants (§5.6.1).
pub open spec fn rights(attrs: Attrs) -> Rights {
    Rights { writable: attrs.writable, user: attrs.user, execute_disable: attrs.no_execute }
}

/// What a processor caches for `leaf` (§5.10.2.2): the translation of hv's entry for it.
pub open spec fn translation(leaf: Leaf<Attrs>) -> Translation {
    leaf_translation(
        encoding(Entry::Page { addr: leaf.addr, attrs: leaf.attrs }, leaf.level as nat),
        leaf.level as nat,
        rights(leaf.attrs),
    )
}

/// What hardware's walk finds where the view finds `leaf`.
pub open spec fn walk_result(leaf: Option<Leaf<Attrs>>) -> WalkResult {
    match leaf {
        Some(leaf) => WalkResult::Translated(translation(leaf)),
        None => WalkResult::NotPresent,
    }
}

} // verus!
