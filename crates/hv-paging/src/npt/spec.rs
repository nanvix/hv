// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The meaning and the encoding of NPT entries, bit by bit: those of x86-64 entries (`x64::spec`),
//! with U/S, A, and D set, G clear, and the mark in bit 11.

use vstd::prelude::*;

use hv_hwspec::addr::Perms;
use hv_hwspec::svm::memtype::NestedMemType;
use hv_hwspec::svm::npt::{NptResult, NptTranslation, npt_leaf_translation};

pub use crate::x64::spec::{is_page, page_addr_mask, pat_index};

use super::*;
use crate::hv::PAT;
use crate::table::Leaf;

verus! {

/// The memory-type code that entry `index` of hv's PAT (`hv::PAT`) holds: an MTRR's code, or 7
/// for UC-, which MTRRs don't have.
pub open spec fn pat_code(index: u8) -> u8 {
    ((PAT >> (8 * index as u64)) & 0xff) as u8
}

/// The entry of hv's PAT that holds `memtype`.
pub open spec fn pat_of(memtype: MemType) -> u8 {
    match memtype {
        MemType::WriteBack => 0,
        MemType::WriteThrough => 1,
        MemType::Uncacheable => 3,
        MemType::WriteCombining => 4,
        MemType::WriteProtected => 5,
    }
}

/// `memtype` as hv-hwspec's model of memory types under nested paging names it.
pub open spec fn nested_type(memtype: MemType) -> NestedMemType {
    match memtype {
        MemType::Uncacheable => NestedMemType::Uc,
        MemType::WriteCombining => NestedMemType::Wc,
        MemType::WriteThrough => NestedMemType::Wt,
        MemType::WriteProtected => NestedMemType::Wp,
        MemType::WriteBack => NestedMemType::Wb,
    }
}

/// What `entry` means at `level`: absent unless P (bit 0) is set; a page's entry carries its R/W
/// (bit 1) and NX (bit 63) flags, its PAT index, and the mark (bit 11).
pub open spec fn interp(entry: u64, level: nat) -> Entry<Attrs> {
    if entry & 1 == 0 {
        Entry::Absent
    } else if is_page(entry, level) {
        Entry::Page {
            addr: entry & page_addr_mask(level),
            attrs: Attrs {
                writable: entry & 0x2 != 0,
                no_execute: entry >> 63 != 0,
                pat: pat_index(entry, level) as u8,
                mark: entry & 0x800 != 0,
            },
        }
    } else {
        Entry::Table { addr: entry & 0x000f_ffff_ffff_f000 }
    }
}

/// The flags of an entry at `level` that maps a page with `attrs`: P, U/S, A, and D (bits 0, 2,
/// 5, and 6), PS above level 1, and the attributes.
pub open spec fn page_flags(attrs: Attrs, level: nat) -> u64 {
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

/// The entry that hv writes for `e` at `level`: 0 when absent, P, R/W, U/S, A, and the ignored bit
/// 6 for a table, and the page's flags for a page.
pub open spec fn encoding(e: Entry<Attrs>, level: nat) -> u64 {
    match e {
        Entry::Absent => 0,
        Entry::Table { addr } => addr | 0x67,
        Entry::Page { addr, attrs } => addr | page_flags(attrs, level),
    }
}

/// The accesses that a page with `attrs` permits: every nested access is a user access, so any
/// access, a write if the page is writable, and an instruction fetch unless it's no-execute.
pub open spec fn perms(attrs: Attrs) -> Perms {
    Perms { read: true, write: attrs.writable, execute: !attrs.no_execute }
}

/// What a processor caches for `leaf` (APM Vol. 2 §15.25): the translation of hv's entry for it.
pub open spec fn translation(leaf: Leaf<Attrs>) -> NptTranslation {
    npt_leaf_translation(
        encoding(Entry::Page { addr: leaf.addr, attrs: leaf.attrs }, leaf.level as nat),
        leaf.level as nat,
        perms(leaf.attrs),
    )
}

/// What hardware's nested walk finds where the view finds `leaf`: a nested page fault on a
/// missing entry where it finds no page.
pub open spec fn walk_result(leaf: Option<Leaf<Attrs>>) -> NptResult {
    match leaf {
        Some(leaf) => NptResult::Translated(translation(leaf)),
        None => NptResult::NotPresent,
    }
}

} // verus!
