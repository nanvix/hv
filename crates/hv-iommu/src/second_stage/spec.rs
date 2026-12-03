// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What second-stage entries mean, in hv-paging's terms, and the ones that hv writes.

use hv_hwspec::addr::{PageSize, Perms};
use hv_hwspec::bits::*;
use hv_hwspec::vtd::{SsTranslation, ss_is_leaf, ss_present};
use hv_paging::format::Entry;
use hv_paging::table::Leaf;
use vstd::prelude::*;

use super::*;

verus! {

/// The translation that hardware's walk finds where the view's walk finds `leaf`, after entries
/// that granted `perms`: the page, its size, and its rights, ANDed with `perms`.
pub open spec fn translation(leaf: Option<Leaf<Rights>>, perms: Perms) -> Option<SsTranslation> {
    match leaf {
        None => None,
        Some(l) => Some(
            SsTranslation {
                page: l.addr,
                size: PageSize::from_level(l.level as nat),
                perms: perms.and(
                    Perms { read: l.attrs.read, write: l.attrs.write, execute: false },
                ),
            },
        ),
    }
}

/// The address field of an entry at `level` that maps a page.
pub open spec fn page_addr_mask(level: nat) -> u64 {
    mask(51, PageSize::from_level(level).shift())
}

/// What `entry` of a table at `level` means (§3.7): absent unless it grants read or write; a
/// page at level 1, or with PS at levels 2 and 3; a table otherwise.
pub open spec fn interp(entry: u64, level: nat) -> Entry<Rights> {
    if !ss_present(entry) {
        Entry::Absent
    } else if ss_is_leaf(entry, level) {
        Entry::Page {
            addr: entry & page_addr_mask(level),
            attrs: Rights { read: bit(entry, 0), write: bit(entry, 1) },
        }
    } else {
        Entry::Table { addr: entry & mask(51, 12) }
    }
}

/// The bits that hv may set in an entry at `level` that maps a page: the address, PS above
/// level 1, R, and W.
pub open spec fn page_bits(level: nat) -> u64 {
    if level == 1 {
        0x000f_ffff_ffff_f003
    } else if level == 2 {
        0x000f_ffff_ffe0_0083
    } else {
        0x000f_ffff_c000_0083
    }
}

/// The bits of an entry that references a table: the address, R, and W.
pub open spec fn table_bits() -> u64 {
    0x000f_ffff_ffff_f003
}

/// Whether `entry` of a table at `level` is one that hv writes: a present entry sets only the
/// bits hv uses, and one that references a table grants both rights.
pub open spec fn wf(entry: u64, level: nat) -> bool {
    if !ss_present(entry) {
        true
    } else if ss_is_leaf(entry, level) {
        entry & !page_bits(level) == 0
    } else {
        entry & !table_bits() == 0 && entry & 3 == 3
    }
}

} // verus!
