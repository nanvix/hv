// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What AMD's I/O page table entries mean, in hv-paging's terms, the ones that hv writes, and the
//! translation that the IOMMU's walk finds where the view's walk finds a page.

use hv_hwspec::addr::{PageSize, Perms};
use hv_hwspec::amdvi::{IoTranslation, IoWalk};
use hv_hwspec::bits::*;
use hv_paging::format::Entry;
use hv_paging::table::Leaf;
use vstd::prelude::*;

use super::*;

verus! {

/// The walk's outcome that hardware finds where the view's walk finds `leaf`, after entries that
/// granted `perms`: the page, its size, and its rights, ANDed with `perms`, or a fault.
pub open spec fn translation(leaf: Option<Leaf<Rights>>, perms: Perms) -> IoWalk {
    match leaf {
        None => IoWalk::Fault,
        Some(l) => IoWalk::Translated(
            IoTranslation {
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

/// What `entry` of a table at `level` means (§2.2.3): absent unless PR (bit 0) is set; a page at
/// levels 1 to 3 if its Next Level (bits 11:9) is 0, with IR (bit 61) and IW (bit 62) its rights;
/// a table otherwise. That's the IOMMU's reading only of the entries that hv writes (`wf`). Where
/// this gives a table, the IOMMU reads Next Level 0 above level 3 as a larger page, and Next Level
/// 7h as a page whose size its address encodes; and it continues a walk at the level that Next
/// Level names, where hv-paging's walk goes one level down. `wf` rules all three out.
pub open spec fn interp(entry: u64, level: nat) -> Entry<Rights> {
    if !bit(entry, 0) {
        Entry::Absent
    } else if bits(entry, 11, 9) == 0 && level <= 3 {
        Entry::Page {
            addr: entry & page_addr_mask(level),
            attrs: Rights { read: bit(entry, 61), write: bit(entry, 62) },
        }
    } else {
        Entry::Table { addr: entry & mask(51, 12) }
    }
}

/// The bits that hv may set in an entry at `level` that maps a page: the address, IR, IW, and PR.
pub open spec fn page_bits(level: nat) -> u64 {
    if level == 1 {
        0x600f_ffff_ffff_f001
    } else if level == 2 {
        0x600f_ffff_ffe0_0001
    } else {
        0x600f_ffff_c000_0001
    }
}

/// The bits of an entry that references a table: the address, Next Level, IR, IW, and PR.
pub open spec fn table_bits() -> u64 {
    0x600f_ffff_ffff_fe01
}

/// Whether `entry` of a table at `level` is one that hv writes: an absent entry is zero, so that
/// it's inert (`amdvi`'s `walk_inert`); a page sets only the bits that hv uses; and a table
/// reference names the level just below and grants both rights.
pub open spec fn wf(entry: u64, level: nat) -> bool {
    if !bit(entry, 0) {
        entry == 0
    } else if bits(entry, 11, 9) == 0 && level <= 3 {
        entry & !page_bits(level) == 0
    } else {
        &&& entry & !table_bits() == 0
        &&& 2 <= level && bits(entry, 11, 9) == level - 1
        &&& bit(entry, 61) && bit(entry, 62)
    }
}

} // verus!
