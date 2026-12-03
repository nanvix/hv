// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Translations of linear addresses: executable values that view as hv-hwspec's.

use vstd::prelude::*;

use crate::bits::{bit, bits, mask};

#[cfg(verus_only)]
use hv_hwspec::{addr, paging};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The size of a page.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PageSize {
    Size4K,
    Size2M,
    /// Only 32-bit paging has 4-MByte pages.
    Size4M,
    Size1G,
}

impl PageSize {
    /// The size of the pages that entries at `level` map: level 1 is a page table, level 2 a page
    /// directory, and level 3 a page-directory-pointer table.
    pub fn from_level(level: u64) -> (size: PageSize)
        requires
            1 <= level <= 3,
        ensures
            size@ == addr::PageSize::from_level(level as nat),
    {
        if level == 1 {
            PageSize::Size4K
        } else if level == 2 {
            PageSize::Size2M
        } else {
            PageSize::Size1G
        }
    }

    /// The binary logarithm of the page size.
    pub fn shift(self) -> (shift: u64)
        ensures
            shift == self@.shift(),
            12 <= shift <= 30,
    {
        match self {
            PageSize::Size4K => 12,
            PageSize::Size2M => 21,
            PageSize::Size4M => 22,
            PageSize::Size1G => 30,
        }
    }
}

/// The access rights that the entries of a translation determine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rights {
    /// R/W is 1 in every entry.
    pub writable: bool,
    /// U/S is 1 in every entry: the address is a user-mode address.
    pub user: bool,
    /// XD is 1 in some entry.
    pub execute_disable: bool,
}

impl Rights {
    /// The rights before any entry is used.
    pub fn unrestricted() -> (rights: Rights)
        ensures
            rights@ == paging::Rights::unrestricted(),
    {
        Rights { writable: true, user: true, execute_disable: false }
    }

    /// The rights after also using `other`.
    pub fn and(self, other: Rights) -> (rights: Rights)
        ensures
            rights@ == self@.and(other@),
    {
        Rights {
            writable: self.writable && other.writable,
            user: self.user && other.user,
            execute_disable: self.execute_disable || other.execute_disable,
        }
    }

    /// The access rights of one entry: R/W, U/S, and XD.
    pub fn of_entry(entry: u64) -> (rights: Rights)
        ensures
            rights@ == paging::entry_rights(entry),
    {
        Rights { writable: bit(entry, 1), user: bit(entry, 2), execute_disable: bit(entry, 63) }
    }
}

/// A translation of a page of linear addresses to guest-physical addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Translation {
    /// The guest-physical address of the page.
    pub page: u64,
    pub size: PageSize,
    pub rights: Rights,
    /// The PAT entry that selects the page's memory type: 4 * PAT + 2 * PCD + PWT.
    pub pat_index: u64,
    /// The G flag.
    pub global: bool,
    /// The protection key, below 16.
    pub pkey: u64,
}

impl Translation {
    /// The translation that a leaf entry at `level` produces, with `rights` from every entry
    /// used.
    pub fn of_leaf(entry: u64, level: u64, rights: Rights) -> (t: Translation)
        requires
            1 <= level <= 3,
        ensures
            t@ == paging::leaf_translation(entry, level as nat, rights@),
            t.pkey < 16,
    {
        let size = PageSize::from_level(level);
        let pat_bit = if level == 1 {
            7
        } else {
            12
        };
        proof {
            proofs::lemma_key_bound(entry);
        }
        Translation {
            page: entry & mask(51, size.shift()),
            size,
            rights,
            pat_index: bits(entry, 4, 3) | (bits(entry, pat_bit, pat_bit) << 2),
            global: bit(entry, 8),
            pkey: bits(entry, 62, 59),
        }
    }
}

/// Why a translation fails.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// A paging-structure entry isn't present: a page fault.
    NotPresent,
    /// A present entry sets a reserved bit: a page fault with RSVD = 1.
    ReservedBit,
    /// The linear address isn't canonical: a general-protection or stack fault.
    NonCanonical,
    /// The translation doesn't permit the access: a page fault with P = 1.
    Denied,
    /// The 8-byte word at this guest-physical address, which holds a paging-structure entry, can't
    /// be read.
    Unreadable(u64),
}

/// The outcome of a walk.
pub type Walk = Result<Translation, Fault>;

} // verus!
