// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Entry formats: what an entry of a table means, and how a paging format encodes it.

use vstd::prelude::*;

verus! {

/// The bound on every physical address in a table: addresses are at most 52 bits wide (SDM
/// Vol. 3A §5.1.4).
pub const MAX_PHYS: u64 = 0x10_0000_0000_0000;

/// What a table entry does in a walk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry<A> {
    /// Not present: the walk ends without a translation.
    Absent,
    /// References the table at `addr`, one level down.
    Table { addr: u64 },
    /// Maps the page at `addr`, of the size that the entry's level maps, with `attrs`.
    Page { addr: u64, attrs: A },
}

/// The size in bytes of the pages that entries at `level` map: 4 KiB at level 1, 2 MiB at level
/// 2, and 1 GiB at level 3. No entry maps pages at other levels, where the size is 4 KiB below
/// level 1 and 1 GiB above level 3, so that the function is total.
pub open spec fn page_size(level: nat) -> nat {
    if level <= 1 {
        0x1000
    } else if level == 2 {
        0x20_0000
    } else {
        0x4000_0000
    }
}

/// Whether `e` fits in an entry at `level`: tables are referenced from levels 2 to 5 and pages
/// map at levels 1 to 3, and every address is aligned and below [`MAX_PHYS`].
pub open spec fn fits<A>(e: Entry<A>, level: nat) -> bool {
    match e {
        Entry::Absent => 1 <= level <= 5,
        Entry::Table { addr } => 2 <= level <= 5 && addr % 0x1000 == 0 && addr < MAX_PHYS,
        Entry::Page { addr, .. } => {
            &&& 1 <= level <= 3
            &&& addr as nat % page_size(level) == 0
            &&& addr < MAX_PHYS
        },
    }
}

/// Whether format `F` can encode `e` in an entry at `level`: it fits there, and a page's
/// attributes are valid.
pub open spec fn encodable<F: Format>(e: Entry<F::Attrs>, level: nat) -> bool {
    &&& fits(e, level)
    &&& e matches Entry::Page { attrs, .. } ==> F::attrs_wf(attrs)
}

/// A paging format: how the entries of its tables are encoded. Levels count up from 1, the level
/// of the tables whose entries map 4 KiB pages. A format refers to the next table with full
/// rights, so that a translation's rights are those of its page's entry.
pub trait Format: Sized {
    /// What an entry that maps a page says besides the page's address, such as its rights.
    type Attrs: Copy;

    /// What `entry` means in a table at `level`.
    spec fn interp(entry: u64, level: nat) -> Entry<Self::Attrs>;

    /// Whether `entry` is well formed at `level`: hardware reads it as `interp` says, and it sets
    /// no reserved bit.
    spec fn wf(entry: u64, level: nat) -> bool;

    /// Whether `attrs` are valid attributes of a page.
    spec fn attrs_wf(attrs: Self::Attrs) -> bool;

    /// Decodes `entry` of a table at `level`.
    fn decode(entry: u64, level: u64) -> (e: Entry<Self::Attrs>)
        requires
            1 <= level <= 5,
        ensures
            e == Self::interp(entry, level as nat),
    ;

    /// Encodes `e` for a table at `level` (`encodable`, spelled out for the trait's sake).
    fn encode(e: Entry<Self::Attrs>, level: u64) -> (entry: u64)
        requires
            fits(e, level as nat),
            e matches Entry::Page { attrs, .. } ==> Self::attrs_wf(attrs),
        ensures
            Self::interp(entry, level as nat) == e,
            Self::wf(entry, level as nat),
    ;
}

} // verus!
