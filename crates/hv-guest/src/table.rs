// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The layout of the paging structures that 4-level, 5-level, and PAE paging share: 4-KByte
//! tables of 512 8-byte entries.

use vstd::prelude::*;

use crate::bits::mask;

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The address of the entry that translates `la` in the table at `table`, a table at `level`.
pub(crate) fn entry_addr(table: u64, la: u64, level: u64) -> (addr: u64)
    requires
        1 <= level <= 5,
    ensures
        addr == hv_hwspec::table::entry_addr(table, la, level as nat),
        addr & 7 == 0,
{
    let index = (la >> (12 + 9 * (level - 1))) & 0x1ff;
    proof {
        proofs::lemma_entry_aligned(table, index);
    }
    (table & mask(51, 12)) | (index << 3)
}

} // verus!
