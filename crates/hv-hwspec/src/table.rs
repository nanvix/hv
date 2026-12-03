// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The layout of hierarchical paging structures, which 4-level and 5-level paging, EPT, and VT-d
//! second-stage translation share: 4-KByte tables of 512 8-byte entries, where each level
//! translates 9 address bits above the 12-bit page offset (SDM Vol. 3A §5.2).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The lowest address bit that selects an entry in a table at `level`. Level 1 is a page table,
/// and level 5 a PML5 table.
pub open spec fn level_shift(level: nat) -> u64
    recommends
        1 <= level <= 5,
{
    (12 + 9 * (level - 1)) as u64
}

/// The index of the entry that translates `addr` in a table at `level`.
pub open spec fn table_index(addr: u64, level: nat) -> u64
    recommends
        1 <= level <= 5,
{
    (addr >> level_shift(level)) & 0x1ff
}

/// The address of the entry that translates `addr` in the table at `table`, a table at `level`:
/// bits 51:12 come from `table`, bits 11:3 are the index, and bits 2:0 are 0.
pub open spec fn entry_addr(table: PhysAddr, addr: u64, level: nat) -> PhysAddr
    recommends
        1 <= level <= 5,
{
    (table & mask(51, 12)) | (table_index(addr, level) << 3)
}

} // verus!
