// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entries that a walk of 32-bit paging reads.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::*;
use hv_hwspec::paging32::*;
use vstd::prelude::*;

verus! {

/// Whether the walk of `la` through the paging structures that `cr3` locates reads an entry in
/// the 8-byte word at `gpa`.
pub open spec fn walk_reads(mem: PhysMem, mode: Paging32Mode, cr3: u64, la: u64, gpa: u64) -> bool {
    let pde = entry32(mem, pde_addr(cr3, la));
    ||| gpa == pde_addr(cr3, la) & !7u64
    ||| bit(pde, 0) && !(mode.pse && bit(pde, 7)) && gpa == pte_addr(pde, la) & !7u64
}

} // verus!
