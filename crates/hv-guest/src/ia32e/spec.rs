// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entries that a walk of 4-level and 5-level paging reads.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::paging::*;
use vstd::prelude::*;

use crate::table::spec::walk_from_reads;

verus! {

/// Whether a present entry sets a reserved bit, as `reserved(mode)(entry, level)`.
pub open spec fn reserved(mode: PagingMode) -> spec_fn(u64, nat) -> bool {
    |entry: u64, level: nat| reserved_bit_set(mode, entry, level)
}

/// Whether the walk of `la` through the paging structures that `cr3` locates reads the entry at
/// `gpa`.
pub open spec fn walk_reads(mem: PhysMem, mode: PagingMode, cr3: u64, la: u64, gpa: u64) -> bool {
    is_canonical(mode, la) && walk_from_reads(mem, reserved(mode), la, levels(mode), cr3, gpa)
}

} // verus!
