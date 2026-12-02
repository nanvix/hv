// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entries that a walk of PAE paging reads.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::bits::*;
use hv_hwspec::pae::*;
use vstd::prelude::*;

use crate::table::spec::walk_from_reads;

verus! {

/// Whether a present PDE or PTE sets a reserved bit, as `reserved(mode)(entry, level)`.
pub open spec fn reserved(mode: PaeMode) -> spec_fn(u64, nat) -> bool {
    |entry: u64, level: nat| pae_reserved_bit_set(mode, entry, level)
}

/// Whether the walk of `la` through the PDPTE registers `pdptes` reads the entry at `gpa`.
pub open spec fn walk_reads(
    mem: PhysMem,
    mode: PaeMode,
    pdptes: Seq<u64>,
    la: u64,
    gpa: u64,
) -> bool {
    let pdpte = pdptes[bits(la, 31, 30) as int];
    &&& bit(pdpte, 0)
    &&& !pdpte_reserved_bit_set(mode, pdpte)
    &&& walk_from_reads(mem, reserved(mode), la, 2, pdpte & mask(51, 12), gpa)
}

} // verus!
