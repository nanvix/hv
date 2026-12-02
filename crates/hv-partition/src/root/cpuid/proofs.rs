// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bit-level facts behind the root's CPUID view.

use vstd::prelude::*;

verus! {

/// The hypervisor range is the leaves whose top four bits are 4.
#[verifier::bit_vector]
pub(super) proof fn lemma_hypervisor_leaf(leaf: u32)
    ensures
        (leaf >> 28 == 4) == (0x4000_0000 <= leaf && leaf < 0x5000_0000),
{
}

} // verus!
