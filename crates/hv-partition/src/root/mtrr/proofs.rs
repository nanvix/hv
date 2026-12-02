// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bit-level facts behind the root's shadow MTRRs.

use vstd::prelude::*;

verus! {

/// The boot shadow's capabilities keep the variable-range count it was given.
#[verifier::bit_vector]
pub(super) proof fn lemma_cap(cap: u64, vcnt: u64)
    requires
        vcnt <= 16,
    ensures
        ((cap & 0x500) | vcnt) & 0xff == vcnt,
{
}

} // verus!
