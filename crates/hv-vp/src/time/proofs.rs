// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// The product of two 64-bit values fits in 128 bits, and shifted down by 64 bits, in 64.
pub(super) proof fn lemma_product(tsc: u64, scale: u64)
    ensures
        tsc as nat * scale as nat <= u128::MAX,
        tsc as nat * scale as nat / TWO_64 as nat <= u64::MAX,
{
    assert(tsc as nat * scale as nat <= u128::MAX) by (nonlinear_arith)
        requires
            tsc <= u64::MAX,
            scale <= u64::MAX,
    ;
    assert(tsc as nat * scale as nat / 0x1_0000_0000_0000_0000 <= u64::MAX) by (nonlinear_arith)
        requires
            tsc <= u64::MAX,
            scale <= u64::MAX,
    ;
}

} // verus!
