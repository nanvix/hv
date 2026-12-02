// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bounds on the products that calibration computes.

use vstd::prelude::*;

verus! {

/// The product of two 32-bit values fits in 64 bits.
pub(super) proof fn lemma_product_u64(a: u32, b: u32)
    ensures
        (a as int) * (b as int) <= u64::MAX,
{
    assert((a as int) * (b as int) <= (u32::MAX as int) * (u32::MAX as int)) by (nonlinear_arith)
        requires
            a <= u32::MAX,
            b <= u32::MAX,
    ;
}

/// The product of two 64-bit values fits in 128 bits.
pub(super) proof fn lemma_product_u128(a: u64, b: u64)
    ensures
        (a as int) * (b as int) <= u128::MAX,
{
    assert((a as int) * (b as int) <= (u64::MAX as int) * (u64::MAX as int)) by (nonlinear_arith)
        requires
            a <= u64::MAX,
            b <= u64::MAX,
    ;
}

} // verus!
