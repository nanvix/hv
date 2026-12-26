// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the count's arithmetic.

use vstd::prelude::*;

use hv_hwspec::bits::*;
use hv_hwspec::lapic::timer::divide_value;

verus! {

/// The divide value, from the DCR's bits 3, 1, and 0 as the shifts and masks that the vLAPIC
/// computes with.
pub proof fn lemma_divisor(dcr: u32)
    ensures
        ({
            let v = ((dcr >> 1u32) & 4 | dcr & 3) as u64;
            &&& v < 8
            &&& divide_value(dcr) == if v == 7 {
                1
            } else {
                2u64 << v
            }
            &&& v < 7 ==> 2 <= 2u64 << v <= 128
        }),
{
    let x = dcr as u64;
    let v = ((dcr >> 1u32) & 4 | dcr & 3) as u64;
    assert(mask(3, 3) == 8 && mask(1, 0) == 3) by (compute);
    assert(((x & 8) >> 3u64) << 2u64 | (x & 3) >> 0u64 == v && v < 8) by (bit_vector)
        requires
            x == dcr as u64,
            v == ((dcr >> 1u32) & 4 | dcr & 3) as u64,
    ;
    assert(2u64 << 0u64 == 2 && 2u64 << 1u64 == 4 && 2u64 << 2u64 == 8 && 2u64 << 3u64 == 16 && 2u64
        << 4u64 == 32 && 2u64 << 5u64 == 64 && 2u64 << 6u64 == 128) by (compute);
}

/// The ticks of `n` counts fit in 39 bits, and there are some if `n` isn't 0.
pub proof fn lemma_period_fits(n: u32, divide: u64)
    requires
        1 <= divide <= 128,
    ensures
        n * divide < 0x80_0000_0000,
        n != 0 ==> 0 < n * divide,
{
    assert(n * divide <= u32::MAX * 128) by (nonlinear_arith)
        requires
            n <= u32::MAX,
            divide <= 128,
    ;
    assert(n != 0 ==> 0 < n * divide) by (nonlinear_arith)
        requires
            1 <= divide,
    ;
}

} // verus!
