// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Executable versions of hv-hwspec's bit-range notation.

use vstd::prelude::*;

verus! {

/// The mask of bits `hi:lo`, inclusive.
#[inline]
pub fn mask(hi: u64, lo: u64) -> (r: u64)
    requires
        lo <= hi < 64,
    ensures
        r == hv_hwspec::bits::mask(hi, lo),
{
    (u64::MAX >> (63 - hi)) & (u64::MAX << lo)
}

/// Whether bit `i` of `v` is set.
#[inline]
pub fn bit(v: u64, i: u64) -> (r: bool)
    requires
        i < 64,
    ensures
        r == hv_hwspec::bits::bit(v, i),
{
    v & (1u64 << i) != 0
}

/// Bits `hi:lo` of `v`, shifted down to bit 0.
#[inline]
pub fn bits(v: u64, hi: u64, lo: u64) -> (r: u64)
    requires
        lo <= hi < 64,
    ensures
        r == hv_hwspec::bits::bits(v, hi, lo),
{
    (v & mask(hi, lo)) >> lo
}

} // verus!
