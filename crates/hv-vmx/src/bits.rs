// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Executable counterparts of hv-hwspec's bit-range notation (`hv_hwspec::bits`).

use vstd::prelude::*;

verus! {

/// Whether bit `i` of `v` is set, as `hv_hwspec::bits::bit` states it.
pub fn bit(v: u64, i: u64) -> (r: bool)
    requires
        i < 64,
    ensures
        r == hv_hwspec::bits::bit(v, i),
{
    v & (1u64 << i) != 0
}

/// The mask of bits `hi:lo`, as `hv_hwspec::bits::mask` states it.
pub fn mask(hi: u64, lo: u64) -> (r: u64)
    requires
        lo <= hi < 64,
    ensures
        r == hv_hwspec::bits::mask(hi, lo),
{
    (u64::MAX >> (63 - hi)) & (u64::MAX << lo)
}

/// Bits `hi:lo` of `v`, shifted down to bit 0, as `hv_hwspec::bits::bits` states it.
pub fn bits(v: u64, hi: u64, lo: u64) -> (r: u64)
    requires
        lo <= hi < 64,
    ensures
        r == hv_hwspec::bits::bits(v, hi, lo),
{
    (v & mask(hi, lo)) >> lo
}

} // verus!
