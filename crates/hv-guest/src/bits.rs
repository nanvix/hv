// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Executable versions of hv-hwspec's bit-range notation.

use vstd::prelude::*;

verus! {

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

} // verus!
