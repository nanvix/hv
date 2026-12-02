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

} // verus!
