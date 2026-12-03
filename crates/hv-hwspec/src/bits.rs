// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The bit-range notation of the SDM and the VT-d specification, which describe register and
//! table-entry formats as ranges `hi:lo`.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The mask of bits `hi:lo`, inclusive.
pub open spec fn mask(hi: u64, lo: u64) -> u64
    recommends
        lo <= hi < 64,
{
    (u64::MAX >> ((63 - hi) as u64)) & (u64::MAX << lo)
}

/// Whether bit `i` of `v` is set.
pub open spec fn bit(v: u64, i: u64) -> bool
    recommends
        i < 64,
{
    v & (1u64 << i) != 0
}

/// Bits `hi:lo` of `v`, shifted down to bit 0.
pub open spec fn bits(v: u64, hi: u64, lo: u64) -> u64
    recommends
        lo <= hi < 64,
{
    (v & mask(hi, lo)) >> lo
}

} // verus!
