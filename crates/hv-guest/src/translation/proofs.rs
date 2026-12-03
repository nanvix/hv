// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about translations.

use hv_hwspec::bits::*;
use vstd::prelude::*;

verus! {

/// A protection key, bits 62:59 of an entry, is below 16.
pub(super) proof fn lemma_key_bound(entry: u64)
    ensures
        bits(entry, 62, 59) < 16,
{
    assert(mask(62, 59) == (u64::MAX >> 1u64) & (u64::MAX << 59u64));
    assert((entry & ((u64::MAX >> 1u64) & (u64::MAX << 59u64))) >> 59u64 < 16) by (bit_vector);
}

} // verus!
