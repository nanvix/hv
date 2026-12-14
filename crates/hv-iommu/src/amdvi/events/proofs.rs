// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas that evaluate the fields of an event log entry.

use hv_hwspec::bits::*;
use vstd::prelude::*;

verus! {

/// The fields of an entry's bits 63:0, `lo`, that `decode` extracts with shifts and masks.
pub proof fn lemma_fields(lo: u64)
    ensures
        bits(lo, 63, 60) == lo >> 60u64,
        bits(lo, 15, 0) == lo & 0xffff,
        bits(lo, 58, 57) == (lo >> 57u64) & 3,
        bits(lo, 59, 57) == (lo >> 57u64) & 7,
        lo >> 60u64 < 16,
{
    assert(bits(lo, 63, 60) == (lo & ((u64::MAX >> 0u64) & (u64::MAX << 60u64))) >> 60u64);
    assert((lo & ((u64::MAX >> 0u64) & (u64::MAX << 60u64))) >> 60u64 == lo >> 60u64)
        by (bit_vector);
    assert(bits(lo, 15, 0) == (lo & ((u64::MAX >> 48u64) & (u64::MAX << 0u64))) >> 0u64);
    assert((lo & ((u64::MAX >> 48u64) & (u64::MAX << 0u64))) >> 0u64 == lo & 0xffff)
        by (bit_vector);
    assert(bits(lo, 58, 57) == (lo & ((u64::MAX >> 5u64) & (u64::MAX << 57u64))) >> 57u64);
    assert((lo & ((u64::MAX >> 5u64) & (u64::MAX << 57u64))) >> 57u64 == (lo >> 57u64) & 3)
        by (bit_vector);
    assert(bits(lo, 59, 57) == (lo & ((u64::MAX >> 4u64) & (u64::MAX << 57u64))) >> 57u64);
    assert((lo & ((u64::MAX >> 4u64) & (u64::MAX << 57u64))) >> 57u64 == (lo >> 57u64) & 7)
        by (bit_vector);
    assert(lo >> 60u64 < 16) by (bit_vector);
}

} // verus!
