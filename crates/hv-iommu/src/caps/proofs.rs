// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas that evaluate the capability fields.

use hv_hwspec::bits::*;
use vstd::prelude::*;

verus! {

/// The multi-bit fields of VER_REG and CAP_REG that `Caps::new` extracts with shifts and masks.
pub proof fn lemma_fields(ver: u32, cap: u64)
    ensures
        bits(ver as u64, 7, 4) == ((ver as u64) >> 4u64) & 0xf,
        bits(cap, 2, 0) == cap & 0x7,
        bits(cap, 12, 8) == (cap >> 8u64) & 0x1f,
        bits(cap, 21, 16) == (cap >> 16u64) & 0x3f,
        bits(cap, 33, 24) == (cap >> 24u64) & 0x3ff,
        bits(cap, 47, 40) == (cap >> 40u64) & 0xff,
        bits(cap, 53, 48) == (cap >> 48u64) & 0x3f,
        (cap >> 16u64) & 0x3f <= 0x3f,
        (cap >> 24u64) & 0x3ff <= 0x3ff,
        (cap >> 40u64) & 0xff <= 0xff,
{
    let v = ver as u64;
    assert(bits(v, 7, 4) == (v & ((u64::MAX >> 56u64) & (u64::MAX << 4u64))) >> 4u64);
    assert((v & ((u64::MAX >> 56u64) & (u64::MAX << 4u64))) >> 4u64 == (v >> 4u64) & 0xf)
        by (bit_vector);
    assert(bits(cap, 2, 0) == (cap & ((u64::MAX >> 61u64) & (u64::MAX << 0u64))) >> 0u64);
    assert((cap & ((u64::MAX >> 61u64) & (u64::MAX << 0u64))) >> 0u64 == cap & 0x7) by (bit_vector);
    assert(bits(cap, 12, 8) == (cap & ((u64::MAX >> 51u64) & (u64::MAX << 8u64))) >> 8u64);
    assert((cap & ((u64::MAX >> 51u64) & (u64::MAX << 8u64))) >> 8u64 == (cap >> 8u64) & 0x1f)
        by (bit_vector);
    assert(bits(cap, 21, 16) == (cap & ((u64::MAX >> 42u64) & (u64::MAX << 16u64))) >> 16u64);
    assert((cap & ((u64::MAX >> 42u64) & (u64::MAX << 16u64))) >> 16u64 == (cap >> 16u64) & 0x3f)
        by (bit_vector);
    assert(bits(cap, 53, 48) == (cap & ((u64::MAX >> 10u64) & (u64::MAX << 48u64))) >> 48u64);
    assert((cap & ((u64::MAX >> 10u64) & (u64::MAX << 48u64))) >> 48u64 == (cap >> 48u64) & 0x3f)
        by (bit_vector);
    assert((cap >> 16u64) & 0x3f <= 0x3f) by (bit_vector);
    assert(bits(cap, 33, 24) == (cap & ((u64::MAX >> 30u64) & (u64::MAX << 24u64))) >> 24u64);
    assert((cap & ((u64::MAX >> 30u64) & (u64::MAX << 24u64))) >> 24u64 == (cap >> 24u64) & 0x3ff
        && (cap >> 24u64) & 0x3ff <= 0x3ff) by (bit_vector);
    assert(bits(cap, 47, 40) == (cap & ((u64::MAX >> 16u64) & (u64::MAX << 40u64))) >> 40u64);
    assert((cap & ((u64::MAX >> 16u64) & (u64::MAX << 40u64))) >> 40u64 == (cap >> 40u64) & 0xff
        && (cap >> 40u64) & 0xff <= 0xff) by (bit_vector);
}

} // verus!
