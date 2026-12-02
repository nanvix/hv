// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas that evaluate the descriptors' fields.

use hv_hwspec::bits::*;
use vstd::prelude::*;

verus! {

/// The fields of hv's global IOTLB invalidation.
pub proof fn lemma_global_fields()
    ensures
        0xd2u64 & !0xc0u64 == 0x12,
        bit(0xd2, 7) && bit(0xd2, 6),
{
    assert(0xd2u64 & !0xc0u64 == 0x12) by (bit_vector);
    assert(0xd2u64 & (1u64 << 7u64) != 0 && 0xd2u64 & (1u64 << 6u64) != 0) by (bit_vector);
}

/// The fields of hv's IOTLB invalidation of domain `did`, whose low half is `lo`.
pub proof fn lemma_domain_fields(lo: u64, did: u64)
    requires
        did < 0x1_0000,
        lo == (did << 16u64) | 0xe2,
    ensures
        lo != 0x11,
        lo & !0xc0u64 != 0x12,
        lo & !0xffff_00c0u64 == 0x22,
        bits(lo, 31, 16) == did,
        bit(lo, 7) && bit(lo, 6),
{
    assert(mask(31, 16) == (u64::MAX >> 32u64) & (u64::MAX << 16u64));
    assert({
        &&& lo != 0x11
        &&& lo & !0xc0u64 != 0x12
        &&& lo & !0xffff_00c0u64 == 0x22
        &&& (lo & ((u64::MAX >> 32u64) & (u64::MAX << 16u64))) >> 16u64 == did
        &&& lo & (1u64 << 7u64) != 0 && lo & (1u64 << 6u64) != 0
    }) by (bit_vector)
        requires
            did < 0x1_0000,
            lo == (did << 16u64) | 0xe2,
    ;
}

/// The fields of hv's invalidation wait for `data`, whose low half is `lo`.
pub proof fn lemma_wait_fields(lo: u64, data: u32)
    requires
        lo == ((data as u64) << 32u64) | 0x25,
    ensures
        lo != 0x11,
        lo & !0xc0u64 != 0x12,
        lo & !0xffff_00c0u64 != 0x22,
        lo & 0xffff_ffbf == 0x25,
        (lo >> 32u64) as u32 == data,
{
    assert({
        &&& lo != 0x11
        &&& lo & !0xc0u64 != 0x12
        &&& lo & !0xffff_00c0u64 != 0x22
        &&& lo & 0xffff_ffbf == 0x25
        &&& (lo >> 32u64) as u32 == data
    }) by (bit_vector)
        requires
            lo == ((data as u64) << 32u64) | 0x25,
    ;
}

} // verus!
