// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for hv's emulation of the root's ICR writes: the ICR fields as the executable code reads
//! them.

use vstd::prelude::*;

use hv_hwspec::apic::*;
use hv_hwspec::bits::*;

use super::spec::*;

verus! {

/// The ICR fields in the form that the executable code reads them.
pub(super) proof fn lemma_fields(icr: u64)
    ensures
        icr_reserved_clear(icr) == (icr & 0xfff3_2000 == 0),
        bits(icr, 10, 8) == (icr >> 8u64) & 7,
        (icr >> 8u64) & 7 <= 7,
        icr_vector(icr) == icr & 0xff,
        icr & 0xff <= 0xff,
        icr_logical(icr) == (icr & 0x800 != 0),
        icr_shorthand(icr) == (icr >> 18u64) & 3,
        bit(icr, 14) == (icr & 0x4000 != 0),
        bit(icr, 15) == (icr & 0x8000 != 0),
        (icr & 0xc000 == 0x8000) == (icr & 0x4000 == 0 && icr & 0x8000 != 0),
{
    assert(mask(31, 20) == (u64::MAX >> 32u64) & (u64::MAX << 20u64));
    assert(mask(17, 16) == (u64::MAX >> 46u64) & (u64::MAX << 16u64));
    assert(mask(13, 13) == (u64::MAX >> 50u64) & (u64::MAX << 13u64));
    assert(mask(10, 8) == (u64::MAX >> 53u64) & (u64::MAX << 8u64));
    assert(mask(7, 0) == (u64::MAX >> 56u64) & (u64::MAX << 0u64));
    assert(mask(19, 18) == (u64::MAX >> 44u64) & (u64::MAX << 18u64));
    assert(((u64::MAX >> 32u64) & (u64::MAX << 20u64)) | ((u64::MAX >> 46u64) & (u64::MAX << 16u64))
        | ((u64::MAX >> 50u64) & (u64::MAX << 13u64)) == 0xfff3_2000u64) by (bit_vector);
    assert((icr & ((u64::MAX >> 53u64) & (u64::MAX << 8u64))) >> 8u64 == (icr >> 8u64) & 7u64)
        by (bit_vector);
    assert((icr >> 8u64) & 7u64 <= 7u64) by (bit_vector);
    assert((icr & ((u64::MAX >> 56u64) & (u64::MAX << 0u64))) >> 0u64 == icr & 0xffu64)
        by (bit_vector);
    assert(icr & 0xffu64 <= 0xffu64) by (bit_vector);
    assert((icr & ((u64::MAX >> 44u64) & (u64::MAX << 18u64))) >> 18u64 == (icr >> 18u64) & 3u64)
        by (bit_vector);
    assert((icr & (1u64 << 11u64) != 0) == (icr & 0x800u64 != 0)) by (bit_vector);
    assert((icr & (1u64 << 14u64) != 0) == (icr & 0x4000u64 != 0)) by (bit_vector);
    assert((icr & (1u64 << 15u64) != 0) == (icr & 0x8000u64 != 0)) by (bit_vector);
    assert((icr & 0xc000u64 == 0x8000u64) == (icr & 0x4000u64 == 0 && icr & 0x8000u64 != 0))
        by (bit_vector);
}

/// The logical x2APIC ID in the form that the executable code computes it.
pub(super) proof fn lemma_logical_id(id: u32)
    ensures
        (id as u64) & 0xf < 16,
        logical_id(id) == ((((id as u64) >> 4u64) & 0xffff) << 16u64) | (1u64 << ((id as u64)
            & 0xf)),
{
    let v = id as u64;
    assert(mask(19, 4) == (u64::MAX >> 44u64) & (u64::MAX << 4u64));
    assert(mask(3, 0) == (u64::MAX >> 60u64) & (u64::MAX << 0u64));
    assert((v & ((u64::MAX >> 44u64) & (u64::MAX << 4u64))) >> 4u64 == (v >> 4u64) & 0xffffu64)
        by (bit_vector);
    assert((v & ((u64::MAX >> 60u64) & (u64::MAX << 0u64))) >> 0u64 == v & 0xfu64) by (bit_vector);
    assert(v & 0xfu64 < 16u64) by (bit_vector);
}

pub(super) proof fn lemma_append(a: Seq<Effect>, b: Seq<Effect>, e: Effect)
    ensures
        (a + b).push(e) == a + b.push(e),
        a + Seq::<Effect>::empty() == a,
{
    assert((a + b).push(e) =~= a + b.push(e));
    assert(a + Seq::<Effect>::empty() =~= a);
}

} // verus!
