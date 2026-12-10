// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the vLAPIC's IPI send path.

use vstd::prelude::*;

use hv_hwspec::apic::{icr_logical, icr_shorthand};
use hv_hwspec::bits::*;
use hv_hwspec::lapic::ipi::xapic_destination;

verus! {

/// The ICR fields that the send path reads, as shifts and masks: the delivery mode (bits 10:8),
/// the destination mode (bit 11), the shorthand (bits 19:18), and the xAPIC destination (bits
/// 63:56).
pub proof fn lemma_icr_fields(icr: u64)
    ensures
        bits(icr, 10, 8) == (icr >> 8u64) & 7,
        icr_logical(icr) == (icr & 0x800 != 0),
        icr_shorthand(icr) == (icr >> 18u64) & 3,
        xapic_destination(icr) == icr >> 56u64,
        icr >> 32u64 <= 0xffff_ffff,
        icr >> 56u64 <= 0xff,
{
    assert(icr >> 32u64 <= 0xffff_ffff && icr >> 56u64 <= 0xff) by (bit_vector);
    assert(mask(10, 8) == 0x700 && mask(19, 18) == 0xc_0000) by (compute);
    assert(mask(63, 56) == 0xff00_0000_0000_0000 && 1u64 << 11u64 == 0x800) by (compute);
    assert((icr & 0x700) >> 8u64 == (icr >> 8u64) & 7 && (icr & 0xc_0000) >> 18u64 == (icr >> 18u64)
        & 3 && (icr & 0xff00_0000_0000_0000) >> 56u64 == icr >> 56u64) by (bit_vector);
}

} // verus!
