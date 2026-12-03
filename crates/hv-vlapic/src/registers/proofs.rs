// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the vLAPIC's register reads.

use vstd::prelude::*;

use hv_hwspec::apic::logical_id;
use hv_hwspec::bits::*;

verus! {

/// `logical_id`'s bit ranges as masks; its shift is in range.
pub proof fn lemma_logical_id(id: u32)
    ensures
        logical_id(id) == (((id as u64 & 0xf_fff0) >> 4u64) << 16u64) | (1u64 << (id as u64 & 0xf)),
        id as u64 & 0xf < 16,
{
    assert(mask(19, 4) == 0xf_fff0 && mask(3, 0) == 0xf) by (compute);
    let x = id as u64;
    assert((x & 0xf) >> 0u64 == x & 0xf && x & 0xf < 16) by (bit_vector);
}

/// An xAPIC ICR read, ICR bits 31:0 with the delivery status clear, is one that the model allows.
pub proof fn lemma_icr_read(icr: u64)
    ensures
        icr & 0xffff_efff & !mask(12, 12) == icr & mask(31, 0) & !mask(12, 12),
{
    assert(mask(12, 12) == 0x1000 && mask(31, 0) == 0xffff_ffff) by (compute);
    assert(icr & 0xffff_efff & !0x1000u64 == icr & 0xffff_ffff & !0x1000u64) by (bit_vector);
}

/// A 32-bit value read as 64 bits has bits 63:32 clear.
pub proof fn lemma_u32_wide(x: u32)
    ensures
        (x as u64) >> 32u64 == 0,
{
    assert((x as u64) >> 32u64 == 0) by (bit_vector);
}

} // verus!
