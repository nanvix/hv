// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

verus! {

/// EAX's components among a child's, as a 32-bit or a 64-bit mask.
pub proof fn lemma_components(a: u32)
    ensures
        (a as u64 & 0x2e7u64) == (a & 0x2e7u32) as u64,
{
    assert((a as u64 & 0x2e7u64) == (a & 0x2e7u32) as u64) by (bit_vector);
}

/// Leaf 8000_0008h's address widths, EAX's bytes 0 and 1, as bits.
pub proof fn lemma_widths(x: u32)
    ensures
        x % 0x100 == x & 0xff,
        x / 0x100 % 0x100 == (x >> 8u32) & 0xff,
{
    assert(x % 0x100 == x & 0xff && x / 0x100 % 0x100 == (x >> 8u32) & 0xff) by (bit_vector);
}

} // verus!
