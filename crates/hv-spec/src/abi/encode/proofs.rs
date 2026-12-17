// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

/// `le_bytes(v, n)` has `n` bytes.
pub proof fn lemma_le_bytes_len(v: nat, n: nat)
    ensures
        le_bytes(v, n).len() == n,
    decreases n,
{
    if n > 0 {
        lemma_le_bytes_len(v / 256, (n - 1) as nat);
    }
}

/// The bytes of `v`, lowest first, are the 4 little-endian bytes of `v`.
pub proof fn lemma_le_u32_bytes(v: u32)
    ensures
        seq![v as u8, (v >> 8u32) as u8, (v >> 16u32) as u8, (v >> 24u32) as u8] == le_bytes(
            v as nat,
            4,
        ),
{
    reveal_with_fuel(le_bytes, 5);
    assert(v as u8 == (v % 256) as u8) by (bit_vector);
    assert((v >> 8u32) as u8 == (v / 256 % 256) as u8) by (bit_vector);
    assert((v >> 16u32) as u8 == (v / 256 / 256 % 256) as u8) by (bit_vector);
    assert((v >> 24u32) as u8 == (v / 256 / 256 / 256 % 256) as u8) by (bit_vector);
    assert(seq![v as u8, (v >> 8u32) as u8, (v >> 16u32) as u8, (v >> 24u32) as u8] =~= le_bytes(
        v as nat,
        4,
    ));
}

} // verus!
