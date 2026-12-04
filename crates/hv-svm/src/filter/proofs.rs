// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Filling a map decides each of its bits as the policy does.

use hv_hwspec::bits::bit;
use vstd::prelude::*;

use super::spec::*;

verus! {

/// No bit of 0 is set.
pub(super) proof fn lemma_no_bits()
    ensures
        forall|j: u64| j < 64 ==> !#[trigger] bit(0, j),
{
    assert forall|j: u64| j < 64 implies !#[trigger] bit(0, j) by {
        assert(0u64 & (1u64 << j) == 0) by (bit_vector);
    }
}

/// Every bit of `u64::MAX` is set.
pub(super) proof fn lemma_all_bits()
    ensures
        forall|j: u64| j < 64 ==> #[trigger] bit(u64::MAX, j),
{
    assert forall|j: u64| j < 64 implies #[trigger] bit(u64::MAX, j) by {
        assert(0xffff_ffff_ffff_ffffu64 & (1u64 << j) != 0) by (bit_vector)
            requires
                j < 64,
        ;
    }
}

/// Setting bit `k` of `word` leaves the other bits alone.
pub(super) proof fn lemma_set_bit(word: u64, k: u64)
    requires
        k < 64,
    ensures
        forall|j: u64| j < 64 ==> #[trigger] bit(word | (1u64 << k), j) == (bit(word, j) || j == k),
{
    assert forall|j: u64| j < 64 implies #[trigger] bit(word | (1u64 << k), j) == (bit(word, j) || j
        == k) by {
        assert((word | (1u64 << k)) & (1u64 << j) != 0 <==> (word & (1u64 << j) != 0 || j == k))
            by (bit_vector)
            requires
                j < 64,
                k < 64,
        ;
    }
}

/// Storing `word` as word `w` changes only the bits that it holds.
pub(super) proof fn lemma_store_word(words: Seq<u64>, w: int, word: u64)
    requires
        0 <= w < words.len(),
    ensures
        forall|i: int|
            0 <= i < 64 * words.len() ==> #[trigger] bit_set(words.update(w, word), i) == if i / 64
                == w {
                bit(word, (i % 64) as u64)
            } else {
                bit_set(words, i)
            },
{
}

} // verus!
