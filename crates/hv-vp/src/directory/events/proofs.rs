// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about a slot's event words.

use vstd::prelude::*;

use super::protocol::within;

verus! {

/// A word's bits are within it, and stay within a word that gains bits.
pub proof fn lemma_within(a: u64, b: u64, bits: u64)
    ensures
        within(a, a),
        within(a, b) ==> within(a, b | bits),
{
    assert(a & !a == 0) by (bit_vector);
    assert(a & !b == 0 ==> a & !(b | bits) == 0) by (bit_vector);
}

} // verus!
