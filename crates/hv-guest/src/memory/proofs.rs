// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about reads of guest-physical memory.

use vstd::prelude::*;

verus! {

/// Clearing the low three bits of an address gives the 8-byte-aligned address of its word, and
/// the low three bits index a byte within it.
pub(super) proof fn lemma_word(gpa: u64)
    ensures
        (gpa & !7u64) & 7 == 0,
        gpa & 7 <= 7,
{
    assert((gpa & !7u64) & 7 == 0 && gpa & 7 <= 7) by (bit_vector);
}

} // verus!
