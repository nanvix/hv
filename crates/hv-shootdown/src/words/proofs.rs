// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bit facts about the words.

use vstd::prelude::*;

use super::{CLOSED, ID_SHIFT, MAX_GENERATION, closed_of, generation_of, word_of};
use crate::protocol::Word;

verus! {

/// A CPU word built from identifier field `id` and generation `g` shows both.
#[verifier::bit_vector]
pub proof fn lemma_cpu_word(id: u64, g: u64)
    requires
        1 <= id <= 0xffff,
        g <= MAX_GENERATION,
    ensures
        ((id << ID_SHIFT) | g) >> ID_SHIFT == id,
        ((id << ID_SHIFT) | g) & MAX_GENERATION == g,
{
}

/// A generation word built from generation `g` holds it, and is closed exactly when its top bit
/// is set.
#[verifier::bit_vector]
pub proof fn lemma_generation_word(g: u64)
    requires
        g <= MAX_GENERATION,
    ensures
        (g | CLOSED) & MAX_GENERATION == g,
        (g | CLOSED) & CLOSED != 0,
        g & MAX_GENERATION == g,
        g & CLOSED == 0,
{
}

/// A word's identifier field is at most 16 bits.
#[verifier::bit_vector]
pub proof fn lemma_id(w: u64)
    ensures
        w >> ID_SHIFT <= 0xffff,
{
}

/// A word's low 48 bits are at most the largest generation.
#[verifier::bit_vector]
pub proof fn lemma_low(w: u64)
    ensures
        w & MAX_GENERATION <= MAX_GENERATION,
{
}

/// The zero word, which every CPU shows until it first dispatches, shows no partition.
pub proof fn lemma_zero()
    ensures
        word_of(0) == (Word { partition: None, flushed: 0 }),
{
    assert(0u64 >> ID_SHIFT == 0 && 0u64 & MAX_GENERATION == 0) by (bit_vector);
}

/// Setting a generation word's closed bit keeps its generation, and closes it.
pub proof fn lemma_close(w: u64)
    ensures
        generation_of(w | CLOSED) == generation_of(w),
        closed_of(w | CLOSED),
{
    assert((w | CLOSED) & MAX_GENERATION == w & MAX_GENERATION && (w | CLOSED) & CLOSED != 0)
        by (bit_vector);
}

} // verus!
