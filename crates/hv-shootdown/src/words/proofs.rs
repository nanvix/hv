// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bit facts about the words.

use vstd::prelude::*;

use super::{CLOSED, closed_of, generation_of, word_of};
use crate::protocol::Word;

verus! {

/// A CPU word built from identifier field `id` and generation `g` shows both.
#[verifier::bit_vector]
pub proof fn lemma_cpu_word(id: u64, g: u64)
    requires
        1 <= id <= 0xffff,
        g <= 0xffff_ffff_ffff,
    ensures
        ((id << 48) | g) >> 48 == id,
        ((id << 48) | g) & 0xffff_ffff_ffff == g,
{
}

/// A generation word built from generation `g` holds it, and is closed exactly when its top bit
/// is set.
#[verifier::bit_vector]
pub proof fn lemma_generation_word(g: u64)
    requires
        g <= 0xffff_ffff_ffff,
    ensures
        (g | 0x8000_0000_0000_0000) & 0xffff_ffff_ffff == g,
        (g | 0x8000_0000_0000_0000) & 0x8000_0000_0000_0000 != 0,
        g & 0xffff_ffff_ffff == g,
        g & 0x8000_0000_0000_0000 == 0,
{
}

/// A word's identifier field is at most 16 bits.
#[verifier::bit_vector]
pub proof fn lemma_id(w: u64)
    ensures
        w >> 48 <= 0xffff,
{
}

/// A word's low 48 bits are at most the largest generation.
#[verifier::bit_vector]
pub proof fn lemma_low(w: u64)
    ensures
        w & 0xffff_ffff_ffff <= 0xffff_ffff_ffff,
{
}

/// The zero word, which every CPU shows until it first dispatches, shows no partition.
pub proof fn lemma_zero()
    ensures
        word_of(0) == (Word { partition: None, flushed: 0 }),
{
    assert(0u64 >> 48 == 0 && 0u64 & 0xffff_ffff_ffff == 0) by (bit_vector);
}

/// Setting a generation word's closed bit keeps its generation, and closes it.
pub proof fn lemma_close(w: u64)
    ensures
        generation_of(w | CLOSED) == generation_of(w),
        closed_of(w | CLOSED),
{
    assert((w | 0x8000_0000_0000_0000) & 0xffff_ffff_ffff == w & 0xffff_ffff_ffff && (w
        | 0x8000_0000_0000_0000) & 0x8000_0000_0000_0000 != 0) by (bit_vector);
}

} // verus!
