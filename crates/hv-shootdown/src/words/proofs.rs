// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bit facts about the words.

use vstd::prelude::*;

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

} // verus!
