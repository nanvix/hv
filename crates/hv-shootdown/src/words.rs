// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The two kinds of atomic words that hold the protocol's shared state.
//!
//! A CPU's word holds the partition that it dispatches plus one in its upper 16 bits (0 for none),
//! and the generation that it last flushed for that partition in its lower 48. A partition's
//! generation word holds the partition's generation in its lower 48 bits, and its top bit is set
//! once the partition is closed. Generations never wrap: the counter stops at
//! [`MAX_GENERATION`], which takes years even at a million unmaps per second.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use crate::protocol::Word;

verus! {

/// The last generation that the counter issues.
pub const MAX_GENERATION: u64 = 0xffff_ffff_ffff;

/// The largest partition identifier, whose word holds `MAX_PARTITION + 1` in 16 bits.
pub const MAX_PARTITION: u16 = 0xfffe;

/// The bit of a partition's generation word that marks it closed.
pub const CLOSED: u64 = 0x8000_0000_0000_0000;

/// Where the identifier field of a CPU's word starts: the word's upper 16 bits hold it.
pub const ID_SHIFT: u64 = 48;

/// The word that a CPU publishes when it dispatches partition `p`, which it last flushed at
/// generation `flushed`.
pub fn cpu_word(p: u16, flushed: u64) -> (w: u64)
    requires
        p <= MAX_PARTITION,
        flushed <= MAX_GENERATION,
    ensures
        word_of(w) == (Word { partition: Some(p as nat), flushed: flushed as nat }),
{
    proof {
        proofs::lemma_cpu_word((p as u64 + 1) as u64, flushed);
    }
    ((p as u64 + 1) << ID_SHIFT) | flushed
}

/// A partition's generation word: generation `g`, and closed if `closed`.
pub fn generation_word(g: u64, closed: bool) -> (w: u64)
    requires
        g <= MAX_GENERATION,
    ensures
        generation_of(w) == g as nat,
        closed_of(w) == closed,
{
    proof {
        proofs::lemma_generation_word(g);
    }
    if closed {
        g | CLOSED
    } else {
        g
    }
}

/// The partition that CPU word `w` shows, if any.
pub fn partition_of(w: u64) -> (p: Option<u16>)
    ensures
        p matches Some(p) ==> word_of(w).partition == Some(p as nat),
        p is None ==> word_of(w).partition is None,
{
    let id = w >> ID_SHIFT;
    proof {
        proofs::lemma_id(w);
    }
    if id == 0 {
        None
    } else {
        Some((id - 1) as u16)
    }
}

/// The generation that CPU word `w` shows.
pub fn flushed_of(w: u64) -> (g: u64)
    ensures
        g == word_of(w).flushed,
        g <= MAX_GENERATION,
{
    proof {
        proofs::lemma_low(w);
    }
    w & MAX_GENERATION
}

/// The generation that generation word `w` holds, and whether it's closed.
pub fn read_generation(w: u64) -> (r: (u64, bool))
    ensures
        r.0 == generation_of(w),
        r.0 <= MAX_GENERATION,
        r.1 == closed_of(w),
{
    proof {
        proofs::lemma_low(w);
    }
    (w & MAX_GENERATION, w & CLOSED != 0)
}

/// What CPU word `w` shows.
pub open spec fn word_of(w: u64) -> Word {
    let id = w >> ID_SHIFT;
    Word {
        partition: if id == 0 {
            None
        } else {
            Some((id - 1) as nat)
        },
        flushed: (w & MAX_GENERATION) as nat,
    }
}

/// The generation that generation word `w` holds.
pub open spec fn generation_of(w: u64) -> nat {
    (w & MAX_GENERATION) as nat
}

/// Whether generation word `w` marks its partition closed.
pub open spec fn closed_of(w: u64) -> bool {
    w & CLOSED != 0
}

} // verus!
