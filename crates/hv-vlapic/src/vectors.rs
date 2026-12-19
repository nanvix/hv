// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Sets of interrupt vectors, 0 to 255, as a local APIC's IRR, ISR, and TMR hold them: one bit
//! per vector, vector `v` in bit `v % 64` of word `v / 64`.

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_hwspec::bits::bit;
#[cfg(verus_only)]
use hv_hwspec::lapic::access::vector_word;
#[cfg(verus_only)]
use hv_hwspec::lapic::highest;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::*;

verus! {

/// A set of interrupt vectors. Its view holds one flag per vector, as hv-hwspec's local-APIC
/// model holds a vector register.
#[derive(Clone, Copy)]
pub struct VectorSet {
    words: [u64; 4],
}

impl VectorSet {
    /// The empty set.
    pub fn empty() -> (r: Self)
        ensures
            r@ == Seq::new(256, |_v: int| false),
    {
        let r = VectorSet { words: [0, 0, 0, 0] };
        proof {
            lemma_empty(r);
        }
        r
    }

    /// Whether the set holds vector `v`.
    pub fn contains(&self, v: u8) -> (r: bool)
        ensures
            r == self@[v as int],
    {
        self.words[(v / 64) as usize] & 1u64 << (v % 64) as u64 != 0
    }

    /// Adds vector `v` to the set.
    pub fn insert(&mut self, v: u8)
        ensures
            final(self)@ == old(self)@.update(v as int, true),
    {
        let i = (v / 64) as usize;
        self.words[i] |= 1u64 << (v % 64) as u64;
        proof {
            lemma_update(*old(self), *self, v, true);
        }
    }

    /// Removes vector `v` from the set.
    pub fn remove(&mut self, v: u8)
        ensures
            final(self)@ == old(self)@.update(v as int, false),
    {
        let i = (v / 64) as usize;
        self.words[i] &= !(1u64 << (v % 64) as u64);
        proof {
            lemma_update(*old(self), *self, v, false);
        }
    }

    /// The highest vector in the set: of a vector register's interrupts, the one with the
    /// highest priority.
    pub fn highest(&self) -> (r: Option<u8>)
        ensures
            r == highest(self@),
    {
        let mut i: usize = 4;
        while i > 0
            invariant
                i <= 4,
                forall|w: int| 64 * i <= w < 256 ==> !self@[w],
            decreases i,
        {
            i -= 1;
            let word = self.words[i];
            if word != 0 {
                proof {
                    lemma_highest_in_word(*self, i as int);
                }
                return Some((i as u32 * 64 + 63 - word.leading_zeros()) as u8);
            }
            proof {
                lemma_zero_word(*self, i as int);
            }
        }
        proof {
            lemma_empty_highest(*self);
        }
        None
    }

    /// Word `k` of the set, `k` from 0 to 7: its flags for vectors 32k to 32k + 31, as a vector
    /// register's word `k` reads.
    pub fn word(&self, k: u8) -> (r: u32)
        requires
            k < 8,
        ensures
            vector_word(self@, k, r as u64),
    {
        let r = (self.words[(k / 2) as usize] >> (32 * (k % 2)) as u64) as u32;
        proof {
            lemma_word(*self, k, r);
        }
        r
    }

    /// The set whose vector register reads words `w`: word `k` holds the flags of vectors 32k
    /// to 32k + 31, as `word` reads them.
    pub fn from_words(w: &[u32; 8]) -> (r: Self)
        ensures
            forall|k: u8| k < 8 ==> #[trigger] vector_word(r@, k, w[k as int] as u64),
            r@ == Seq::new(256, |v: int| bit(w[v / 32] as u64, (v % 32) as u64)),
    {
        let mut words = [0u64;4];
        let mut i: usize = 0;
        while i < 4
            invariant
                i <= 4,
                forall|j: int|
                    0 <= j < i ==> #[trigger] words@[j] == w[2 * j] as u64 | (w[2 * j + 1] as u64)
                        << 32u64,
            decreases 4 - i,
        {
            words[i] = w[2 * i] as u64 | (w[2 * i + 1] as u64) << 32u64;
            i += 1;
        }
        let r = VectorSet { words };
        proof {
            assert forall|k: u8| k < 8 implies #[trigger] vector_word(
                r@,
                k,
                w[k as int] as u64,
            ) by {
                let j = k as int / 2;
                lemma_halves(w[2 * j], w[2 * j + 1]);
                assert(words@[j] == w[2 * j] as u64 | (w[2 * j + 1] as u64) << 32u64);
                assert(k as int == 2 * j + k as int % 2);
                lemma_word(r, k, w[k as int]);
            }
            assert forall|v: int| 0 <= v < 256 implies r@[v] == bit(
                w[v / 32] as u64,
                (v % 32) as u64,
            ) by {
                let k = (v / 32) as u8;
                let j = (v % 32) as u64;
                assert(vector_word(r@, k, w[k as int] as u64));
                assert(bit(w[k as int] as u64, j) == r@[32 * k + j]);
            }
            assert(r@ =~= Seq::new(256, |v: int| bit(w[v / 32] as u64, (v % 32) as u64)));
        }
        r
    }
}

} // verus!
