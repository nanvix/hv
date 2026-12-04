// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Intercept filters (hv-virt's `filter`). For now, the I/O permissions map (IOPM, §15.10.1),
//! which decides which port I/O exits. hv fills it from a partition's policy once, and control
//! blocks with the same ports, such as children's, all of whose port I/O exits, can share it.

use hv_virt::filter::FilterPolicy;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// An IOPM, three consecutive 4-KByte frames: port `p` is bit `p % 64` of word `p / 64`, and a
/// set bit makes port I/O that touches its port exit. An access that wraps past port FFFFh reads
/// bits 10000h to 10002h, which a filled map sets, with the rest of its third frame.
#[repr(C, align(4096))]
pub struct Iopm {
    pub words: [u64; 1536],
}

impl Iopm {
    /// Fills the map with `policy`'s ports, and sets every bit after them.
    pub fn fill<P: FilterPolicy>(&mut self, policy: &P)
        ensures
            spec::io_filled(final(self).words@, policy.view()),
    {
        fill_io(&mut self.words, policy);
    }
}

/// Fills IOPM `words` with `policy`'s ports, and sets every bit after them.
fn fill_io<P: FilterPolicy>(words: &mut [u64; 1536], policy: &P)
    ensures
        spec::io_filled(final(words)@, policy.view()),
{
    let mut w: usize = 0;
    while w < 1536
        invariant
            w <= 1536,
            forall|i: int|
                0 <= i < 64 * w ==> #[trigger] spec::bit_set(words@, i) == spec::filled_io_bit(
                    policy.view(),
                    i,
                ),
        decreases 1536 - w,
    {
        let word = if w < 1024 {
            io_word(policy, w as u64)
        } else {
            proof {
                proofs::lemma_all_bits();
            }
            u64::MAX
        };
        let ghost before = words@;
        words[w] = word;
        proof {
            proofs::lemma_store_word(before, w as int, word);
            assert forall|i: int| 0 <= i < 64 * (w + 1) implies #[trigger] spec::bit_set(words@, i)
                == spec::filled_io_bit(policy.view(), i) by {
                if i / 64 != w as int {
                    assert(i < 64 * w);
                }
            }
        }
        w += 1;
    }
}

/// Word `w` of the IOPM: bit `k` is set iff `policy` intercepts port `64 * w + k`.
fn io_word<P: FilterPolicy>(policy: &P, w: u64) -> (word: u64)
    requires
        w < 1024,
    ensures
        forall|k: u64|
            k < 64 ==> #[trigger] hv_hwspec::bits::bit(word, k) == (policy.view().port)(
                (64 * w + k) as u16,
            ),
{
    let mut word = 0u64;
    let mut k = 0u64;
    proof {
        proofs::lemma_no_bits();
    }
    while k < 64
        invariant
            w < 1024,
            k <= 64,
            forall|j: u64|
                j < 64 ==> #[trigger] hv_hwspec::bits::bit(word, j) == (j < k && (
                policy.view().port)((64 * w + j) as u16)),
        decreases 64 - k,
    {
        let exits = policy.port_exits((64 * w + k) as u16);
        if exits {
            proof {
                proofs::lemma_set_bit(word, k);
            }
            word |= 1u64 << k;
        }
        k += 1;
    }
    word
}

} // verus!
