// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Intercept filters (hv-virt's `filter`). For now, the I/O permissions map (IOPM, §15.10.1),
//! which decides which port I/O exits, and the MSR permissions map (MSRPM, §15.11), which decides
//! which accesses to MSRs 0 to 1FFFh, C000_0000h to C000_1FFFh, and C001_0000h to C001_1FFFh
//! exit. Every access to another MSR exits. hv fills the maps from a partition's policy once, and
//! control blocks with the same ports, such as children's, all of whose port I/O exits, can share
//! an IOPM.
//!
//! A policy decides the accesses to MSRs 0 to 1FFFh and C000_0000h to C000_1FFFh, as on VMX, but
//! IA32_EFER's (`spec::covered`). The MSRPM intercepts every access to the third range, which
//! holds SVM's own MSRs, such as VM_CR and VM_HSAVE_PA, and AMD's system MSRs, as VMX intercepts
//! every MSR that its bitmap doesn't cover. It intercepts IA32_EFER's too, since hv owns its SVME
//! bit (`spec::guarded`).

use hv_virt::filter::FilterPolicy;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// IA32_EFER, whose SVME bit hv owns (§15.4): the MSRPM intercepts its accesses whatever a policy
/// says.
pub const EFER: u32 = 0xc000_0080;

/// An IOPM, three consecutive 4-KByte frames: port `p` is bit `p % 64` of word `p / 64`, and a
/// set bit makes port I/O that touches its port exit. An access that wraps past port FFFFh reads
/// bits 10000h to 10002h, which a filled map sets, with the rest of its third frame.
#[repr(C, align(4096))]
pub struct Iopm {
    pub words: [u64; 1536],
}

/// An MSRPM, two consecutive 4-KByte frames: the access that `spec::msr_bit` numbers is bit
/// `i % 64` of word `i / 64`, and a set bit makes its access exit. A filled map sets IA32_EFER's
/// bits, every bit of its third range, from word 200h on, and the reserved fourth range's, from
/// word 300h on.
#[repr(C, align(4096))]
pub struct Msrpm {
    pub words: [u64; 1024],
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

impl Msrpm {
    /// Fills the map with `policy`'s accesses to the MSRs that it covers, and intercepts the
    /// others' and IA32_EFER's.
    pub fn fill<P: FilterPolicy>(&mut self, policy: &P)
        ensures
            spec::msr_filled(final(self).words@, policy.view()),
            spec::msr_decides(final(self).words@, policy.view()),
            spec::guarded(final(self).words@),
    {
        fill_msr(&mut self.words, policy);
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

/// Fills MSRPM `words` with `policy`'s accesses to the MSRs that it covers, and intercepts the
/// others' and IA32_EFER's.
fn fill_msr<P: FilterPolicy>(words: &mut [u64; 1024], policy: &P)
    ensures
        spec::msr_filled(final(words)@, policy.view()),
        spec::msr_decides(final(words)@, policy.view()),
        spec::guarded(final(words)@),
{
    let mut w: usize = 0;
    while w < 1024
        invariant
            w <= 1024,
            forall|i: int|
                0 <= i < 64 * w ==> #[trigger] spec::bit_set(words@, i) == spec::filled_msr_bit(
                    policy.view(),
                    i,
                ),
        decreases 1024 - w,
    {
        let word = if w < 0x200 {
            msr_word(policy, w as u64)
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
                == spec::filled_msr_bit(policy.view(), i) by {
                if i / 64 != w as int {
                    assert(i < 64 * w);
                }
            }
        }
        w += 1;
    }
    proof {
        proofs::lemma_msr_decides(words@, policy.view());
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

/// Word `w` of the MSRPM's first two ranges, as a filled map holds it (`spec::filled_msr_bit`):
/// bit `k` is set iff the access that bit `64 * w + k` numbers (`spec::msr_at`, a write if the bit
/// is odd) is IA32_EFER's or one that `policy` intercepts.
fn msr_word<P: FilterPolicy>(policy: &P, w: u64) -> (word: u64)
    requires
        w < 0x200,
    ensures
        forall|k: u64|
            k < 64 ==> #[trigger] hv_hwspec::bits::bit(word, k) == spec::filled_msr_bit(
                policy.view(),
                64 * w + k,
            ),
{
    let mut word = 0u64;
    let mut k = 0u64;
    proof {
        proofs::lemma_no_bits();
    }
    while k < 64
        invariant
            w < 0x200,
            k <= 64,
            forall|j: u64|
                j < 64 ==> #[trigger] hv_hwspec::bits::bit(word, j) == (j < k
                    && spec::filled_msr_bit(policy.view(), 64 * w + j)),
        decreases 64 - k,
    {
        let i = 64 * w + k;
        let base: u32 = if i >= 0x4000 {
            0xc000_0000
        } else {
            0
        };
        let msr = base + ((i % 0x4000) / 2) as u32;
        assert(msr == spec::msr_at(i as int));
        let exits = msr == EFER || policy.msr_exits(msr, i % 2 == 1);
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
