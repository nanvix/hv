// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Intercept filters (hv-virt's `filter`): the I/O bitmaps and the MSR bitmap (SDM Vol. 3C
//! §27.6.4, §27.6.9), which decide which port I/O exits and which accesses to MSRs 0 to 1FFFh and
//! C000_0000h to C000_1FFFh exit. Every access to another MSR exits. hv fills the bitmaps from a
//! partition's policy once, and the partition's control blocks share them.

use hv_virt::filter::FilterPolicy;
use vstd::prelude::*;

use crate::bits::bit;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A filter's bitmaps, in three consecutive 4-KByte frames: I/O bitmap A (ports 0 to 7FFFh), I/O
/// bitmap B (ports 8000h to FFFFh), and the MSR bitmap. A set bit makes its access exit.
#[repr(C, align(4096))]
pub struct Bitmaps {
    /// I/O bitmaps A and B: port `p` is bit `p % 64` of word `p / 64`.
    pub io: [u64; 1024],
    /// The MSR bitmap: the access that `spec::msr_bit` numbers is bit `i % 64` of word `i / 64`.
    pub msr: [u64; 512],
}

/// A filter: bitmaps that nothing changes any more, and their physical address.
#[derive(Clone, Copy)]
pub struct Filter {
    pub(crate) bitmaps: &'static Bitmaps,
    pub(crate) pa: u64,
}

impl Bitmaps {
    /// Fills the bitmaps with `policy`'s filter (`spec::built`).
    pub fn fill<P: FilterPolicy>(&mut self, policy: &P)
        ensures
            spec::view(*final(self)) == spec::built(policy.view()),
    {
        let mut w: usize = 0;
        while w < 1024
            invariant
                w <= 1024,
                forall|i: int|
                    0 <= i < 64 * w ==> #[trigger] spec::bit_set(self.io@, i) == (
                    policy.view().port)(i as u16),
            decreases 1024 - w,
        {
            let word = io_word(policy, w as u64);
            let ghost before = self.io@;
            self.io[w] = word;
            proof {
                proofs::lemma_store_word(before, w as int, word);
                assert forall|i: int| 0 <= i < 64 * (w + 1) implies #[trigger] spec::bit_set(
                    self.io@,
                    i,
                ) == (policy.view().port)(i as u16) by {
                    if i / 64 != w as int {
                        assert(i < 64 * w);
                    }
                }
            }
            w += 1;
        }
        let mut w: usize = 0;
        while w < 512
            invariant
                w <= 512,
                forall|i: int|
                    0 <= i < 64 * w ==> #[trigger] spec::bit_set(self.msr@, i) == (
                    policy.view().msr)(spec::msr_at(i), i >= 0x4000),
                forall|i: int|
                    0 <= i < 0x1_0000 ==> #[trigger] spec::bit_set(self.io@, i) == (
                    policy.view().port)(i as u16),
            decreases 512 - w,
        {
            let word = msr_word(policy, w as u64);
            let ghost before = self.msr@;
            self.msr[w] = word;
            proof {
                proofs::lemma_store_word(before, w as int, word);
                assert forall|i: int| 0 <= i < 64 * (w + 1) implies #[trigger] spec::bit_set(
                    self.msr@,
                    i,
                ) == (policy.view().msr)(spec::msr_at(i), i >= 0x4000) by {
                    if i / 64 != w as int {
                        assert(i < 64 * w);
                    }
                }
            }
            w += 1;
        }
        proof {
            proofs::lemma_filled(*self, policy.view());
        }
    }
}

/// Word `w` of the I/O bitmaps: bit `k` is set iff `policy` intercepts port `64 * w + k`.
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

/// Word `w` of the MSR bitmap: bit `k` is set iff `policy` intercepts the access that bit
/// `64 * w + k` decides (`spec::msr_at`, a write from bit 4000h on).
fn msr_word<P: FilterPolicy>(policy: &P, w: u64) -> (word: u64)
    requires
        w < 512,
    ensures
        forall|k: u64|
            k < 64 ==> #[trigger] hv_hwspec::bits::bit(word, k) == (policy.view().msr)(
                spec::msr_at(64 * w + k),
                64 * w + k >= 0x4000,
            ),
{
    let mut word = 0u64;
    let mut k = 0u64;
    proof {
        proofs::lemma_no_bits();
    }
    while k < 64
        invariant
            w < 512,
            k <= 64,
            forall|j: u64|
                j < 64 ==> #[trigger] hv_hwspec::bits::bit(word, j) == (j < k && (
                policy.view().msr)(spec::msr_at(64 * w + j), 64 * w + j >= 0x4000)),
        decreases 64 - k,
    {
        let i = 64 * w + k;
        let low = (i % 0x2000) as u32;
        let msr = if (i / 0x2000) % 2 == 1 {
            0xc000_0000 + low
        } else {
            low
        };
        let exits = policy.msr_exits(msr, i >= 0x4000);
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

impl Filter {
    /// The filter of `bitmaps`, whose physical address is `pa`.
    ///
    /// # Safety
    ///
    /// `pa` is the physical address of `bitmaps`, and its three frames are physically contiguous: the
    /// processor reads I/O bitmap B at `pa + 0x1000` and the MSR bitmap at `pa + 0x2000`, so
    /// frames that are only virtually contiguous would let it read unrelated memory as bitmaps.
    pub unsafe fn new(bitmaps: &'static Bitmaps, pa: u64) -> (f: Filter)
        requires
            pa % 0x1000 == 0,
            pa < 0x10_0000_0000_0000,
        ensures
            f@ == spec::view(*bitmaps),
            f.pa() == pa,
    {
        Filter { bitmaps, pa }
    }

    /// A filter's bitmaps start on a page that the processor can address.
    #[verifier::type_invariant]
    pub open(crate) spec fn inv(&self) -> bool {
        self.pa % 0x1000 == 0 && self.pa < 0x10_0000_0000_0000
    }

    pub closed spec fn spec_pa(&self) -> u64 {
        self.pa
    }

    /// The physical address of I/O bitmap A; I/O bitmap B and the MSR bitmap follow it.
    #[verifier::when_used_as_spec(spec_pa)]
    pub fn pa(&self) -> (pa: u64)
        ensures
            pa == self.pa(),
            pa % 0x1000 == 0,
            pa < 0x10_0000_0000_0000,
    {
        proof {
            use_type_invariant(self);
        }
        self.pa
    }

    /// An access to `msr`, a write if `write`, exits.
    pub fn msr_exits(&self, msr: u32, write: bool) -> (r: bool)
        ensures
            r == (self@.msr)(msr, write),
    {
        proof {
            proofs::lemma_covered(msr);
        }
        if !(msr >> 13 == 0 || msr >> 13 == 0x6_0000) {
            return true;
        }
        let i = (if write {
            0x4000
        } else {
            0
        }) + (if msr >= 0xc000_0000 {
            0x2000
        } else {
            0
        }) + (msr % 0x2000) as usize;
        bit(self.bitmaps.msr[i / 64], (i % 64) as u64)
    }

    /// Port I/O to byte port `port` exits.
    pub fn port_exits(&self, port: u16) -> (r: bool)
        ensures
            r == (self@.port)(port),
    {
        let i = port as usize;
        bit(self.bitmaps.io[i / 64], (i % 64) as u64)
    }
}

} // verus!
