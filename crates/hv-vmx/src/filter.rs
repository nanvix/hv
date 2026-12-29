// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Intercept filters (hv-virt's `filter`): the I/O bitmaps and the MSR bitmap (SDM Vol. 3C
//! §27.6.4, §27.6.9), which decide which port I/O exits and which accesses to MSRs 0 to 1FFFh and
//! C000_0000h to C000_1FFFh exit. Every access to another MSR exits. hv fills the bitmaps from a
//! partition's policy once, and the partition's control blocks share them. The I/O bitmaps and
//! the MSR bitmap can lie apart (`Filter::split`), so that partitions with the same ports, such as
//! children, all of whose port I/O exits, can share one copy of the I/O bitmaps.

use hv_virt::filter::FilterPolicy;
use vstd::prelude::*;

use crate::bits::bit;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A filter's bitmaps in one place, three consecutive 4-KByte frames: I/O bitmap A (ports 0 to
/// 7FFFh), I/O bitmap B (ports 8000h to FFFFh), and the MSR bitmap. A set bit makes its access
/// exit. `IoBitmaps` and `MsrBitmap` hold the two parts apart, for filters that share one.
#[repr(C, align(4096))]
pub struct Bitmaps {
    /// I/O bitmaps A and B: port `p` is bit `p % 64` of word `p / 64`.
    pub io: [u64; 1024],
    /// The MSR bitmap: the access that `spec::msr_bit` numbers is bit `i % 64` of word `i / 64`.
    pub msr: [u64; 512],
}

/// I/O bitmaps A and B on their own, two consecutive 4-KByte frames, laid out as `Bitmaps::io`:
/// filters with their own MSR bitmaps can share them (`Filter::split`).
#[repr(C, align(4096))]
pub struct IoBitmaps {
    pub words: [u64; 1024],
}

/// An MSR bitmap on its own, one 4-KByte frame, laid out as `Bitmaps::msr` (`Filter::split`).
#[repr(C, align(4096))]
pub struct MsrBitmap {
    pub words: [u64; 512],
}

/// A filter: bitmaps that nothing changes any more, and their physical addresses.
#[derive(Clone, Copy)]
pub struct Filter {
    pub(crate) io: &'static [u64; 1024],
    pub(crate) io_pa: u64,
    pub(crate) msr: &'static [u64; 512],
    pub(crate) msr_pa: u64,
}

impl Bitmaps {
    /// Fills the bitmaps with `policy`'s filter (`spec::built`).
    pub fn fill<P: FilterPolicy>(&mut self, policy: &P)
        ensures
            spec::view(*final(self)) == spec::built(policy.view()),
    {
        fill_io(&mut self.io, policy);
        fill_msr(&mut self.msr, policy);
        proof {
            proofs::lemma_filled(self.io@, self.msr@, policy.view());
        }
    }
}

impl IoBitmaps {
    /// Fills the bitmaps with `policy`'s ports.
    pub fn fill<P: FilterPolicy>(&mut self, policy: &P)
        ensures
            spec::io_filled(final(self).words@, policy.view()),
    {
        fill_io(&mut self.words, policy);
    }
}

impl MsrBitmap {
    /// Fills the bitmap with `policy`'s accesses to the MSRs that it covers.
    pub fn fill<P: FilterPolicy>(&mut self, policy: &P)
        ensures
            spec::msr_filled(final(self).words@, policy.view()),
    {
        fill_msr(&mut self.words, policy);
    }
}

/// Fills I/O bitmaps `words` with `policy`'s ports.
fn fill_io<P: FilterPolicy>(words: &mut [u64; 1024], policy: &P)
    ensures
        spec::io_filled(final(words)@, policy.view()),
{
    let mut w: usize = 0;
    while w < 1024
        invariant
            w <= 1024,
            forall|i: int|
                0 <= i < 64 * w ==> #[trigger] spec::bit_set(words@, i) == (policy.view().port)(
                    i as u16,
                ),
        decreases 1024 - w,
    {
        let word = io_word(policy, w as u64);
        let ghost before = words@;
        words[w] = word;
        proof {
            proofs::lemma_store_word(before, w as int, word);
            assert forall|i: int| 0 <= i < 64 * (w + 1) implies #[trigger] spec::bit_set(words@, i)
                == (policy.view().port)(i as u16) by {
                if i / 64 != w as int {
                    assert(i < 64 * w);
                }
            }
        }
        w += 1;
    }
}

/// Fills MSR bitmap `words` with `policy`'s accesses to the MSRs that it covers.
fn fill_msr<P: FilterPolicy>(words: &mut [u64; 512], policy: &P)
    ensures
        spec::msr_filled(final(words)@, policy.view()),
{
    let mut w: usize = 0;
    while w < 512
        invariant
            w <= 512,
            forall|i: int|
                0 <= i < 64 * w ==> #[trigger] spec::bit_set(words@, i) == (policy.view().msr)(
                    spec::msr_at(i),
                    i >= 0x4000,
                ),
        decreases 512 - w,
    {
        let word = msr_word(policy, w as u64);
        let ghost before = words@;
        words[w] = word;
        proof {
            proofs::lemma_store_word(before, w as int, word);
            assert forall|i: int| 0 <= i < 64 * (w + 1) implies #[trigger] spec::bit_set(words@, i)
                == (policy.view().msr)(spec::msr_at(i), i >= 0x4000) by {
                if i / 64 != w as int {
                    assert(i < 64 * w);
                }
            }
        }
        w += 1;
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
    /// The filter of `bitmaps`, whose physical address is `pa`: I/O bitmap A at `pa`, B at
    /// `pa + 1000h`, and the MSR bitmap at `pa + 2000h`, which makes the guest's writes of the
    /// x2APIC ICR exit, as every filter's does (`inv`).
    ///
    /// # Safety
    ///
    /// `pa` is the physical address of `bitmaps`, and its three frames are physically contiguous: the
    /// processor reads I/O bitmap B at `pa + 0x1000` and the MSR bitmap at `pa + 0x2000`, so
    /// frames that are only virtually contiguous would let it read unrelated memory as bitmaps.
    pub unsafe fn new(bitmaps: &'static Bitmaps, pa: u64) -> (f: Filter)
        requires
            pa % 0x1000 == 0,
            pa + 0x2000 < 0x10_0000_0000_0000,
            spec::icr_exits(bitmaps.msr@),
        ensures
            f@ == spec::view(*bitmaps),
            f.io_pa() == pa,
            f.msr_pa() == pa + 0x2000,
    {
        Filter { io: &bitmaps.io, io_pa: pa, msr: &bitmaps.msr, msr_pa: pa + 0x2000 }
    }

    /// The filter of I/O bitmaps `io` and MSR bitmap `msr`, at physical addresses `io_pa` and
    /// `msr_pa`, which needn't be next to each other: filters can share `io`. `msr` makes the
    /// guest's writes of the x2APIC ICR exit, as every filter's MSR bitmap does (`inv`).
    ///
    /// # Safety
    ///
    /// `io_pa` is the physical address of `io`, whose two frames are physically contiguous: the
    /// processor reads I/O bitmap B at `io_pa + 0x1000`, so frames that are only virtually
    /// contiguous would let it read unrelated memory as a bitmap. `msr_pa` is the physical address
    /// of `msr`.
    pub unsafe fn split(
        io: &'static IoBitmaps,
        io_pa: u64,
        msr: &'static MsrBitmap,
        msr_pa: u64,
    ) -> (f: Filter)
        requires
            io_pa % 0x1000 == 0,
            io_pa < 0x10_0000_0000_0000,
            msr_pa % 0x1000 == 0,
            msr_pa < 0x10_0000_0000_0000,
            spec::icr_exits(msr.words@),
        ensures
            f@ == spec::view_of(io.words@, msr.words@),
            f.io_pa() == io_pa,
            f.msr_pa() == msr_pa,
    {
        Filter { io: &io.words, io_pa, msr: &msr.words, msr_pa }
    }

    /// A filter's bitmaps start on pages that the processor can address, and its MSR bitmap makes
    /// the guest's writes of the x2APIC ICR exit (`spec::icr_exits`), as each VM entry needs
    /// (T5, `hardware::machine::interrupts_ready`).
    #[verifier::type_invariant]
    pub open(crate) spec fn inv(&self) -> bool {
        &&& self.io_pa % 0x1000 == 0 && self.io_pa < 0x10_0000_0000_0000
        &&& self.msr_pa % 0x1000 == 0 && self.msr_pa < 0x10_0000_0000_0000
        &&& spec::icr_exits(self.msr@)
    }

    pub closed spec fn spec_io_pa(&self) -> u64 {
        self.io_pa
    }

    pub closed spec fn spec_msr_pa(&self) -> u64 {
        self.msr_pa
    }

    /// The physical address of I/O bitmap A; I/O bitmap B follows it.
    #[verifier::when_used_as_spec(spec_io_pa)]
    pub fn io_pa(&self) -> (pa: u64)
        ensures
            pa == self.io_pa(),
            pa % 0x1000 == 0,
            pa < 0x10_0000_0000_0000,
    {
        proof {
            use_type_invariant(self);
        }
        self.io_pa
    }

    /// The physical address of the MSR bitmap.
    #[verifier::when_used_as_spec(spec_msr_pa)]
    pub fn msr_pa(&self) -> (pa: u64)
        ensures
            pa == self.msr_pa(),
            pa % 0x1000 == 0,
            pa < 0x10_0000_0000_0000,
    {
        proof {
            use_type_invariant(self);
        }
        self.msr_pa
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
        bit(self.msr[i / 64], (i % 64) as u64)
    }

    /// Port I/O to byte port `port` exits.
    pub fn port_exits(&self, port: u16) -> (r: bool)
        ensures
            r == (self@.port)(port),
    {
        let i = port as usize;
        bit(self.io[i / 64], (i % 64) as u64)
    }
}

} // verus!
