// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Intercept filters (hv-virt's `filter`): the I/O permissions map (IOPM, §15.10.1), which decides
//! which port I/O exits, and the MSR permissions map (MSRPM, §15.11), which decides which accesses
//! to MSRs 0 to 1FFFh, C000_0000h to C000_1FFFh, and C001_0000h to C001_1FFFh exit. Every access
//! to another MSR exits. hv fills the maps from a partition's policy once, and the partition's
//! control blocks share them. The two maps can lie apart (`Filter::split`), so that partitions
//! with the same ports, such as children, all of whose port I/O exits, can share one IOPM.
//!
//! A policy decides the accesses to MSRs 0 to 1FFFh and C000_0000h to C000_1FFFh, as on VMX
//! (`spec::covered`). The MSRPM intercepts every access to the third range, which holds SVM's own
//! MSRs, such as VM_CR and VM_HSAVE_PA, and AMD's system MSRs, as VMX intercepts every MSR that its
//! bitmap doesn't cover. It intercepts IA32_EFER's accesses too, since hv owns its SVME bit, and
//! IA32_DEBUGCTL's writes, since the trampoline switches that MSR and takes back only the clear of
//! BTF that a #DB makes (`spec::guarded`). A filter keeps what the policy decides for them
//! (`Kept`), and the backend completes the accesses that the policy lets run natively, as VMX would
//! run them. Every filter's MSRPM intercepts the writes of the x2APIC ICR as well, as T5 needs, but
//! there the policy decides: hv fills maps only from policies that have them exit
//! (`spec::icr_exits`).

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

/// IA32_EFER, whose SVME bit hv owns (§15.4): the MSRPM intercepts its accesses whatever a policy
/// says.
pub const EFER: u32 = 0xc000_0080;

/// IA32_DEBUGCTL, whose writes the MSRPM intercepts whatever a policy says: the trampoline loads
/// the VP's value before VMRUN and hv's after #VMEXIT, taking back from the MSR only the clear of
/// BTF that a #DB makes (`block::run_msrs`), so a write that ran natively would be lost, and
/// hv-intrinsics' `vmrun_guest` takes it that the guest's writes exit.
pub const DEBUGCTL: u32 = 0x1d9;

/// The x2APIC ICR, whose writes send IPIs, which no guest sends but through hv (T5): every filter's
/// MSRPM intercepts its writes (`spec::icr_exits`), as hv-intrinsics' `vmrun_guest` requires.
/// Unlike IA32_EFER's accesses, a policy decides them, so hv fills a filter's maps only from a
/// policy that has them exit.
pub const ICR: u32 = 0x830;

/// What a policy decides for IA32_EFER's reads and writes, which the MSRPM intercepts whatever it
/// says: an access whose decision is set exits to hv's interface, and the backend completes the
/// others, as VMX would run them natively.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EferExits {
    pub read: bool,
    pub write: bool,
}

/// What a policy decides for the accesses that the MSRPM intercepts whatever it says: IA32_EFER's
/// reads and writes, and IA32_DEBUGCTL's writes. As for IA32_EFER, a write to IA32_DEBUGCTL whose
/// decision is set exits to hv's interface, and the backend completes the others.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Kept {
    pub efer: EferExits,
    pub debugctl_write: bool,
}

/// A filter's maps in one place, five consecutive 4-KByte frames: the IOPM's three, laid out as
/// `Iopm`, and then the MSRPM's two, laid out as `Msrpm`.
#[repr(C, align(4096))]
pub struct Maps {
    pub io: [u64; 1536],
    pub msr: [u64; 1024],
}

/// An IOPM, three consecutive 4-KByte frames: port `p` is bit `p % 64` of word `p / 64`, and a
/// set bit makes port I/O that touches its port exit. An access that wraps past port FFFFh reads
/// bits 10000h to 10002h, which a filled map sets, with the rest of its third frame.
#[repr(C, align(4096))]
pub struct Iopm {
    pub words: [u64; 1536],
}

/// An MSRPM, two consecutive 4-KByte frames: the access that `spec::msr_bit` numbers is bit
/// `i % 64` of word `i / 64`, and a set bit makes its access exit. A filled map sets IA32_EFER's
/// bits, IA32_DEBUGCTL's write bit, every bit of its third range, from word 200h on, and the
/// reserved fourth range's, from word 300h on.
#[repr(C, align(4096))]
pub struct Msrpm {
    pub words: [u64; 1024],
}

/// A filter: maps that nothing changes any more, their physical addresses, and what the policy
/// that filled them decides for the accesses that they intercept whatever it says.
#[derive(Clone, Copy)]
pub struct Filter {
    pub(crate) io: &'static [u64; 1536],
    pub(crate) io_pa: u64,
    pub(crate) msr: &'static [u64; 1024],
    pub(crate) msr_pa: u64,
    pub(crate) kept: Kept,
}

impl Maps {
    /// Fills the maps with `policy`'s filter, and returns what `policy` decides for the accesses
    /// that the MSRPM intercepts whatever it says: with it, the maps hold `spec::built(policy)`.
    /// They also make every access that wraps past port FFFFh exit, and intercept IA32_EFER,
    /// IA32_DEBUGCTL's writes, and the MSRPM's third range, and the x2APIC ICR's writes where
    /// `policy` has them exit (`spec::icr_exits`).
    pub fn fill<P: FilterPolicy>(&mut self, policy: &P) -> (kept: Kept)
        ensures
            spec::view_of(final(self).io@, final(self).msr@, kept) == spec::built(policy.view()),
            spec::wraps(final(self).io@),
            spec::guarded(final(self).msr@),
            (policy.view().msr)(ICR, true) ==> spec::icr_exits(final(self).msr@),
    {
        fill_io(&mut self.io, policy);
        let kept = fill_msr(&mut self.msr, policy);
        proof {
            proofs::lemma_filled(self.io@, self.msr@, kept, policy.view());
        }
        kept
    }
}

impl Iopm {
    /// Fills the map with `policy`'s ports, and sets every bit after them.
    pub fn fill<P: FilterPolicy>(&mut self, policy: &P)
        ensures
            spec::io_filled(final(self).words@, policy.view()),
            spec::wraps(final(self).words@),
    {
        fill_io(&mut self.words, policy);
    }
}

impl Msrpm {
    /// Fills the map with `policy`'s accesses to the MSRs that it covers, intercepts the others',
    /// IA32_EFER's, and IA32_DEBUGCTL's writes, and returns what `policy` decides for those two.
    /// So it intercepts the x2APIC ICR's writes where `policy` has them exit (`spec::icr_exits`).
    pub fn fill<P: FilterPolicy>(&mut self, policy: &P) -> (kept: Kept)
        ensures
            spec::msr_filled(final(self).words@, policy.view()),
            spec::msr_decides(final(self).words@, policy.view()),
            spec::guarded(final(self).words@),
            (policy.view().msr)(ICR, true) ==> spec::icr_exits(final(self).words@),
            kept == spec::kept_of(policy.view()),
    {
        fill_msr(&mut self.words, policy)
    }
}

/// Fills IOPM `words` with `policy`'s ports, and sets every bit after them.
fn fill_io<P: FilterPolicy>(words: &mut [u64; 1536], policy: &P)
    ensures
        spec::io_filled(final(words)@, policy.view()),
        spec::wraps(final(words)@),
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
    proof {
        proofs::lemma_wraps(words@, policy.view());
    }
}

/// Fills MSRPM `words` with `policy`'s accesses to the MSRs that it covers, intercepts the others',
/// IA32_EFER's, and IA32_DEBUGCTL's writes, and returns what `policy` decides for those two.
fn fill_msr<P: FilterPolicy>(words: &mut [u64; 1024], policy: &P) -> (kept: Kept)
    ensures
        spec::msr_filled(final(words)@, policy.view()),
        spec::msr_decides(final(words)@, policy.view()),
        spec::guarded(final(words)@),
        (policy.view().msr)(ICR, true) ==> spec::icr_exits(final(words)@),
        kept == spec::kept_of(policy.view()),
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
    Kept {
        efer: EferExits {
            read: policy.msr_exits(EFER, false),
            write: policy.msr_exits(EFER, true),
        },
        debugctl_write: policy.msr_exits(DEBUGCTL, true),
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
/// is odd) is one that the map keeps (`spec::keeps`) or one that `policy` intercepts.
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
        let exits = msr == EFER || (msr == DEBUGCTL && i % 2 == 1) || policy.msr_exits(
            msr,
            i % 2 == 1,
        );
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
    /// The filter of `maps`, whose physical address is `pa`, and of a policy that decides `kept` for
    /// the accesses that the MSRPM intercepts whatever it says: the IOPM at `pa`, and the MSRPM at
    /// `pa + 3000h`. The MSRPM intercepts the x2APIC ICR's writes, as every filter's does, which
    /// `Maps::fill` makes it do where the policy has them exit.
    ///
    /// # Safety
    ///
    /// `pa` is the physical address of `maps`, and its five frames are physically contiguous: the
    /// processor reads the IOPM's three frames from `pa` on and the MSRPM's two from `pa + 0x3000`
    /// on, so frames that are only virtually contiguous would let it read unrelated memory as maps.
    /// hv labels the MSRPM's frames as frames of its guests' filters (hv-intrinsics'
    /// `Labels::filters`), as each VMRUN of a block with the filter takes them (`Block::run_raw`).
    pub unsafe fn new(maps: &'static Maps, pa: u64, kept: Kept) -> (f: Filter)
        requires
            pa % 0x1000 == 0,
            pa + 0x3000 < 0x10_0000_0000_0000,
            spec::wraps(maps.io@),
            spec::guarded(maps.msr@),
            spec::icr_exits(maps.msr@),
        ensures
            f@ == spec::view_of(maps.io@, maps.msr@, kept),
            f.io_pa() == pa,
            f.msr_pa() == pa + 0x3000,
    {
        Filter { io: &maps.io, io_pa: pa, msr: &maps.msr, msr_pa: pa + 0x3000, kept }
    }

    /// The filter of IOPM `io` and MSRPM `msr`, at physical addresses `io_pa` and `msr_pa`, which
    /// needn't be next to each other, and of a policy that decides `kept` for the accesses that the
    /// MSRPM intercepts whatever it says: filters can share `io`. `msr` intercepts the x2APIC ICR's
    /// writes, as every filter's MSRPM does, which `Msrpm::fill` makes it do where the policy has
    /// them exit.
    ///
    /// # Safety
    ///
    /// `io_pa` is the physical address of `io`, whose three frames are physically contiguous, and
    /// `msr_pa` that of `msr`, whose two frames are: the processor reads each map's frames from its
    /// address on, so frames that are only virtually contiguous would let it read unrelated memory
    /// as a map. hv labels `msr`'s frames as frames of its guests' filters (hv-intrinsics'
    /// `Labels::filters`), as each VMRUN of a block with the filter takes them (`Block::run_raw`).
    pub unsafe fn split(
        io: &'static Iopm,
        io_pa: u64,
        msr: &'static Msrpm,
        msr_pa: u64,
        kept: Kept,
    ) -> (f: Filter)
        requires
            io_pa % 0x1000 == 0,
            io_pa < 0x10_0000_0000_0000,
            msr_pa % 0x1000 == 0,
            msr_pa < 0x10_0000_0000_0000,
            spec::wraps(io.words@),
            spec::guarded(msr.words@),
            spec::icr_exits(msr.words@),
        ensures
            f@ == spec::view_of(io.words@, msr.words@, kept),
            f.io_pa() == io_pa,
            f.msr_pa() == msr_pa,
    {
        Filter { io: &io.words, io_pa, msr: &msr.words, msr_pa, kept }
    }

    /// A filter's maps start on pages that the processor can address. Its IOPM makes every access
    /// that wraps past port FFFFh exit (`spec::wraps`), as hv-virt's `Filter::port_io_exits`
    /// states, and its MSRPM intercepts IA32_EFER, IA32_DEBUGCTL's writes, and its third range
    /// (`spec::guarded`), and the x2APIC ICR's writes (`spec::icr_exits`).
    #[verifier::type_invariant]
    pub open(crate) spec fn inv(&self) -> bool {
        &&& self.io_pa % 0x1000 == 0 && self.io_pa < 0x10_0000_0000_0000
        &&& self.msr_pa % 0x1000 == 0 && self.msr_pa < 0x10_0000_0000_0000
        &&& spec::wraps(self.io@)
        &&& spec::guarded(self.msr@)
        &&& spec::icr_exits(self.msr@)
    }

    pub closed spec fn spec_io_pa(&self) -> u64 {
        self.io_pa
    }

    pub closed spec fn spec_msr_pa(&self) -> u64 {
        self.msr_pa
    }

    /// The physical address of the IOPM's first frame; its other two follow it.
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

    /// The physical address of the MSRPM's first frame; its other follows it.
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

    /// An access to `msr`, a write if `write`, exits to hv's interface.
    pub fn msr_exits(&self, msr: u32, write: bool) -> (r: bool)
        ensures
            r == (self@.msr)(msr, write),
    {
        // The range that would hold `msr` if a policy decided it, and its first MSR.
        let (range, base): (usize, u32) = if msr >= 0xc000_0000 {
            (1, 0xc000_0000)
        } else {
            (0, 0)
        };
        if msr == EFER {
            return if write {
                self.kept.efer.write
            } else {
                self.kept.efer.read
            };
        }
        if msr == DEBUGCTL && write {
            return self.kept.debugctl_write;
        }
        if msr - base >= 0x2000 {
            return true;
        }
        let i = 0x4000 * range + 2 * (msr - base) as usize + if write {
            1
        } else {
            0
        };
        proof {
            proofs::lemma_msr_bit_from(msr, write, range, base);
        }
        assert(i == spec::msr_bit(msr, write));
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
