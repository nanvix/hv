// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What SVM permission maps intercept (§15.10.1, §15.11), and what the backend builds from a
//! policy.

use hv_hwspec::addr::{PhysAddr, PhysMem};
use hv_hwspec::bits::bit;
use hv_virt::filter::spec as virt;
use vstd::prelude::*;

use super::{DEBUGCTL, EFER, EferExits, Filter, ICR, Kept};

verus! {

impl View for Filter {
    type V = virt::Filter;

    /// What the filter makes exit to hv's interface (`view_of`).
    open(crate) spec fn view(&self) -> virt::Filter {
        view_of(self.io@, self.msr@, self.kept)
    }
}

/// Physical memory `pm`, as the processor reads it, holds map `words` from `pa` on: word `i` is the
/// 8 bytes at `pa + 8 * i`.
pub open spec fn holds(pm: PhysMem, pa: PhysAddr, words: Seq<u64>) -> bool {
    &&& pa + 8 * words.len() <= u64::MAX
    &&& forall|i: int| 0 <= i < words.len() ==> pm((pa + 8 * i) as u64) == #[trigger] words[i]
}

impl Filter {
    /// Physical memory `pm`, as the processor reads it, holds the filter's maps at their addresses:
    /// - `Filter::new`'s and `Filter::split`'s callers vouch that each address is its map's own, and
    ///   that the map's frames are physically contiguous;
    /// - `Filter::new` puts the MSRPM 3000h after the IOPM, by the layout of `Maps`, which a unit
    ///   test checks (`maps_apart_filter_like_maps_together`);
    /// - the filter's references to the maps are `'static`, so nothing changes them any more.
    ///
    /// The filter keeps its invariant (`inv`), as every filter does.
    pub open(crate) spec fn in_memory(&self, pm: PhysMem) -> bool {
        holds(pm, self.io_pa(), self.io@) && self.msr_in_memory(pm)
    }

    /// Physical memory `pm`, as the processor reads it, holds the filter's MSRPM at its address,
    /// and the filter keeps its invariant (`in_memory`). Some memory does, whatever the maps have
    /// (`proofs::lookup::lemma_msr_held`), so what's said of every such memory is said of the
    /// processor's.
    pub open(crate) spec fn msr_in_memory(&self, pm: PhysMem) -> bool {
        self.inv() && holds(pm, self.msr_pa(), self.msr@)
    }

    /// The word of the filter's MSRPM that holds the bit for the x2APIC ICR's writes, which is bit
    /// 33 of word 41h (`msr_bit`), 208h bytes into the map, where hv-intrinsics' `vmrun_guest`
    /// reads it (`svm_icr_word`). The filter's MSRPM sets that bit (`proofs::lemma_icr_exits`).
    pub open(crate) spec fn icr_word(&self) -> u64 {
        self.msr@[0x41]
    }
}

/// A policy decides the accesses to `msr`: MSRs 0 to 1FFFh and C000_0000h to C000_1FFFh, as on
/// VMX (hv-virt's `ControlBlock::msr_covered`). Every access to another MSR exits. The MSRPM
/// intercepts the accesses that it keeps whatever a policy says (`keeps`), and the backend
/// completes those that the policy lets run natively, as VMX would run them.
pub open spec fn covered(msr: u32) -> bool {
    msr <= 0x1fff || 0xc000_0000 <= msr <= 0xc000_1fff
}

/// The MSRPM intercepts an access to `msr`, a write if `write`, whatever a policy says, and the
/// filter keeps the policy's decision for it: IA32_EFER's reads and writes, since hv owns
/// EFER.SVME, and IA32_DEBUGCTL's writes, since the trampoline switches that MSR and takes back
/// only the clear of BTF that a #DB makes.
pub open spec fn keeps(msr: u32, write: bool) -> bool {
    msr == EFER || (msr == DEBUGCTL && write)
}

/// The MSRPM holds bits for `msr` (§15.11): MSRs 0 to 1FFFh, C000_0000h to C000_1FFFh, and
/// C001_0000h to C001_1FFFh. The third range holds SVM's own MSRs, such as VM_CR and VM_HSAVE_PA,
/// and AMD's system MSRs, such as SYSCFG and HWCR. The processor intercepts every access to an MSR
/// outside the three ranges.
pub open spec fn mapped(msr: u32) -> bool {
    covered(msr) || 0xc001_0000 <= msr <= 0xc001_1fff
}

/// The range of the MSRPM that holds mapped MSR `msr`: 0, 1, and 2 for MSRs from 0, C000_0000h,
/// and C001_0000h on.
pub open spec fn range_of(msr: u32) -> int {
    if msr >= 0xc001_0000 {
        2
    } else if msr >= 0xc000_0000 {
        1
    } else {
        0
    }
}

/// The first MSR of the MSRPM's range `r`.
pub open spec fn range_base(r: int) -> int {
    if r == 2 {
        0xc001_0000
    } else if r == 1 {
        0xc000_0000
    } else {
        0
    }
}

/// The bit of the MSRPM that decides an access to mapped MSR `msr`, a write if `write`: each
/// range takes 4000h bits, two per MSR, the read bit and then the write bit.
pub open spec fn msr_bit(msr: u32, write: bool) -> int {
    0x4000 * range_of(msr) + 2 * (msr as int % 0x2000) + if write {
        1int
    } else {
        0
    }
}

/// The MSR whose access bit `i` of the MSRPM's three ranges decides, a write if `i` is odd.
pub open spec fn msr_at(i: int) -> u32 {
    (range_base(i / 0x4000) + (i % 0x4000) / 2) as u32
}

/// Bit `i` of a map that `words` hold: bit `i % 64` of word `i / 64`, which in memory is bit
/// `i % 8` of byte `i / 8`, as the processor reads it.
pub open spec fn bit_set(words: Seq<u64>, i: int) -> bool {
    bit(words[i / 64], (i % 64) as u64)
}

/// What a filter with IOPM `io`, MSRPM `msr`, and the kept decisions `kept` makes exit to hv's
/// interface: the accesses that the MSRPM keeps (`keeps`) as `kept` decides, the accesses to the
/// other covered MSRs whose bits are set, every access to the other MSRs, and the byte ports whose
/// bits are set.
/// - Port I/O of several bytes exits if one of its ports' bits is set, and port I/O that wraps
///   past port FFFFh reads bits 10000h to 10002h (§15.10.1), so it exits too if they are set
///   (`wraps`).
/// - The MSRPM intercepts the accesses that it keeps and its third range whatever a policy says
///   (`guarded`), and the backend completes the kept accesses that `kept` lets run natively.
pub open spec fn view_of(io: Seq<u64>, msr: Seq<u64>, kept: Kept) -> virt::Filter {
    virt::Filter {
        msr: |m: u32, write: bool|
            if m == EFER {
                if write {
                    kept.efer.write
                } else {
                    kept.efer.read
                }
            } else if m == DEBUGCTL && write {
                kept.debugctl_write
            } else {
                !covered(m) || bit_set(msr, msr_bit(m, write))
            },
        port: |port: u16| bit_set(io, port as int),
    }
}

/// What `policy` decides for IA32_EFER's reads and writes.
pub open spec fn efer_of(policy: virt::Filter) -> EferExits {
    EferExits { read: (policy.msr)(EFER, false), write: (policy.msr)(EFER, true) }
}

/// What `policy` decides for the accesses that the MSRPM keeps (`keeps`).
pub open spec fn kept_of(policy: virt::Filter) -> Kept {
    Kept { efer: efer_of(policy), debugctl_write: (policy.msr)(DEBUGCTL, true) }
}

/// IOPM `io` makes every access that wraps past port FFFFh exit: it sets the bits after port
/// FFFFh's that such an access reads.
pub open spec fn wraps(io: Seq<u64>) -> bool {
    forall|i: int| 0x1_0000 <= i < 0x1_0003 ==> #[trigger] bit_set(io, i)
}

/// Bit `i` of an IOPM filled from `policy`: port `i`'s decision, and set after the ports.
pub open spec fn filled_io_bit(policy: virt::Filter, i: int) -> bool {
    i >= 0x1_0000 || (policy.port)(i as u16)
}

/// IOPM `io` decides every port as `policy` does, and sets every bit after the ports.
pub open spec fn io_filled(io: Seq<u64>, policy: virt::Filter) -> bool {
    forall|i: int| 0 <= i < 0x1_8000 ==> #[trigger] bit_set(io, i) == filled_io_bit(policy, i)
}

/// Bit `i` of an MSRPM filled from `policy`: in the first two ranges, the policy's decision of the
/// access that it numbers, but set for those that the map keeps (`keeps`); set in the third range
/// and in the reserved fourth.
pub open spec fn filled_msr_bit(policy: virt::Filter, i: int) -> bool {
    i >= 0x8000 || keeps(msr_at(i), i % 2 == 1) || (policy.msr)(msr_at(i), i % 2 == 1)
}

/// MSRPM `msr` decides every bit as one filled from `policy` does (`filled_msr_bit`).
pub open spec fn msr_filled(msr: Seq<u64>, policy: virt::Filter) -> bool {
    forall|i: int| 0 <= i < 0x1_0000 ==> #[trigger] bit_set(msr, i) == filled_msr_bit(policy, i)
}

/// MSRPM `msr` decides every access to a covered MSR but those that it keeps (`keeps`) as
/// `policy` does.
pub open spec fn msr_decides(msr: Seq<u64>, policy: virt::Filter) -> bool {
    forall|m: u32, write: bool|
        covered(m) && !keeps(m, write) ==> #[trigger] bit_set(msr, msr_bit(m, write)) == (
        policy.msr)(m, write)
}

/// MSRPM `msr` intercepts the accesses that it keeps (`keeps`) and every access to the third
/// range's MSRs, whatever the policy that it was filled from.
pub open spec fn guarded(msr: Seq<u64>) -> bool {
    forall|m: u32, write: bool|
        keeps(m, write) || (mapped(m) && !covered(m)) ==> #[trigger] bit_set(msr, msr_bit(m, write))
}

/// MSRPM `msr` intercepts the x2APIC ICR's writes (`ICR`), as every filter's does
/// (`Filter::inv`). A policy decides them, so a map filled from a policy that has them exit does
/// (`Maps::fill`).
pub open spec fn icr_exits(msr: Seq<u64>) -> bool {
    bit_set(msr, msr_bit(ICR, true))
}

/// The filter that the SVM backend builds from a policy whose view is `policy`: the policy's
/// accesses to covered MSRs, every access to the other MSRs, and the policy's ports (hv-virt's
/// `filter::spec::built`).
pub open spec fn built(policy: virt::Filter) -> virt::Filter {
    virt::Filter {
        msr: |msr: u32, write: bool| !covered(msr) || (policy.msr)(msr, write),
        port: policy.port,
    }
}

} // verus!
