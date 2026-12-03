// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What VMX bitmaps intercept (SDM Vol. 3C §27.6.4, §27.6.9), and what the backend builds from a
//! policy.

use hv_hwspec::bits::bit;
use hv_virt::filter::spec as virt;
use vstd::prelude::*;

use super::{Bitmaps, Filter};

verus! {

impl View for Filter {
    type V = virt::Filter;

    /// What the filter's bitmaps intercept.
    open(crate) spec fn view(&self) -> virt::Filter {
        view(*self.bitmaps)
    }
}

/// A VMX filter can let accesses to `msr` run natively: MSRs 0 to 1FFFh and C000_0000h to
/// C000_1FFFh, which the MSR bitmap covers (§27.6.9).
pub open spec fn covered(msr: u32) -> bool {
    msr <= 0x1fff || 0xc000_0000 <= msr <= 0xc000_1fff
}

/// The bit of the MSR bitmap that decides an access to covered MSR `msr`, a write if `write`:
/// the read bitmap for the low MSRs, the read bitmap for the high MSRs, then the two write
/// bitmaps, 2000h bits each.
pub open spec fn msr_bit(msr: u32, write: bool) -> int {
    (if write {
        0x4000int
    } else {
        0
    }) + (if msr >= 0xc000_0000 {
        0x2000int
    } else {
        0
    }) + msr as int % 0x2000
}

/// The MSR whose access bit `i` of the MSR bitmap decides.
pub open spec fn msr_at(i: int) -> u32 {
    ((if (i / 0x2000) % 2 == 1 {
        0xc000_0000int
    } else {
        0
    }) + i % 0x2000) as u32
}

/// Bit `i` of a bitmap that `words` hold: bit `i % 64` of word `i / 64`, which in memory is bit
/// `i % 8` of byte `i / 8`, as the processor reads it.
pub open spec fn bit_set(words: Seq<u64>, i: int) -> bool {
    bit(words[i / 64], (i % 64) as u64)
}

/// What bitmaps `b` intercept: the accesses to covered MSRs whose bits are set, every access to
/// the other MSRs, and the ports whose bits are set in I/O bitmap A (ports 0 to 7FFFh) and B
/// (8000h to FFFFh).
pub open spec fn view(b: Bitmaps) -> virt::Filter {
    virt::Filter {
        msr: |msr: u32, write: bool| !covered(msr) || bit_set(b.msr@, msr_bit(msr, write)),
        port: |port: u16| bit_set(b.io@, port as int),
    }
}

/// The filter that the VMX backend builds from a policy whose view is `policy`: the policy's
/// accesses to covered MSRs, every access to the other MSRs, and the policy's ports (hv-virt's
/// `filter::spec::built`).
pub open spec fn built(policy: virt::Filter) -> virt::Filter {
    virt::Filter {
        msr: |msr: u32, write: bool| !covered(msr) || (policy.msr)(msr, write),
        port: policy.port,
    }
}

} // verus!
