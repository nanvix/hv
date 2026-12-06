// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about a WRMSR to EFER: one that doesn't fault leaves no reserved bit, whatever supported
//! bits a caller passes, and only bits whose features are supported, so that VMRUN accepts the
//! EFER that it leaves in a guest's VMCB (`caps::efer_ok`) where a VMM narrowed the processor's
//! features, and it keeps LMA.

use vstd::prelude::*;

use super::*;
use crate::svm::caps::*;

verus! {

/// A WRMSR to EFER that doesn't fault where `supported`, some of `caps`'s EFER bits, are
/// supported, leaves EFER setting only bits that `caps` supports (`caps::efer_ok`).
pub proof fn lemma_written_ok(caps: SvmCaps, supported: u64, cr0: u64, efer: u64, value: u64)
    requires
        supported & !caps.efer_supported == 0,
        !efer_write_faults(supported, cr0, efer, value),
    ensures
        efer_ok(caps, efer_after_write(value)),
{
    let (s, r) = (caps.efer_supported, efer_reserved());
    assert((value & !0xfeu64) & !s == 0) by (bit_vector)
        requires
            value & !((supported & !r) | 0xfeu64) == 0,
            supported & !s == 0,
    ;
}

/// A WRMSR to EFER that doesn't fault leaves no reserved bit set (`caps::efer_reserved`), whatever
/// supported bits `supported` are: the MBZ bits fault, and bits 7:1 read as zero.
pub proof fn lemma_written_unreserved(supported: u64, cr0: u64, efer: u64, value: u64)
    requires
        !efer_write_faults(supported, cr0, efer, value),
    ensures
        efer_after_write(value) & efer_reserved() == 0,
{
    let r = efer_reserved();
    assert((value & !0xfeu64) & r == 0) by (bit_vector)
        requires
            value & !((supported & !r) | 0xfeu64) == 0,
    ;
}

/// A WRMSR to EFER that doesn't fault keeps LMA: the bit that the processor determined.
pub proof fn lemma_written_lma(supported: u64, cr0: u64, efer: u64, value: u64)
    requires
        !efer_write_faults(supported, cr0, efer, value),
    ensures
        efer_after_write(value) & EFER_LMA == efer & EFER_LMA,
{
    assert((value & !0xfeu64) & 0x400u64 == efer & 0x400u64) by (bit_vector)
        requires
            value & 0x400u64 == efer & 0x400u64,
    ;
}

} // verus!
