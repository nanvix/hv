// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The capabilities that discovery fills name only the CR4 and EFER bits that the architecture
//! defines, and let a WRMSR set EFER.SVME on a processor that hv runs on.

use hv_hwspec::svm::caps::proofs::lemma_reserved_masks;
use hv_hwspec::svm::caps::wf;
use hv_hwspec::svm::enable::svme_settable;
use vstd::prelude::*;

use super::Raw;
use super::spec::*;

verus! {

/// Discovery's CR4 and EFER bits are among those that the architecture defines.
pub(super) proof fn lemma_wf(raw: Raw)
    ensures
        wf(svm_caps(raw)),
{
    lemma_reserved_masks();
    assert(0x7ffu64 & 0xffff_ffff_ff08_e000u64 == 0) by (bit_vector);
    assert(0x1501u64 & 0xffff_ffff_fec9_02feu64 == 0) by (bit_vector);
    assert(0x501u64 & 0xffff_ffff_fec9_02feu64 == 0) by (bit_vector);
}

/// On a processor that hv runs on, a WRMSR can set EFER.SVME: firmware left SVMDIS clear, and
/// CPUID enumerates SVM, so discovery supplies SVME as supported.
pub(super) proof fn lemma_settable(raw: Raw)
    ensures
        supported(raw) ==> svme_settable(svm_caps(raw), raw.vm_cr),
{
    assert(0x1501u64 & 0x1000u64 != 0) by (bit_vector);
}

} // verus!
