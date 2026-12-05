// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the SVM capabilities: the values of CR4's and EFER's reserved bits, and that the
//! checks against the supported bits leave every reserved bit clear.

use vstd::prelude::*;

use super::*;
use crate::bits::*;

verus! {

/// CR4's reserved bits are FFFF_FFFF_FF08_E000h, and EFER's are FFFF_FFFF_FEC9_02FEh, so EFER's
/// defined bits are 0, 8, 10 to 15, 17, 18, 20, 21, and 24.
pub proof fn lemma_reserved_masks()
    ensures
        cr4_reserved() == 0xffff_ffff_ff08_e000u64,
        efer_reserved() == 0xffff_ffff_fec9_02feu64,
{
    assert(mask(63, 24) == (u64::MAX >> 0u64) & (u64::MAX << 24u64));
    assert(mask(19, 19) == (u64::MAX >> 44u64) & (u64::MAX << 19u64));
    assert(mask(15, 13) == (u64::MAX >> 48u64) & (u64::MAX << 13u64));
    assert(mask(63, 25) == (u64::MAX >> 0u64) & (u64::MAX << 25u64));
    assert(mask(23, 22) == (u64::MAX >> 40u64) & (u64::MAX << 22u64));
    assert(mask(16, 16) == (u64::MAX >> 47u64) & (u64::MAX << 16u64));
    assert(mask(9, 9) == (u64::MAX >> 54u64) & (u64::MAX << 9u64));
    assert(mask(7, 1) == (u64::MAX >> 56u64) & (u64::MAX << 1u64));
    assert((u64::MAX >> 0u64) & (u64::MAX << 24u64) | (u64::MAX >> 44u64) & (u64::MAX << 19u64) | (
    u64::MAX >> 48u64) & (u64::MAX << 13u64) == 0xffff_ffff_ff08_e000u64) by (bit_vector);
    assert((u64::MAX >> 0u64) & (u64::MAX << 25u64) | (u64::MAX >> 40u64) & (u64::MAX << 22u64) | (
    u64::MAX >> 44u64) & (u64::MAX << 19u64) | (u64::MAX >> 47u64) & (u64::MAX << 16u64) | (u64::MAX
        >> 54u64) & (u64::MAX << 9u64) | (u64::MAX >> 56u64) & (u64::MAX << 1u64)
        == 0xffff_ffff_fec9_02feu64) by (bit_vector);
}

/// A CR4 value that passes `cr4_ok` and an EFER value that passes `efer_ok` set no reserved bit,
/// for capabilities that name only defined bits.
pub proof fn lemma_ok_unreserved(caps: SvmCaps, cr4: u64, efer: u64)
    requires
        wf(caps),
    ensures
        cr4_ok(caps, cr4) ==> cr4 & cr4_reserved() == 0,
        efer_ok(caps, efer) ==> efer & efer_reserved() == 0,
{
    let supported_cr4 = caps.cr4_supported;
    let reserved_cr4 = cr4_reserved();
    let supported_efer = caps.efer_supported;
    let reserved_efer = efer_reserved();
    assert(cr4 & !supported_cr4 == 0 && supported_cr4 & reserved_cr4 == 0 ==> cr4 & reserved_cr4
        == 0) by (bit_vector);
    assert(efer & !supported_efer == 0 && supported_efer & reserved_efer == 0 ==> efer
        & reserved_efer == 0) by (bit_vector);
}

} // verus!
