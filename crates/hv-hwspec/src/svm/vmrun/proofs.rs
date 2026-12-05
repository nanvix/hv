// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about VMRUN's checks, against the APM's own values: the virtual-interrupt bits that the
//! models cover, the PAT's power-on value (Table 7-10), and §15.20's examples of injections that
//! VMRUN refuses.

use vstd::prelude::*;

use super::*;
use crate::bits::*;
use crate::svm::event::*;

verus! {

/// The virtual-interrupt bits that the models cover are 00FF_011F_010Fh.
pub proof fn lemma_vintr_modeled()
    ensures
        vintr_modeled() == 0xff_011f_010fu64,
{
    assert(mask(3, 0) == (u64::MAX >> 60u64) & (u64::MAX << 0u64));
    assert(mask(8, 8) == (u64::MAX >> 55u64) & (u64::MAX << 8u64));
    assert(mask(20, 16) == (u64::MAX >> 43u64) & (u64::MAX << 16u64));
    assert(mask(24, 24) == (u64::MAX >> 39u64) & (u64::MAX << 24u64));
    assert(mask(39, 32) == (u64::MAX >> 24u64) & (u64::MAX << 32u64));
    assert((u64::MAX >> 60u64) & (u64::MAX << 0u64) | (u64::MAX >> 55u64) & (u64::MAX << 8u64) | (
    u64::MAX >> 43u64) & (u64::MAX << 16u64) | (u64::MAX >> 39u64) & (u64::MAX << 24u64) | (u64::MAX
        >> 24u64) & (u64::MAX << 32u64) == 0xff_011f_010fu64) by (bit_vector);
}

/// The PAT's power-on value, 0007_0406_0007_0406h (WB, WT, UC-, and UC, twice), is valid.
pub proof fn lemma_reset_pat_ok()
    ensures
        pat_ok(0x0007_0406_0007_0406u64),
{
    let pat = 0x0007_0406_0007_0406u64;
    assert forall|i: u64| i < 8 implies #[trigger] pat_entry(pat, i) <= 7 && pat_entry(pat, i) != 2
        && pat_entry(pat, i) != 3 by {
        let s = (8 * i) as u64;
        assert(s == 0 || s == 8 || s == 16 || s == 24 || s == 32 || s == 40 || s == 48 || s == 56);
        assert(((pat >> s) & 0xff) <= 7 && ((pat >> s) & 0xff) != 2 && ((pat >> s) & 0xff) != 3)
            by (bit_vector)
            requires
                pat == 0x0007_0406_0007_0406u64,
                s == 0 || s == 8 || s == 16 || s == 24 || s == 32 || s == 40 || s == 48 || s == 56,
        ;
    }
}

/// §15.20's examples: VMRUN refuses an exception with the NMI's vector, 2, and #BR in 64-bit mode,
/// and accepts #GP with an error code in protected mode.
pub proof fn lemma_injection_examples()
    ensures
        !injection_ok(0x8000_0302u64, true, false),
        !injection_ok(0x8000_0305u64, true, true),
        injection_ok(0x8000_0b0du64, true, true),
{
    assert(!injection_ok(0x8000_0302u64, true, false)) by (compute_only);
    assert(!injection_ok(0x8000_0305u64, true, true)) by (compute_only);
    assert(injection_ok(0x8000_0b0du64, true, true)) by (compute_only);
}

} // verus!
