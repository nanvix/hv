// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about the model: VM exits that it must admit.

use vstd::prelude::*;

use super::*;
use hv_hwspec::bits::bit;

verus! {

/// `exit_fields` admits a VM exit after the guest switched into or out of IA-32e mode, an external
/// interrupt's (exit reason 1), say, which flips "IA-32e mode guest" and clears the valid bit of
/// the VM-entry interruption-information field, and a VM entry's failure on the guest state (exit
/// reason 33, with bit 31), which leaves that field as it was.
pub proof fn lemma_exit_fields(f: spec_fn(u32) -> u64)
    ensures
        exit_fields(
            f,
            |e: u32|
                if e == FIELD_ENTRY {
                    f(e) ^ 0x200
                } else if e == FIELD_ENTRY_INTERRUPTION {
                    f(e) & 0x7fff_ffff
                } else if e == FIELD_EXIT_REASON {
                    1
                } else {
                    f(e)
                },
        ),
        exit_fields(
            f,
            |e: u32|
                if e == FIELD_EXIT_REASON {
                    0x8000_0021
                } else {
                    f(e)
                },
        ),
{
    let entry = f(FIELD_ENTRY);
    assert((entry ^ 0x200) & !0x200u64 == entry & !0x200u64) by (bit_vector);
    assert(!bit(1, 31) && bit(0x8000_0021, 31)) by (compute_only);
    assert(field_type(FIELD_EXIT_REASON) == 1) by (compute_only);
}

} // verus!
