// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Bit facts about CPUID's topology fields.

use vstd::prelude::*;

verus! {

/// A level's shift, EAX[4:0], is a valid shift of a 32-bit x2APIC ID.
#[verifier::bit_vector]
pub(super) proof fn lemma_shift_field(eax: u32)
    ensures
        eax & 0x1f < 32,
{
}

} // verus!
