// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for the result value.

use vstd::arithmetic::power2::lemma2_to64;
use vstd::bits::lemma_u64_shl_is_mul;
use vstd::prelude::*;

use hv_abi_verus::hypercall::Status;
use hv_spec::abi;

use super::spec;

verus! {

/// The result value is the status plus the reps completed times 2^32, without overflow, and an
/// ABI status is the value of its hv-spec status.
pub(super) proof fn lemma_value(status: Status, reps: u16)
    requires
        reps <= 0xfff,
    ensures
        (reps as u64) << 32u32 == reps * 0x1_0000_0000,
        status.0 + reps * 0x1_0000_0000 <= u64::MAX,
        abi::status_value(spec::status(status)) == status.0,
        abi::result_value(spec::status(status), reps as nat) == status.0 + reps * 0x1_0000_0000,
{
    lemma2_to64();
    lemma_u64_shl_is_mul(reps as u64, 32);
    assert((reps as u64) << 32u32 == (reps as u64) << 32u64) by (bit_vector);
}

} // verus!
