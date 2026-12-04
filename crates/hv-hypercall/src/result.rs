// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The result value that a completed call returns in RAX (docs/abi.md, "Calling convention"):
//! its status in bits 15:0, and the reps completed in bits 43:32.

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_abi_verus::hypercall::control;
use hv_abi_verus::hypercall::{Status, call_result};
#[cfg(verus_only)]
use hv_spec::abi;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The result value of a call that completes with `status` after `reps` reps.
pub fn value(status: Status, reps: u16) -> (rax: u64)
    requires
        reps <= control::MAX_REPS,
    ensures
        rax as nat == abi::result_value(spec::status(status), reps as nat),
{
    proof {
        proofs::lemma_value(status, reps);
    }
    status.0 as u64 + ((reps as u64) << call_result::REPS_SHIFT)
}

} // verus!
