// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's view of the ABI's statuses.

use vstd::prelude::*;

use hv_abi_verus::hypercall::{Status, status as code};
use hv_spec::hypercall;

verus! {

/// hv-spec's status for ABI status `s`: success, a lack of hv memory, or an invalid call or rep
/// with `s` as the code that says why.
pub open spec fn status(s: Status) -> hypercall::Status {
    if s.0 == code::SUCCESS.0 {
        hypercall::Status::Success
    } else if s.0 == code::INSUFFICIENT_MEMORY.0 {
        hypercall::Status::InsufficientMemory
    } else {
        hypercall::Status::Invalid { code: s.0 as nat }
    }
}

} // verus!
