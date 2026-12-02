// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The diagnostics calls' [`CallCode`]s.
use vstd::prelude::*;

use hv_abi::hypercall::CallCode;

verus! {

pub const LOG_READ: CallCode = CallCode(0x0501);

pub const STATS: CallCode = CallCode(0x0502);

} // verus!

const _: () = {
    assert!(LOG_READ.0 == CallCode::LOG_READ.0);
    assert!(STATS.0 == CallCode::STATS.0);
};
