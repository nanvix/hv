// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory calls' [`CallCode`]s.
use vstd::prelude::*;

use hv_abi::hypercall::CallCode;

verus! {

pub const DEPOSIT_MEMORY: CallCode = CallCode(0x0101);

pub const WITHDRAW_MEMORY: CallCode = CallCode(0x0102);

pub const MAP_GPA_PAGES: CallCode = CallCode(0x0103);

pub const UNMAP_GPA_PAGES: CallCode = CallCode(0x0104);

pub const PROTECT_GPA_PAGES: CallCode = CallCode(0x0105);

pub const QUERY_GPA_PAGES: CallCode = CallCode(0x0106);

} // verus!

const _: () = {
    assert!(DEPOSIT_MEMORY.0 == CallCode::DEPOSIT_MEMORY.0);
    assert!(WITHDRAW_MEMORY.0 == CallCode::WITHDRAW_MEMORY.0);
    assert!(MAP_GPA_PAGES.0 == CallCode::MAP_GPA_PAGES.0);
    assert!(UNMAP_GPA_PAGES.0 == CallCode::UNMAP_GPA_PAGES.0);
    assert!(PROTECT_GPA_PAGES.0 == CallCode::PROTECT_GPA_PAGES.0);
    assert!(QUERY_GPA_PAGES.0 == CallCode::QUERY_GPA_PAGES.0);
};
