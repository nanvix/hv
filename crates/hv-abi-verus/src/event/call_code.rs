// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The translation and event calls' [`CallCode`]s.
use vstd::prelude::*;

use hv_abi::hypercall::CallCode;

verus! {

pub const TRANSLATE_GVA: CallCode = CallCode(0x0301);

pub const ASSERT_INTERRUPT: CallCode = CallCode(0x0302);

pub const ASSERT_VIRTUAL_INTERRUPT: CallCode = CallCode(0x0303);

} // verus!

const _: () = {
    assert!(TRANSLATE_GVA.0 == CallCode::TRANSLATE_GVA.0);
    assert!(ASSERT_INTERRUPT.0 == CallCode::ASSERT_INTERRUPT.0);
    assert!(ASSERT_VIRTUAL_INTERRUPT.0 == CallCode::ASSERT_VIRTUAL_INTERRUPT.0);
};
