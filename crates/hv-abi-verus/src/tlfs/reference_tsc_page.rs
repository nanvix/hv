// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`ReferenceTscPage`]'s associated constants.
use vstd::prelude::*;

use super::ReferenceTscPage;

verus! {

pub const SEQUENCE_INVALID: u32 = 0;

} // verus!

// hv-spec's model of the page (`abi::pages::tsc_page`) takes its 8-byte words as these fields: the
// sequence in word 0's low half and the reserved 0 in its high half, as x86 stores them, the scale
// in word 1, the offset in word 2, and the reserved zeros to the page's end.
const _: () = {
    use core::mem::offset_of;

    assert!(SEQUENCE_INVALID == ReferenceTscPage::SEQUENCE_INVALID);
    assert!(offset_of!(ReferenceTscPage, sequence) == 0);
    assert!(offset_of!(ReferenceTscPage, reserved) == 4);
    assert!(offset_of!(ReferenceTscPage, scale) == 8);
    assert!(offset_of!(ReferenceTscPage, offset) == 16);
    assert!(offset_of!(ReferenceTscPage, reserved_tail) == 24);
    assert!(size_of::<ReferenceTscPage>() == 4096);
};
