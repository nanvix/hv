// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`ReferenceTscPage`]'s associated constants.
use vstd::prelude::*;

use super::ReferenceTscPage;

verus! {

pub const SEQUENCE_INVALID: u32 = 0;

} // verus!

const _: () = {
    assert!(SEQUENCE_INVALID == ReferenceTscPage::SEQUENCE_INVALID);
};
