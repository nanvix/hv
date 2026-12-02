// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`Privileges`]'s associated constants.
use vstd::prelude::*;

use super::Privileges;

verus! {

pub const ROOT: Privileges = Privileges(0b11_1111);

} // verus!

const _: () = assert!(ROOT.0 == Privileges::ROOT.0);
