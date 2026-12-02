// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`AccessType`]'s associated constants.
use vstd::prelude::*;

use super::AccessType;

verus! {

pub const READ: AccessType = AccessType(0);

pub const WRITE: AccessType = AccessType(1);

pub const EXECUTE: AccessType = AccessType(2);

} // verus!

const _: () = {
    assert!(READ.0 == AccessType::READ.0);
    assert!(WRITE.0 == AccessType::WRITE.0);
    assert!(EXECUTE.0 == AccessType::EXECUTE.0);
};
