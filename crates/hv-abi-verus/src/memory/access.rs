// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`Access`]'s associated constants.
use vstd::prelude::*;

use super::Access;

verus! {

pub const READ: Access = Access(1 << 0);

pub const WRITE: Access = Access(1 << 1);

pub const EXECUTE: Access = Access(1 << 2);

pub const RESERVED: u64 = !0b111;

} // verus!

const _: () = {
    assert!(READ.0 == Access::READ.0);
    assert!(WRITE.0 == Access::WRITE.0);
    assert!(EXECUTE.0 == Access::EXECUTE.0);
    assert!(RESERVED == Access::RESERVED);
};
