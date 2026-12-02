// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`GpaPagesHeader`]'s associated constants.
use vstd::prelude::*;

use super::GpaPagesHeader;

verus! {

pub const LARGE_PAGE: u64 = 1 << 31;

} // verus!

const _: () = assert!(LARGE_PAGE == GpaPagesHeader::LARGE_PAGE);
