// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`MemoryDescriptor`]'s associated constants.
use vstd::prelude::*;

use super::MemoryDescriptor;

verus! {

pub const VERSION: u32 = 1;

} // verus!

const _: () = assert!(VERSION == MemoryDescriptor::VERSION);
