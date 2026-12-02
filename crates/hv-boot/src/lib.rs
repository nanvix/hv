// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's verified boot steps (docs/architecture/boot.md): validating the BootInfo record that
//! hvloader hands over, and the boot-time allocator over hv's pool.

#![no_std]

use vstd::prelude::*;

verus! {

global size_of usize == 8;

} // verus!
