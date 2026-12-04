// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`FastPaths`]'s associated constants, as their bits.
use vstd::prelude::*;

use super::FastPaths;

verus! {

pub const HYPERCALL_PAGE: u32 = 1 << 0;

pub const REMOTE_FLUSH: u32 = 1 << 1;

pub const IPI: u32 = 1 << 2;

} // verus!

const _: () = {
    assert!(HYPERCALL_PAGE == FastPaths::HYPERCALL_PAGE.0);
    assert!(REMOTE_FLUSH == FastPaths::REMOTE_FLUSH.0);
    assert!(IPI == FastPaths::IPI.0);
};
