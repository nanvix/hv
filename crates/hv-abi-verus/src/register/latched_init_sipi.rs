// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`LatchedInitSipi`]'s associated constants.
use vstd::prelude::*;

use super::LatchedInitSipi;

verus! {

pub const INIT: u128 = 1 << 0;

pub const SIPI: u128 = 1 << 1;

pub const VECTOR_SHIFT: u32 = 8;

} // verus!

const _: () = {
    assert!(INIT == LatchedInitSipi::INIT);
    assert!(SIPI == LatchedInitSipi::SIPI);
    assert!(VECTOR_SHIFT == LatchedInitSipi::VECTOR_SHIFT);
};
