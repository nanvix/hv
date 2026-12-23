// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`HeldEvents`]'s associated constants.
use vstd::prelude::*;

use super::HeldEvents;

verus! {

pub const NMI: u128 = 1 << 2;

pub const RESERVED: u128 = 0xfffb;

} // verus!

const _: () = {
    assert!(NMI == HeldEvents::NMI);
    assert!(RESERVED == HeldEvents::RESERVED);
};
