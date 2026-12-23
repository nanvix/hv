// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`Features`]'s associated constants.
use vstd::prelude::*;

use super::Features;

verus! {

pub const APIC: Features = Features(1 << 0);

pub const HELD_EVENTS: Features = Features(1 << 1);

} // verus!

const _: () = {
    assert!(APIC.0 == Features::APIC.0);
    assert!(HELD_EVENTS.0 == Features::HELD_EVENTS.0);
};
