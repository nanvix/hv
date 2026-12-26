// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`Features`]'s associated constants.
use vstd::prelude::*;

use super::Features;

verus! {

pub const APIC: Features = Features(1 << 0);

/// [`Features::APIC_FREQUENCY`].
pub const APIC_FREQUENCY: Features = Features(1 << 2);

pub const HELD_EVENTS: Features = Features(1 << 1);

pub const LATCHED_INIT_SIPI: Features = Features(1 << 3);

} // verus!

const _: () = {
    assert!(APIC.0 == Features::APIC.0);
    assert!(HELD_EVENTS.0 == Features::HELD_EVENTS.0);
    assert!(APIC_FREQUENCY.0 == Features::APIC_FREQUENCY.0);
    assert!(LATCHED_INIT_SIPI.0 == Features::LATCHED_INIT_SIPI.0);
};
