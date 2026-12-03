// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`Features`]'s associated constants.
use vstd::prelude::*;

use super::Features;

verus! {

pub const APIC: Features = Features(1 << 0);

} // verus!

const _: () = assert!(APIC.0 == Features::APIC.0);
