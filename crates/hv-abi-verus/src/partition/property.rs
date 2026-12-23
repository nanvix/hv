// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`Property`]'s associated constants.
use vstd::prelude::*;

use super::Property;

verus! {

pub const TSC_OFFSET: Property = Property(0x0001);

pub const APIC_FREQUENCY: Property = Property(0x0003_0004);

} // verus!

const _: () = assert!(TSC_OFFSET.0 == Property::TSC_OFFSET.0);
const _: () = assert!(APIC_FREQUENCY.0 == Property::APIC_FREQUENCY.0);
