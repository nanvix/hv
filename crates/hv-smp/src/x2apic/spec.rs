// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The fields of an ICR value, as the SDM lays them out.

use vstd::prelude::*;

use super::{BROADCAST, DeliveryMode, ICR_RESERVED, Icr, Shorthand};

verus! {

/// The vector: bits 7:0.
pub open spec fn vector_of(icr: u64) -> u8 {
    (icr & 0xff) as u8
}

/// The delivery mode's encoding: bits 10:8.
pub open spec fn mode_of(icr: u64) -> u64 {
    (icr >> 8) & 7
}

/// The destination shorthand's encoding: bits 19:18.
pub open spec fn shorthand_of(icr: u64) -> u64 {
    (icr >> 18) & 3
}

/// The destination field: bits 63:32.
pub open spec fn destination_of(icr: u64) -> u32 {
    (icr >> 32) as u32
}

/// The delivery mode that `bits` encode.
pub open spec fn delivery_mode(bits: u64) -> DeliveryMode {
    match bits {
        0 => DeliveryMode::Fixed,
        1 => DeliveryMode::LowestPriority,
        2 => DeliveryMode::Smi,
        4 => DeliveryMode::Nmi,
        5 => DeliveryMode::Init,
        6 => DeliveryMode::StartUp,
        _ => DeliveryMode::Reserved,
    }
}

/// The shorthand that `bits` encode.
pub open spec fn shorthand(bits: u64) -> Shorthand {
    match bits {
        0 => Shorthand::Destination,
        1 => Shorthand::SelfOnly,
        2 => Shorthand::All,
        _ => Shorthand::AllButSelf,
    }
}

impl Icr {
    /// A valid value that sends an INIT to every processor but the sender: asserted, edge-triggered,
    /// and with vector 0.
    pub open spec fn is_init_to_others(self) -> bool {
        &&& self.0 & ICR_RESERVED == 0
        &&& mode_of(self.0) == 5
        &&& shorthand_of(self.0) == 3
        &&& vector_of(self.0) == 0
        &&& self.0 & 0xc000 == 0x4000
    }

    /// A valid value that sends to the processor whose x2APIC ID is `destination`, and to no other:
    /// a physical destination other than the broadcast one, and no shorthand.
    pub open spec fn is_physical(self, destination: u32) -> bool {
        &&& self.0 & ICR_RESERVED == 0
        &&& (self.0 >> 11) & 1 == 0
        &&& shorthand_of(self.0) == 0
        &&& destination_of(self.0) == destination
        &&& destination != BROADCAST
    }
}

} // verus!
