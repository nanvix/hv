// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about IPIs in either mode.

use vstd::prelude::*;

use crate::apic::{DeliveryMode, icr_delivery_mode, icr_shorthand};
use crate::lapic::access::Apic;

use super::*;

verus! {

/// In x2APIC mode, the delivery modes agree with `apic`'s: the IPI model and the x2APIC model
/// decode the ICR alike.
pub proof fn lemma_x2apic_delivery(icr: u64)
    ensures
        delivery(icr, true) == match icr_delivery_mode(icr) {
            Some(DeliveryMode::Fixed) => Some(Delivery::Fixed),
            Some(DeliveryMode::Smi) => Some(Delivery::Smi),
            Some(DeliveryMode::Nmi) => Some(Delivery::Nmi),
            Some(DeliveryMode::Init) => Some(Delivery::Init),
            Some(DeliveryMode::StartUp) => Some(Delivery::StartUp),
            None => None,
        },
{
}

/// An xAPIC-mode IPI with the self shorthand addresses its sender and no other APIC.
pub proof fn lemma_xapic_self(apics: Seq<Apic>, s: int, icr: u64, t: int, addressed: bool)
    requires
        icr_shorthand(icr) == 1,
        addresses(apics, s, icr, false, t, addressed),
    ensures
        addressed == (t == s),
{
}

/// At most one APIC receives a lowest-priority IPI.
pub proof fn lemma_lowest_priority_one(
    icr: u64,
    sent: bool,
    addressed: Seq<bool>,
    received: Seq<bool>,
    t: int,
    u: int,
)
    requires
        delivery(icr, false) == Some(Delivery::LowestPriority),
        !xapic_invalid(icr),
        receivers(icr, false, sent, addressed, received),
        0 <= t < received.len(),
        0 <= u < received.len(),
        received[t],
        received[u],
    ensures
        t == u,
{
    assert(addressed[t]);
}

} // verus!
