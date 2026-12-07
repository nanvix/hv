// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about a stage B VP's APIC side: the one that CreateVp makes is tied (`super::tied`).

use vstd::prelude::*;

use hv_hwspec::lapic::mode::power_up;
use hv_spec::abi::apic::{irr, nmi_pending, pending, vlapic_events};
use hv_spec::state::Event;

verus! {

/// An APIC side with no pending events and a vLAPIC at power-up is tied: no vector pends, so the
/// events' IRR is as clear as power-up leaves the vLAPIC's, and no NMI pends.
pub proof fn lemma_power_up_tied(id: u32, version: u32)
    ensures
        irr(Set::<Event>::empty()) == power_up(id, version).ints.irr,
        !nmi_pending(Set::<Event>::empty()),
{
    let none = Set::<Event>::empty();
    assert forall|v: nat| !pending(vlapic_events(none), v) by {}
    assert(irr(none) =~= power_up(id, version).ints.irr);
}

} // verus!
