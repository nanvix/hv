// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, lvt_index};
use hv_hwspec::lapic::local::{Pin, pin_lvt};
use hv_hwspec::msr::apic_mode;
use hv_spec::env::latch;
use hv_spec::exit::{INIT_SIGNAL, NMI_VECTOR, written_events};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Receipt};
use hv_vlapic::local::spec::pulse_allows;
use hv_vlapic::local::{PinReceipt, Signal};

use crate::apic::history::LocalView;
use crate::apic::send::spec::arrival;

verus! {

pub open spec fn vmm(vector: nat) -> Event {
    Event { source: IrqSource::Vmm, vector }
}

/// The scan model's vector and receipt. Even a dropped fixed entry names its LVT vector, not
/// the hypercall's vector; a non-fixed drop gives the model no event.
pub open spec fn outcome(pre: Apic, pin: Pin, post: Apic, r: PinReceipt) -> (nat, Receipt) {
    match r {
        PinReceipt::Fixed(v) => (v as nat, Receipt::Fixed { apic: post }),
        PinReceipt::Signal(Signal::Nmi) => (NMI_VECTOR, Receipt::Pend),
        PinReceipt::Signal(Signal::Init) => (INIT_SIGNAL, Receipt::Pend),
        _ => ((pre.lvt[lvt_index(pin_lvt(pin))] & 0xff) as nat, Receipt::Dropped),
    }
}

pub open spec fn events(before: Set<Event>, vp: VpRef, post: Apic, r: PinReceipt) -> Set<Event> {
    match r {
        PinReceipt::Fixed(v) => written_events(arrival(before, IrqSource::Vmm, v, true), post, vp),
        PinReceipt::Signal(Signal::Nmi) => before.insert(vmm(NMI_VECTOR)),
        PinReceipt::Signal(Signal::Init) => latch(before, vmm(INIT_SIGNAL)),
        _ => before,
    }
}

pub open spec fn pulsed(b: LocalView, a: LocalView, vp: VpRef, pin: Pin, r: PinReceipt) -> bool {
    &&& pulse_allows(b.apic, apic_mode(b.base), pin, a.apic, r)
    &&& a == LocalView { apic: a.apic, events: events(b.events, vp, a.apic, r), ..b }
}

} // verus!
