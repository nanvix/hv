// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's take-back of a displaced injection does to a stage B VP's APIC side
//! (`super::untake`).

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_spec::state::Event;
use hv_virt::event::Injection;
use hv_vlapic::fixed::spec::undispatch;

use crate::apic::history::LocalView;

verus! {

/// Injection `i`, an NMI or an external interrupt, stands for model event `e`, which hv takes back
/// into the APIC side: `e` has the injection's vector, the NMI's being 2, and isn't the PIC's,
/// whose vector goes back to the run page.
pub open spec fn takes_back(i: Injection, e: Event) -> bool {
    &&& !(e.source is Pic)
    &&& match i {
        Injection::Nmi => e.vector == 2,
        Injection::Interrupt { vector } => e.vector == vector as nat,
        _ => false,
    }
}

/// APIC side `v` once hv takes back model event `e` (hv-spec's `exit::untake`): `e` pends again,
/// and an interrupt's dispatch is undone, so that its vector leaves the ISR, as
/// `exit::untaken_regs` has it for every vector but the NMI's, and the IRR, which the events give,
/// holds a vector of 16 or above again.
pub open spec fn untakes(v: LocalView, e: Event) -> LocalView {
    LocalView {
        apic: if e.vector != 2 && e.vector < 256 {
            Apic { ints: undispatch(v.apic.ints, e.vector as u8), ..v.apic }
        } else {
            v.apic
        },
        events: v.events.insert(e),
        ..v
    }
}

} // verus!
