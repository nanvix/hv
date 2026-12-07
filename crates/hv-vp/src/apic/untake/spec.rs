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
/// and the dispatch of a vector of 16 or above is undone, so that it leaves the ISR
/// (`exit::untaken_regs`) and the IRR, which the events give, holds it again.
pub open spec fn untakes(v: LocalView, e: Event) -> LocalView {
    LocalView {
        apic: if 16 <= e.vector < 256 {
            Apic { ints: undispatch(v.apic.ints, e.vector as u8), ..v.apic }
        } else {
            v.apic
        },
        events: v.events.insert(e),
        ..v
    }
}

} // verus!
