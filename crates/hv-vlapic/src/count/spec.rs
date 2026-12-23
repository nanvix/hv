// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The count that the vLAPIC's `Counter` stands for in hv-hwspec's model, and what it keeps.

use vstd::prelude::*;

use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index};
use hv_hwspec::lapic::regs::Lvt;
use hv_hwspec::lapic::timer::{Count, timer_mode};

use super::{Counter, Entry};

verus! {

/// No count ends after this clock value: one that starts at the clock's last 64-bit value, with the
/// largest initial count and divide value, ends before it.
pub spec const TICKS_MAX: nat = u64::MAX as nat + 0x80_0000_0000;

impl View for Counter {
    type V = Count;

    open(super) spec fn view(&self) -> Count {
        Count {
            initial: self.initial,
            dcr: self.dcr,
            end: match self.end {
                Some(end) => Some(end as nat),
                None => None,
            },
        }
    }
}

impl Counter {
    /// What the count keeps, for the registers `a` that it goes with: it runs from an initial count
    /// above 0, which it has only in the modes that count. Of `a`, only the timer's mode matters, so
    /// it holds for any registers with the same one.
    pub open spec fn wf(&self, a: Apic) -> bool {
        &&& self@.initial != 0 ==> timer_mode(a) < 2
        &&& self@.end matches Some(end) ==> self@.initial != 0 && end <= TICKS_MAX
    }

    /// The clock value before which the count raises no interrupt, also where one is due: the floor
    /// after its last one (`Counter::expire`). It's hv's own, so the model's view leaves it out.
    pub open(super) spec fn held(&self) -> nat {
        self.hold as nat
    }
}

impl Entry {
    /// Whether this is what `a`'s LVT timer entry says.
    pub open(super) spec fn describes(&self, a: Apic) -> bool {
        &&& self.mode == timer_mode(a)
        &&& self.masked == (a.lvt[lvt_index(Lvt::Timer)] & LVT_MASK != 0)
    }
}

} // verus!
