// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The count that the vLAPIC's `Counter` stands for in hv-hwspec's model, and what it keeps.

use vstd::prelude::*;

use hv_hwspec::bits::bits;
use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index};
use hv_hwspec::lapic::regs::{Lvt, Reg, reserved_bits};
use hv_hwspec::lapic::timer::{Count, divide_value, timer_mode};

use super::{Counter, Entry};
use crate::regs::VERSION;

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
    /// above 0, which it has only in the modes that count, and ends after the clock's value 0,
    /// where a clock that stands still never gets. Of `a`, only the timer's mode matters, so it
    /// holds for any registers with the same one.
    pub open spec fn wf(&self, a: Apic) -> bool {
        &&& self@.initial != 0 ==> timer_mode(a) < 2
        &&& self@.end matches Some(end) ==> self@.initial != 0 && 0 < end <= TICKS_MAX
    }

    /// The clock value before which the count raises no interrupt, also where one is due: the floor
    /// after its last one (`Counter::expire`). It's hv's own, so the model's view leaves it out.
    pub open(super) spec fn held(&self) -> nat {
        self.hold as nat
    }
}

/// A count can read `initial`, `current` and `dcr` in its three registers while the LVT timer entry
/// is `lvt`: the current count is at most the initial one, both are 0 unless the entry selects one
/// of the modes that count, and the DCR sets no reserved bit.
pub open spec fn restorable(initial: u32, current: u32, dcr: u32, lvt: u32) -> bool {
    &&& current <= initial
    &&& initial == 0 || bits(lvt as u64, 18, 17) < 2
    &&& dcr as u64 & reserved_bits(Reg::Dcr, VERSION) == 0
}

/// The count that has `current` counts to go at clock value `now`, of `initial`, with DCR `dcr`: it
/// ends after as many whole steps, and is stopped for none.
pub open spec fn restored(initial: u32, current: u32, dcr: u32, now: nat) -> Count {
    Count {
        initial,
        dcr,
        end: if current == 0 {
            None
        } else {
            Some((now + current * divide_value(dcr)) as nat)
        },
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
