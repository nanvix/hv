// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The run page's deadline and hv's return for it, as docs/abi.md has them, and the clock that the
//! timer counts on in its one-shot and periodic modes.

use vstd::prelude::*;

use hv_hwspec::lapic::timer::due;
use hv_spec::exit::time::scaled;

use super::Now;
use crate::apic::history::LocalView;

verus! {

/// The value of a timer's clock of rate `rate` (`apic::Local::rate`) when the root's TSC is `tsc`,
/// or `None` for a rate of 0, a timer without that clock, as hv-spec's `abi::apic::timer_clock` has
/// it.
pub open spec fn clock_of(rate: u64, tsc: u64) -> Option<nat> {
    if rate == 0 {
        None
    } else {
        Some(scaled(tsc as nat, rate as nat))
    }
}

/// hv-spec's value for the clock's value `now`, if any.
pub open spec fn clock_view(now: Option<u64>) -> Option<nat> {
    match now {
        Some(now) => Some(now as nat),
        None => None,
    }
}

/// The guest's TSC when the root's is `tsc` and the partition's TSC offset is `offset`: their sum,
/// wrapping, as the CPU's TSC offsetting has it.
pub open spec fn guest_tsc(tsc: u64, offset: u64) -> u64 {
    if tsc + offset > u64::MAX {
        (tsc + offset - (u64::MAX + 1)) as u64
    } else {
        (tsc + offset) as u64
    }
}

/// The timer of APIC side `v` is due at `now`: its deadline has passed in the VP's TSC (hv-hwspec's
/// `timer::due`).
pub open spec fn due_at(v: LocalView, now: Now) -> bool {
    due(v.apic, v.deadline, now.guest())
}

/// The run page's deadline (docs/abi.md) for the vLAPIC's armed deadline `armed`, in the guest's
/// TSC, if any (`Vlapic::armed_deadline`), when the root's TSC is `tsc` and the partition's TSC
/// offset `offset`: 0 if none; 1 if the guest's TSC (`guest_tsc`) has reached it; and otherwise the
/// root's TSC plus the guest's cycles left until it, saturating at `u64::MAX`, beyond the TSC's
/// reach.
pub open spec fn reported(armed: Option<u64>, tsc: u64, offset: u64) -> u64 {
    match armed {
        None => 0,
        Some(d) => {
            let guest = guest_tsc(tsc, offset);
            if d <= guest {
                1
            } else if tsc + (d - guest) > u64::MAX {
                u64::MAX
            } else {
                (tsc + (d - guest)) as u64
            }
        },
    }
}

/// hv ends a stage B VP's run before an entry, as its own return, so that hvdrv re-arms its timer
/// for the VP (docs/abi.md, "The timer"): the deadline that the run page would report, `reported`,
/// is set, and hvdrv's timer isn't armed (`armed` is 0), or is armed later, which a deadline beyond
/// the TSC's reach never is, as hvdrv takes `u64::MAX` as armed with no timer.
pub open spec fn rearms(reported: u64, armed: u64) -> bool {
    reported != 0 && (armed == 0 || reported < armed)
}

} // verus!
