// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The run page's deadline and hv's return for it, as docs/abi.md has them, and the clock that the
//! timer counts on in its one-shot and periodic modes.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::timer::{count_due, count_expire_allows, due, expire_allows, timer_mode};
use hv_spec::exit::time::scaled;

use super::Now;
use crate::apic::history::LocalView;
use crate::time::spec_scaled_up;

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

/// The timer of APIC side `v` is due at `now`: in TSC-deadline mode, its deadline has passed in the
/// VP's TSC (hv-hwspec's `timer::due`), and in the one-shot and periodic modes, a count has ended
/// on the timer's clock, with an interrupt that isn't masked (`timer::count_due`), and the floor
/// has passed (`LocalView::held`).
pub open spec fn due_at(v: LocalView, now: Now) -> bool {
    ||| due(v.apic, v.deadline, now.guest())
    ||| count_due_at(v, now.tsc)
}

/// The timer of APIC side `v` is due when the root's TSC is `tsc`, in its one-shot or periodic mode
/// (`due_at`): the partition's TSC offset plays no part there.
pub open spec fn count_due_at(v: LocalView, tsc: u64) -> bool {
    clock_of(v.rate, tsc) matches Some(t) && count_due(v.apic, v.count, t) && v.held <= t
}

/// The floor between two interrupts of a periodic count (docs/architecture/vlapic.md, "The timer"),
/// in cycles of a root's TSC of `hz` Hz: 0.2 ms, KVM's least period, or 5 ms if hv itself runs
/// under another hypervisor (`nested`), where each interrupt costs the root many times as much.
/// It's rounded up to a whole cycle.
pub open spec fn floor_of(hz: u64, nested: bool) -> u64 {
    let (whole, rest) = if nested {
        (hz / 200, hz % 200)
    } else {
        (hz / 5_000, hz % 5_000)
    };
    if rest == 0 {
        whole
    } else {
        (whole + 1) as u64
    }
}

/// Where the floor after an interrupt at `now` ends, in the root's TSC: `Now::floor` cycles later,
/// saturating at `u64::MAX`.
pub open spec fn floor_end(now: Now) -> u64 {
    if now.tsc + now.floor <= u64::MAX {
        (now.tsc + now.floor) as u64
    } else {
        u64::MAX
    }
}

/// The expiry at `now` left APIC side `after` with exactly the floor. No interrupt of a count is
/// due at a TSC before the floor's end (`floor_end`), and the floor holds none back once the
/// timer's clock has ticked past that end.
pub open spec fn floor_exact(after: LocalView, now: Now) -> bool {
    &&& forall|tsc: u64| #[trigger] count_due_at(after, tsc) ==> floor_end(now) <= tsc
    &&& forall|tsc: u64|
        #![trigger clock_of(after.rate, tsc)]
        clock_of(after.rate, tsc) matches Some(t) && clock_of(after.rate, floor_end(now))->0 < t
            && count_due(after.apic, after.count, t) ==> count_due_at(after, tsc)
}

/// The expiry of APIC side `v`'s timer at `now` may take its vLAPIC to `mid`, before any error
/// interrupt, and leave its deadline, its count and the count's floor as `after` holds them, in the
/// mode in which it's due (`due_at`): as hv-hwspec's `timer::expire_allows` says of the deadline,
/// or its `timer::count_expire_allows` of the count. The floor's end is rounded up to a time of the
/// timer's clock, so that no interrupt comes before it (`floor_exact`).
pub open spec fn ends(v: LocalView, now: Now, mid: Apic, after: LocalView) -> bool {
    ||| {
        &&& due(v.apic, v.deadline, now.guest())
        &&& expire_allows(v.apic, v.deadline, mid, after.deadline)
        &&& after.count == v.count
        &&& after.held == v.held
    }
    ||| {
        &&& clock_of(v.rate, now.tsc) matches Some(t) && {
            &&& v.held <= t
            &&& count_expire_allows(v.apic, v.count, t, mid, after.count)
            &&& after.held == spec_scaled_up(floor_end(now) as nat, v.rate as nat)
        }
        &&& after.deadline == v.deadline
    }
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

/// The run page's deadline (docs/abi.md) for APIC side `v`'s timer at `now` may be `r`, when the
/// timer is due next, in the root's TSC:
/// - For an armed TSC deadline, it's `reported`.
/// - For a running count that isn't masked, and has a clock, it's 1 if the timer is due, and
///   otherwise the first value of the root's TSC at which it is (`count_due_at`), or `u64::MAX` if
///   it's at no value below that.
/// - For any other timer, it's 0: one that's disarmed or stopped, and one whose count is masked or
///   has no clock, so that it's never due, and hvdrv needs no timer for it.
pub open spec fn reports(v: LocalView, now: Now, r: u64) -> bool {
    if timer_mode(v.apic) == 2 && v.deadline != 0 {
        r == reported(Some(v.deadline), now.tsc, now.offset)
    } else if count_due_at(v, now.tsc) {
        r == 1
    } else if r == 0 {
        forall|tsc: u64| !#[trigger] count_due_at(v, tsc)
    } else {
        &&& v.rate != 0
        &&& exists|t: nat| #[trigger] count_due(v.apic, v.count, t)
        &&& forall|tsc: u64| #[trigger] count_due_at(v, tsc) ==> r <= tsc
        &&& forall|tsc: u64| r <= tsc < u64::MAX ==> #[trigger] count_due_at(v, tsc)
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
