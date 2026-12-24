// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's `APIC` state, in hv-vlapic's terms: what GetVpState reports of the APIC side
//! (hv-vlapic's `registers::state::spec::state_allows`, and hv-spec's
//! `abi::apic::state::timer_words` for the timer's count), and what SetVpState makes of it, as
//! hv-vlapic's `Vlapic::set_state` takes the state, with the events and the latches that the side
//! keeps beside the vLAPIC.

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::timer::deadline_after;
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::nmi_pending;
use hv_spec::abi::apic::state::{
    TimerWords, restored, timer_of, timer_valid, timer_words, with_timer,
};
use hv_spec::state::{Event, IrqSource};
use hv_vlapic::registers::state::spec::{loaded, state_allows, state_valid};

use crate::apic::history::LocalView;
use crate::apic::regs::spec::unlatched;
use crate::apic::timer::spec::clock_of;

verus! {

/// `s` is the `APIC` state of APIC side `l` when the root's TSC reads `tsc`, as GetVpState reports
/// it: its vLAPIC's registers as its mode reads them, a globally disabled vLAPIC's as xAPIC mode
/// does, with IRR bit 2 for its pending NMI, and the timer's registers, which the vLAPIC leaves at
/// 0, as the side's count and the timer's clock have them then.
pub open spec fn reported(l: LocalView, s: Seq<u32>, tsc: u64) -> bool {
    exists|w: Seq<u32>| #[trigger]
        state_allows(l.apic, apic_mode(l.base) is X2Apic, nmi_pending(l.events), w) && s
            == with_timer(w, timer_words(l.apic, l.count, clock_of(l.rate, tsc)))
}

/// IRR bit 2 of `APIC` state `s`, the VP's pending NMI.
pub open spec fn nmi_of(s: Seq<u32>) -> bool {
    s[21] & 4 != 0
}

/// The pending events `events` of a VP whose vLAPIC took an `APIC` state, and now holds `a`, with a
/// pending NMI if `nmi`: the state's IRR words replace the events of their vectors, the NMI's and
/// 16 to 255, with the VMM's, as hv-spec's `abi::apic::set_irr` takes them, and the write drops the
/// latched INIT and SIPI (`unlatched`). The vectors below 16 but the NMI's are no IRR word's, and
/// their events stay.
pub open spec fn state_events(events: Set<Event>, a: Apic, nmi: bool) -> Set<Event> {
    let kept = unlatched(events).filter(|e: Event| !(e.vector == 2 || 16 <= e.vector < 256));
    let vectors = Set::<nat>::range(16, 256).filter(|v: nat| a.ints.irr[v as int]).map_by(
        |v: nat| Event { source: IrqSource::Vmm, vector: v },
        |e: Event| e.vector,
    );
    if nmi {
        kept.union(vectors).insert(Event { source: IrqSource::Vmm, vector: 2 })
    } else {
        kept.union(vectors)
    }
}

/// `APIC` state `s` with 0 for the timer's registers, as the vLAPIC's registers have them
/// (hv-vlapic's `registers::state`), since the count is the side's own.
pub open spec fn untimed(s: Seq<u32>) -> Seq<u32> {
    with_timer(s, TimerWords { initial: 0, current: 0, divide: 0 })
}

/// What SetVpState of `APIC` state `s` makes of APIC side `l` when the root's TSC reads `tsc`,
/// as hv-vlapic's `Vlapic::set_state` and `Counter::restore` take it, or `None` if the side refuses
/// it. An enabled vLAPIC takes a state that it can hold in its mode (`state_valid`), with the
/// timer's registers as a count can have them (`timer_valid`), and loads it (`loaded`), which
/// disarms the timer if its mode changes. The count goes on with what the state's had left,
/// by the timer's clock (`restored`), with no floor to wait for. A globally disabled vLAPIC, which
/// holds the state that INIT left, takes only the state that it reports, with IRR bit 2 either way,
/// and keeps its registers and its count. Either way, IRR bit 2 assigns the pending NMI, and the
/// events follow the IRR (`state_events`).
pub open spec fn set(l: LocalView, s: Seq<u32>, tsc: u64) -> Option<LocalView> {
    let mode = apic_mode(l.base);
    let on = mode is XApic || mode is X2Apic;
    let now = clock_of(l.rate, tsc);
    let taken = if on {
        &&& state_valid(l.apic, mode is X2Apic, untimed(s))
        &&& timer_valid(timer_of(s), s[32], now is Some)
    } else {
        &&& state_allows(l.apic, false, nmi_of(s), untimed(s))
        &&& timer_of(s) == timer_words(l.apic, l.count, now)
    };
    if taken {
        let apic = if on {
            loaded(l.apic, mode is X2Apic, s)
        } else {
            l.apic
        };
        Some(
            LocalView {
                apic,
                deadline: deadline_after(l.apic, apic, l.deadline),
                count: if on {
                    restored(timer_of(s), now)
                } else {
                    l.count
                },
                held: if on {
                    0
                } else {
                    l.held
                },
                events: state_events(l.events, apic, nmi_of(s)),
                ..l
            },
        )
    } else {
        None
    }
}

} // verus!
