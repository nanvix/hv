// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a stage B VP's latched INIT and SIPI do to its APIC side (`super`), as hv-spec's dispatch
//! applies them (`hypercall::vp::init_applied`, `sipi_applied`).

use vstd::prelude::*;

use hv_hwspec::lapic::mode::init;
use hv_hwspec::lapic::timer::{count_power_up, deadline_after};
use hv_spec::exit::{is_init, is_sipi};
use hv_spec::state::{Activity, Event};

use crate::apic::Local;
use crate::apic::history::LocalView;

verus! {

/// APIC side `v` once its latched INIT, if any, applies: the vLAPIC's registers after INIT
/// (hv-hwspec's `init`), with the timer's deadline that they leave (`deadline_after`) and its count
/// stopped (`count_power_up`); of the events, only a latched SIPI, which came after the INIT; and
/// waiting for a SIPI.
pub open spec fn init_side(v: LocalView) -> LocalView {
    if exists|e: Event| #[trigger] v.events.contains(e) && is_init(e) {
        LocalView {
            apic: init(v.apic),
            deadline: deadline_after(v.apic, init(v.apic), v.deadline),
            count: count_power_up(),
            held: 0,
            events: v.events.filter(|e: Event| is_sipi(e)),
            activity: Activity::WaitForSipi,
            ..v
        }
    } else {
        v
    }
}

/// APIC side `v` once its latched SIPI, if any, applies: a VP that waits for a SIPI starts, active,
/// and the latch goes either way.
pub open spec fn sipi_side(v: LocalView) -> LocalView {
    if exists|e: Event| #[trigger] v.events.contains(e) && is_sipi(e) {
        LocalView {
            events: v.events.filter(|e: Event| !is_sipi(e)),
            activity: if v.activity is WaitForSipi {
                Activity::Active
            } else {
                v.activity
            },
            ..v
        }
    } else {
        v
    }
}

/// APIC side `v` once its latches apply, INIT first (`init_side`, `sipi_side`).
pub open spec fn applied(v: LocalView) -> LocalView {
    sipi_side(init_side(v))
}

/// The vector of side `l`'s latched SIPI if the SIPI starts the VP: one that INIT leaves waiting
/// for it, or that waits already.
pub open spec fn started(l: Local) -> Option<u8> {
    if l.init || l.activity is WaitForSipi {
        l.sipi
    } else {
        None
    }
}

} // verus!
