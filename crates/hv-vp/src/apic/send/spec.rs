// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a sender's delivery does to a stage B VP's APIC side (`super::pend`).

use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::{receive_fixed, software_enabled};
use hv_hwspec::msr::apic_mode;
use hv_spec::exit::written_events;
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource};

use super::Pend;
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;

verus! {

/// The vLAPIC of APIC side `v` takes fixed interrupts: it's globally enabled, and software-enabled
/// (SVR bit 8). A software-disabled vLAPIC drops them, as hv-vlapic's does, which hv-hwspec's
/// `receive_fixed` allows, even for a vector whose IRR bit is already set.
pub open spec fn takes_fixed(v: LocalView) -> bool {
    &&& apic_mode(v.base) is XApic || apic_mode(v.base) is X2Apic
    &&& software_enabled(v.apic.ints)
}

/// Pending events `events` once a fixed interrupt with `vector` arrives from `source` at a vLAPIC
/// that takes fixed interrupts if `takes`: a legal vector's event, which the write's events then
/// keep only if the IRR has the vector (`exit::written_events`). An illegal vector pends nothing,
/// as the vLAPIC records an error instead, and nor does an interrupt that the vLAPIC drops, even
/// if its vector pends already.
pub open spec fn arrival(events: Set<Event>, source: IrqSource, vector: u8, takes: bool) -> Set<
    Event,
> {
    if takes && vector >= 16 {
        events.insert(Event { source, vector: vector as nat })
    } else {
        events
    }
}

/// The registers `pre` of a vLAPIC with IA32_APIC_BASE `base` may become `post` as the vLAPIC
/// takes a fixed interrupt with `vector`, level-triggered if `level`, as hv-vlapic's `assert_fixed`
/// says: a globally disabled vLAPIC takes nothing, and an enabled one takes the interrupt as
/// hv-hwspec's `receive_fixed` does, then raises the error interrupt if that detected its first
/// error.
pub open spec fn fixed_allows(base: u64, pre: Apic, vector: u8, level: bool, post: Apic) -> bool {
    if apic_mode(base) is XApic || apic_mode(base) is X2Apic {
        exists|mid: Apic|
            #![trigger error_allows(pre.ints.errors, mid, post)]
            {
                &&& receive_fixed(pre.ints, mid.ints, vector, level)
                &&& mid == (Apic { ints: mid.ints, ..pre })
                &&& error_allows(pre.ints.errors, mid, post)
            }
    } else {
        post == pre
    }
}

/// A delivery of `p` from `source` took stage B VP `vp`'s APIC side from `before` to `after`, both
/// tied: a fixed interrupt changes only the vLAPIC's registers, as `fixed_allows` says, and the
/// events, which keep the IRR (`exit::written_events`), with the sender's event for the vector if
/// the vLAPIC takes fixed interrupts (`takes_fixed`), and the VP's own for an error interrupt; an
/// NMI adds the sender's event of vector 2.
pub open spec fn pends(
    before: LocalView,
    after: LocalView,
    vp: VpRef,
    source: IrqSource,
    p: Pend,
) -> bool {
    &&& tied_view(before)
    &&& tied_view(after)
    &&& match p {
        Pend::Fixed { vector, level } => {
            &&& fixed_allows(before.base, before.apic, vector, level, after.apic)
            &&& after == LocalView {
                apic: after.apic,
                events: written_events(
                    arrival(before.events, source, vector, takes_fixed(before)),
                    after.apic,
                    vp,
                ),
                ..before
            }
        },
        Pend::Nmi => after == LocalView {
            events: before.events.insert(Event { source, vector: 2 }),
            ..before
        },
    }
}

} // verus!
