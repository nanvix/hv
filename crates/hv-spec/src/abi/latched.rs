// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's latched INIT and SIPI, as the VMM reads and writes them (hv-abi's
//! `LATCHED_INIT_SIPI`): whether an INIT and a SIPI wait for the VP's next dispatch, and the SIPI's
//! vector. The model keeps them in `Vp::events` (`exit::is_init`, `exit::is_sipi`), so a VP's
//! `regs` never holds the name: a read derives its value from the events (`read`), and a write
//! replaces the latches with the VMM's (`write`), as the IRR's words replace the vLAPIC's
//! interrupts (`abi::apic::set_irr`). A stage A VP doesn't have the register, since its VMM keeps
//! its INITs and SIPIs.
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;

use super::reg;
use crate::exit::{INIT_SIGNAL, SIPI_SIGNAL, is_init, is_sipi};
use crate::hypercall::vp::sipi_vector;
use crate::prim::Regs;
use crate::state::{Event, IrqSource};

pub mod proofs;

verus! {

/// Register value `value` sets the INIT.
pub open spec fn sets_init(value: int) -> bool {
    value % 2 == 1
}

/// The vector of the SIPI that register value `value` sets, or `None` if it sets none.
pub open spec fn sets_sipi(value: int) -> Option<nat> {
    if value / 2 % 2 == 1 {
        Some((value / 0x100 % 0x100) as nat)
    } else {
        None
    }
}

/// The register's value with the INIT if `init`, and with the SIPI of vector `sipi`, if any.
pub open spec fn value_of(init: bool, sipi: Option<nat>) -> int {
    let low = if init {
        1int
    } else {
        0int
    };
    match sipi {
        Some(vector) => low + 2 + 0x100 * vector,
        None => low,
    }
}

/// Whether the register may hold `value`: no reserved bit, and a vector only with a SIPI.
pub open spec fn valid(value: int) -> bool {
    value == value_of(sets_init(value), sets_sipi(value))
}

/// The register of a VP with pending events `events`: the INIT and the SIPI that the VP's next
/// dispatch applies (`hypercall::vp::init_applied`, `hypercall::vp::sipi_applied`). It's opaque, as
/// those are, so that a read of the VP's other registers doesn't bring the latches into its proof.
#[verifier::opaque]
pub open spec fn read(events: Set<Event>) -> int {
    let init = exists|e: Event| #[trigger] events.contains(e) && is_init(e);
    let sipi = if exists|e: Event| #[trigger] events.contains(e) && is_sipi(e) {
        Some(sipi_vector(events))
    } else {
        None
    };
    value_of(init, sipi)
}

/// The latches that register value `value` stands for, as the VMM's.
pub open spec fn events(value: int) -> Set<Event> {
    let init = if sets_init(value) {
        set![Event { source: IrqSource::Vmm, vector: INIT_SIGNAL }]
    } else {
        Set::empty()
    };
    match sets_sipi(value) {
        Some(vector) => init.insert(Event { source: IrqSource::Vmm, vector: SIPI_SIGNAL + vector }),
        None => init,
    }
}

/// A stage B VP's pending events `events` once a set call writes `regs`: if `regs` names the
/// register, its value's latches (`events`) replace the VP's, and otherwise the VP keeps its own.
/// The decoding names it for the register's own entries, and as 0 for each write of the internal
/// activity state, even of the activity that the VP has, or of the `APIC` state (docs/abi.md,
/// "Stage B"): a VP that such a write leaves waiting for a SIPI waits for a new one. No other write
/// names it, not even `ApicBase`'s, whose change of mode may reset the vLAPIC. It's opaque, as the
/// latches' other steps are, so that SetVpState's effect doesn't bring its filter into every proof
/// that unfolds the calls' effects.
#[verifier::opaque]
pub open spec fn write(events: Set<Event>, regs: Regs) -> Set<Event> {
    let latched = reg(name::LATCHED_INIT_SIPI);
    if regs.contains_key(latched) {
        events.filter(|e: Event| !(is_init(e) || is_sipi(e))).union(self::events(regs[latched]))
    } else {
        events
    }
}

} // verus!

const _: () = {
    use hv_abi_verus::register::LatchedInitSipi;

    // The bits that `sets_init`, `sets_sipi`, and `value_of` read and write.
    assert!(LatchedInitSipi::INIT == 1 && LatchedInitSipi::SIPI == 2);
    assert!(1 << LatchedInitSipi::VECTOR_SHIFT == 0x100);
};
