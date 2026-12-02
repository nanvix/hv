// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! INIT and SIPI as hv-level signals, on every platform (owner decision, 2026-12-01). hv emulates
//! the root's writes to its x2APIC ICR and delivers INIT and SIPI to the target CPU's root VP
//! itself. So it relies neither on native INIT, which nested VMX drops for a CPU that runs a
//! guest, nor on the wait-for-SIPI activity state, which nested VMX lacks (docs/nested-probe.md):
//! a root VP that waits for a SIPI isn't enterable, and its CPU parks in hv until the SIPI comes.

use vstd::prelude::*;

use crate::guest::Activity;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A signal that hv's ICR emulation delivers to a root VP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ApSignal {
    /// INIT: the VP resets to the architectural INIT state and waits for a SIPI. At root VP 0,
    /// which runs on the bootstrap processor, INIT resets the platform instead.
    Init,
    /// SIPI: a VP that waits for one starts in real mode at the vector's page (CS selector
    /// `vector << 8`, IP 0).
    Sipi { vector: u8 },
}

impl ApSignal {
    /// The VP's activity after it takes the signal in activity `a`: INIT makes any VP wait for a
    /// SIPI, and a SIPI starts a VP that waits for one and is lost on any other, as on hardware.
    pub open spec fn spec_next(self, a: Activity) -> Activity {
        match self {
            ApSignal::Init => Activity::WaitForSipi,
            ApSignal::Sipi { .. } => if a is WaitForSipi {
                Activity::Active
            } else {
                a
            },
        }
    }

    #[verifier::when_used_as_spec(spec_next)]
    pub fn next(self, a: Activity) -> (r: Activity)
        ensures
            r == self.next(a),
    {
        match self {
            ApSignal::Init => Activity::WaitForSipi,
            ApSignal::Sipi { .. } => match a {
                Activity::WaitForSipi => Activity::Active,
                _ => a,
            },
        }
    }
}

} // verus!
