// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's latched INIT and SIPI, applied to its APIC side (docs/architecture/vlapic.md,
//! "INIT and SIPI"; hv-spec's `hypercall::vp::init_applied` and `sipi_applied`). The VP's dispatch
//! applies them, INIT first. INIT resets the vLAPIC as an INIT does (hv-vlapic's `Vlapic::init`),
//! which keeps IA32_APIC_BASE and the APIC ID, stops the timer's count, drops the pending NMI and the
//! vLAPIC's interrupts but a SIPI that came after it, and leaves the VP waiting for a SIPI. A SIPI
//! then starts a VP that waits for one, and goes either way. What they do to the VP's registers,
//! `signal::child` does to its record.

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_spec::exit::is_sipi;
#[cfg(verus_only)]
use hv_spec::state::Event;

use hv_vlapic::count::Counter;

use super::{Activity, Local};
#[cfg(verus_only)]
use super::{tied, view_of};
#[cfg(verus_only)]
use spec::{applied, started};

verus! {

impl Local {
    /// Applies the side's latched INIT, then its latched SIPI (`spec::applied`). It returns whether
    /// the INIT applied, and the SIPI's vector if the SIPI started the VP (`spec::started`), so that
    /// the dispatch applies the same to the VP's record.
    pub fn apply_latches(&mut self) -> (r: (bool, Option<u8>))
        requires
            tied(*old(self)),
        ensures
            tied(*final(self)),
            !final(self).init && final(self).sipi is None,
            final(self).dirty == old(self).dirty,
            view_of(Some(*final(self))) == Some(applied(view_of(Some(*old(self)))->Some_0)),
            r.0 == old(self).init,
            r.1 == started(*old(self)),
    {
        proof {
            proofs::lemma_latch_fields(*self);
        }
        let init = self.init;
        if init {
            let ghost before = *self;
            self.vlapic.init();
            self.count = Counter::power_up();
            self.events = Ghost(self.events@.filter(|e: Event| is_sipi(e)));
            self.nmi = false;
            self.init = false;
            self.activity = Activity::WaitForSipi;
            proof {
                proofs::lemma_init_tied(before, *self);
            }
        }
        let start = match self.sipi {
            None => None,
            Some(vector) => {
                let ghost before = *self;
                self.events = Ghost(self.events@.filter(|e: Event| !is_sipi(e)));
                self.sipi = None;
                let start = if let Activity::WaitForSipi = self.activity {
                    self.activity = Activity::Active;
                    Some(vector)
                } else {
                    None
                };
                proof {
                    proofs::lemma_sipi_tied(before, *self);
                }
                start
            },
        };
        (init, start)
    }
}

} // verus!
