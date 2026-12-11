// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VMM pin pulse on one exclusively held stage B APIC side. The caller does the destination
//! match in the same hold; this operation neither acquires a lock nor reads a runner.

use vstd::prelude::*;

use hv_spec::prim::VpRef;
use hv_vlapic::local::{Pin, PinReceipt, Signal};

use super::{Activity, Local};
#[cfg(verus_only)]
use super::{sourced, tied, view_of};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

impl Local {
    /// Return the activity at a non-dropped receipt, including an INIT or an illegal fixed
    /// vector. ExtINT belongs to the VMM's PIC; a child has no SMI source.
    pub fn pulse(&mut self, pin: Pin, Ghost(vp): Ghost<VpRef>) -> (out: (
        Option<Activity>,
        Ghost<PinReceipt>,
    ))
        requires
            tied(*old(self)),
            sourced(old(self).events@, vp.partition),
        ensures
            tied(*final(self)),
            sourced(final(self).events@, vp.partition),
            ({
                let before = view_of(Some(*old(self)))->Some_0;
                let after = view_of(Some(*final(self)))->Some_0;
                let took = spec::outcome(before.apic, pin@, after.apic, out.1@);
                &&& spec::pulsed(before, after, vp, pin@, out.1@)
                &&& out.0 == if took.1 is Dropped {
                    None
                } else {
                    Some(old(self).activity)
                }
            }),
    {
        let ghost first = *self;
        let r = self.vlapic.pulse(pin);
        self.events = Ghost(spec::events(first.events@, vp, self.vlapic@.1, r));
        let activity = match r {
            PinReceipt::Fixed(_) => {
                proof {
                    proofs::lemma_fixed(first, *self, vp, pin@, r->Fixed_0);
                }
                Some(self.activity)
            },
            PinReceipt::Signal(Signal::Nmi) => {
                self.nmi = true;
                proof {
                    proofs::lemma_nmi(first, *self, vp);
                }
                Some(self.activity)
            },
            PinReceipt::Signal(Signal::Init) => {
                self.init = true;
                self.sipi = None;
                proof {
                    proofs::lemma_init(first, *self, vp);
                }
                Some(self.activity)
            },
            _ => None,
        };
        (activity, Ghost(r))
    }
}

} // verus!
