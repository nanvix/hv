// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The setup branch of a destination-based VMM interrupt to a stage B child.

use hv_spec::hypercall::Output;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::{delivered, woken};
use hv_spec::state::State;
use vstd::prelude::*;

use crate::partition::{Partitions, Phase};
use crate::ports::interrupt::{Outcome, Request, SetupInterrupts};
use crate::ports::{AddressSpace, Iommu, RootEpt, Shootdown};

pub mod input;
#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;
#[cfg(verus_keep_ghost)]
pub(crate) mod walk;

verus! {

pub enum SetupDelivery {
    /// The caller must take the finalized receiver holds; this is not an ABI failure.
    Finalized,
    Invalid,
    Delivered(Outcome),
}

impl<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: SetupInterrupts> Partitions<
    A,
    S,
    E,
    I,
    V,
> {
    /// Try the single-state setup branch after `apic_partition` identified a stage B child.
    /// A finalized child is left untouched for its ordered scan.
    pub fn try_setup_interrupt(&mut self, p: u64, q: Request, pre: Ghost<State>) -> (r: (
        SetupDelivery,
        Ghost<State>,
        Ghost<Output>,
    ))
        requires
            old(self).refines(pre@),
            pre@.is_child(p as nat),
            pre@.partitions[p as nat].apic,
        ensures
            final(self).refines(r.1@),
            crate::partition::o1::call::kept(*final(self), *old(self)),
            !(r.0 is Delivered) ==> *final(self) == *old(self),
            spec::setup_ran(pre@, p as nat, q@, r.0, r.1@, r.2@),
    {
        let ghost before = *self;
        let ghost part = pre@.partitions[p as nat];
        proof {
            proofs::lemma_child(before, pre@, p as nat);
        }
        if let Phase::Finalized = self.child_at(p as usize).phase {
            proof {
                crate::partition::o1::call::lemma_kept_refl(before);
            }
            return (SetupDelivery::Finalized, pre, Ghost(Output::None));
        }
        match self.vps.deliver_setup_interrupt(p as u16, q, Ghost(part)) {
            None => {
                proof {
                    crate::partition::o1::call::lemma_kept_refl(before);
                }
                (SetupDelivery::Invalid, pre, Ghost(Output::None))
            },
            Some((out, _receipts)) => {
                let ghost took = _receipts@;
                let ghost answer = Output::Interrupts {
                    took,
                    wake: woken(part, took),
                    empty_destination: out.empty_destination,
                };
                proof {
                    proofs::lemma_delivered(before, *self, pre@, p as nat, took);
                }
                let ghost post = pre@.with_partition(p as nat, delivered(part, p as nat, took));
                (SetupDelivery::Delivered(out), Ghost(post), Ghost(answer))
            },
        }
    }
}

} // verus!
