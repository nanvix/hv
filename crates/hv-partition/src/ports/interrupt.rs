// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Destination-based VMM interrupt requests and results, and the VP port's setup delivery contract.

use hv_abi_verus::vp::WakeSet;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::input_valid;
use hv_spec::prim::VpIndex;
use hv_spec::state::{Partition, Receipt};
use vstd::prelude::*;

use super::Vps;
#[cfg(verus_only)]
use super::spec::stage_b;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Fixed,
    LowestPriority,
    Nmi,
    Lint0,
    Lint1,
}

/// The request after wire fields such as the type and VTL have been decoded. Keep the full
/// vector until it has been checked; NMI and LINT ignore it rather than narrowing it.
#[derive(Clone, Copy)]
pub struct Request {
    pub kind: Kind,
    pub dest: u64,
    pub logical: bool,
    pub vector: u32,
    pub level: bool,
}

impl Request {
    pub fn valid(self) -> (ok: bool)
        ensures
            ok == input_valid(self@.kind, self.logical, self.vector as nat),
    {
        match self.kind {
            Kind::Fixed | Kind::LowestPriority => self.vector >= 16 && self.vector <= 255,
            Kind::Nmi => true,
            Kind::Lint0 | Kind::Lint1 => !self.logical,
        }
    }
}

pub struct Outcome {
    pub wake: WakeSet,
    /// True only when no destination matched, not when every named receiver dropped the vector.
    pub empty_destination: bool,
}

pub type Receipts = Map<VpIndex, (nat, Receipt)>;

/// Only setup uses one stable partition state for every receiver. A finalized scan must not
/// implement this contract by snapshotting its VPs.
pub trait SetupInterrupts: Vps {
    /// Return `None` for invalid input, before touching any receiver or counting a miss.
    /// Otherwise the delivery path has already counted an empty destination; the caller must not.
    fn deliver_setup_interrupt(&mut self, p: u16, q: Request, part: Ghost<Partition>) -> (r: Option<
        (Outcome, Ghost<Receipts>),
    >)
        requires
            old(self).wf(),
            old(self).phase(p as nat) == Some(hv_spec::state::Phase::Setup),
            part@.phase is Setup && part@.apic,
            old(self).vps(p as nat) == part@.vps,
            forall|i: nat| #[trigger] part@.vps.contains_key(i) ==> stage_b(part@.vps[i]),
        ensures
            r is Some <==> input_valid(q@.kind, q.logical, q.vector as nat),
            r is None ==> *final(self) == *old(self),
            final(self).wf(),
            spec::framed(old(self), final(self), p as nat),
            r matches Some((out, took)) ==> spec::setup_result(
                part@,
                p as nat,
                q,
                out,
                took@,
                final(self).vps(p as nat),
            ),
    ;
}

} // verus!
