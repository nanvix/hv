// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Destination-based VMM interrupt requests and the VP port's two delivery contracts.

use hv_abi_verus::vp::WakeSet;
pub use hv_hypercall::call::event::{Kind, Request};
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::input_valid;
use hv_spec::prim::VpIndex;
use hv_spec::state::{Partition, Receipt};
use vstd::prelude::*;

use super::Vps;
#[cfg(verus_only)]
use super::spec::stage_b;

pub mod finalized;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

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

pub trait FinalizedInterrupts: Vps {
    /// The caller has validated the request and keeps membership stable through this call.
    /// The port owns delivery, runner kicks and empty-destination accounting. Its scan, not a table
    /// snapshot, is a run of hv-spec's call over the child's VPs (`finalized::scanned`), whose
    /// holds each found the VP that its view settles to, with the run's wake set and empty
    /// destination as the outcome. Each hold refreshes the view of the VP that it held from what it
    /// left there (`finalized::refreshed`), and the port changes nothing else (`spec::framed`). The
    /// lock holder holds no VP, so none of the holds is of its VP.
    fn scan_interrupt(&mut self, p: u16, cpu: u64, q: Request) -> (r: (
        Outcome,
        Ghost<finalized::Scanned>,
    ))
        requires
            old(self).wf(),
            old(self).held() is None,
            old(self).phase(p as nat) == Some(hv_spec::state::Phase::Finalized),
            cpu < old(self).cpus(),
            input_valid(q@.kind, q.logical, q.vector as nat),
            forall|i: nat| #[trigger]
                old(self).vps(p as nat).contains_key(i) ==> stage_b(old(self).vps(p as nat)[i]),
        ensures
            final(self).wf(),
            finalized::scanned(old(self).vps(p as nat), p as nat, q, r.1@, r.0),
            finalized::refreshed(
                old(self).vps(p as nat),
                final(self).vps(p as nat),
                p as nat,
                r.1@,
            ),
            spec::framed(old(self), final(self), p as nat),
    ;
}

} // verus!
