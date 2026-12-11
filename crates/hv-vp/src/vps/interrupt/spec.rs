// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_partition::ports::vps::Vps;
use hv_spec::env::received;
use hv_spec::exit::NMI_VECTOR;
use hv_spec::hypercall::InterruptKind::Nmi;
use hv_spec::hypercall::interrupt::{named, woken};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Partition, Receipt, Vp};
use vstd::prelude::*;

use super::Receipts;
use crate::directory::{MAX_VPS, interrupt::Outcome, ipi::spec::bits};

verus! {

/// Only this child's VP views may change; its metadata, phase and claims stay put.
pub open spec fn framed<V: Vps>(before: &V, after: &V, p: nat) -> bool {
    &&& after.cpus() == before.cpus()
    &&& after.enterable() == before.enterable()
    &&& after.held() == before.held()
    &&& forall|q: nat| q != p ==> #[trigger] after.vps(q) == before.vps(q)
    &&& forall|q: nat| #[trigger] after.phase(q) == before.phase(q)
    &&& forall|q: nat| #[trigger] after.metadata(q) == before.metadata(q)
    &&& forall|q: nat| #[trigger] after.tsc_offset(q) == before.tsc_offset(q)
    &&& forall|q: nat| #[trigger] after.hypercall_page(q) == before.hypercall_page(q)
    &&& forall|q: nat| #[trigger] after.msrs(q) == before.msrs(q)
    &&& forall|q: nat, j: nat| #[trigger] after.parked_shut(q, j) == before.parked_shut(q, j)
}

pub(super) open spec fn nmis(part: Partition, dest: u64, logical: bool) -> Receipts {
    Map::new(named(part, Nmi, dest, logical), |_i: nat| (NMI_VECTOR, Receipt::Pend))
}

pub(super) open spec fn pended(part: Partition, p: nat, i: nat) -> Vp {
    received(
        part.vps[i],
        VpRef { partition: p, index: i },
        Event { source: IrqSource::Vmm, vector: NMI_VECTOR },
        Receipt::Pend,
    )
}

pub(super) open spec fn prefix(
    part: Partition,
    p: nat,
    took: Receipts,
    end: nat,
    vps: Map<nat, Vp>,
    out: Outcome,
) -> bool {
    &&& vps.dom() == part.vps.dom()
    &&& forall|j: nat| #[trigger]
        vps.contains_key(j) ==> vps[j] == if j < end && took.contains_key(j) {
            pended(part, p, j)
        } else {
            part.vps[j]
        }
    &&& out.empty_destination == (forall|j: nat| #[trigger] took.contains_key(j) ==> end <= j)
    &&& forall|j: int|
        0 <= j < MAX_VPS ==> #[trigger] bits(out.wake)[j] == (j < end && woken(part, took).contains(
            j as nat,
        ))
}

} // verus!
