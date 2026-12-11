// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_partition::ports::vps::Vps;
use hv_spec::env::received;
use hv_spec::exit::NMI_VECTOR;
use hv_spec::hypercall::InterruptKind;
use hv_spec::hypercall::interrupt::{named, proofs::flags, takes, woken};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Partition, Receipt, Vp};
use vstd::prelude::*;

use super::{Delivery, Receipts};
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

impl Delivery {
    pub(super) open spec fn kind(self) -> InterruptKind {
        match self {
            Self::Nmi => InterruptKind::Nmi,
            Self::Fixed { .. } => InterruptKind::Fixed,
            Self::Pin(pin) => InterruptKind::Lint { pin: pin@ },
        }
    }

    pub(super) open spec fn vector(self) -> nat {
        match self {
            Self::Nmi => NMI_VECTOR,
            Self::Fixed { vector, .. } => vector as nat,
            Self::Pin(_) => 0,  // A pin ignores the request vector; each receipt has its own.
        }
    }

    pub(super) open spec fn level(self) -> bool {
        self matches Self::Fixed { level: true, .. }
    }
}

pub(super) open spec fn visited(
    part: Partition,
    msg: Delivery,
    dest: u64,
    logical: bool,
    end: nat,
    took: Receipts,
) -> bool {
    &&& took.dom() == named(part, msg.kind(), dest, logical).filter(|j: nat| j < end)
    &&& forall|i: nat| #[trigger]
        took.contains_key(i) ==> takes(part.vps[i], msg.kind(), msg.vector(), msg.level(), took[i])
}

pub(super) open spec fn received_at(part: Partition, p: nat, i: nat, t: (nat, Receipt)) -> Vp {
    received(
        part.vps[i],
        VpRef { partition: p, index: i },
        Event { source: IrqSource::Vmm, vector: t.0 },
        t.1,
    )
}

pub(super) open spec fn applied(
    part: Partition,
    p: nat,
    took: Receipts,
    vps: Map<nat, Vp>,
    out: Outcome,
) -> bool {
    &&& vps.dom() == part.vps.dom()
    &&& forall|j: nat| #[trigger]
        vps.contains_key(j) ==> vps[j] == if took.contains_key(j) {
            received_at(part, p, j, took[j])
        } else {
            part.vps[j]
        }
    &&& out.empty_destination == took.dom().is_empty()
    &&& bits(out.wake) == flags(woken(part, took), MAX_VPS as nat)
}

} // verus!
