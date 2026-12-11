// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

pub use hv_partition::ports::interrupt::spec::framed;
use hv_spec::env::received;
use hv_spec::exit::NMI_VECTOR;
use hv_spec::hypercall::InterruptKind;
use hv_spec::hypercall::interrupt::{named, proofs::flags, takes, woken};
use hv_spec::prim::VpRef;
use hv_spec::state::{Event, IrqSource, Partition, Receipt, Vp};
use hv_virt::block::ControlBlock;
use hv_vlapic::local::Pin;
use vstd::prelude::*;

use super::{Blocks, Children, Delivery, Kind, Receipts, Record, Records, Request};
use crate::apic::send::Pend;
use crate::directory::interrupt::{Route, Trace, spec::arbitrated};
use crate::directory::{MAX_VPS, interrupt::Outcome, ipi::spec::bits};

verus! {

impl<B: ControlBlock + 'static, M: Records<Record<B>> + Blocks<B> + 'static> Children<B, M> {
    /// Only lowest priority can stop early, and only its trace names a single receiver.
    pub open(super) spec fn finalized_scan(
        &self,
        p: u16,
        q: Request,
        t: Trace,
        out: Outcome,
    ) -> bool {
        let route = match q.kind {
            Kind::Fixed | Kind::LowestPriority => Route::Bus {
                dest: q.dest,
                logical: q.logical,
                pend: Pend::Fixed { vector: q.vector as u8, level: q.level },
            },
            Kind::Nmi => Route::Bus { dest: q.dest, logical: q.logical, pend: Pend::Nmi },
            Kind::Lint0 => Route::Pin { dest: q.dest, pin: Pin::Lint0 },
            Kind::Lint1 => Route::Pin { dest: q.dest, pin: Pin::Lint1 },
        };
        &&& self.directory.scan(p as u64, route, t.visits, out)
        &&& if q.kind is LowestPriority {
            arbitrated(t)
        } else {
            t.visits.len() == MAX_VPS && t.receiver is None
        }
    }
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
