// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::vp::WakeSet;
use hv_hwspec::lapic::local::Pin;
use hv_spec::hypercall::interrupt::{delivered, named, proofs::flags, results, woken};
use hv_spec::hypercall::{InterruptKind, InterruptRequest};
use hv_spec::prim::VpIndex;
use hv_spec::state::{Partition, Vp};
use vstd::prelude::*;

use super::{Kind, Outcome, Receipts, Request, Vps};
use crate::ports::vps::MAX_VPS;

verus! {

impl View for Request {
    type V = InterruptRequest;

    open spec fn view(&self) -> InterruptRequest {
        InterruptRequest {
            kind: match self.kind {
                Kind::Fixed => InterruptKind::Fixed,
                Kind::LowestPriority => InterruptKind::LowestPriority,
                Kind::Nmi => InterruptKind::Nmi,
                Kind::Lint0 => InterruptKind::Lint { pin: Pin::Lint0 },
                Kind::Lint1 => InterruptKind::Lint { pin: Pin::Lint1 },
            },
            dest: self.dest,
            logical: self.logical,
            vector: self.vector as nat,
            level: self.level,
        }
    }
}

/// Bit `i % 8` of byte `i / 8` names VP `i` in a wake set.
pub open spec fn bits(wake: WakeSet) -> Seq<bool> {
    Seq::new(256, |i: int| (wake.0@[i / 8] >> ((i % 8) as u64)) & 1 == 1)
}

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

pub open spec fn setup_result(
    part: Partition,
    p: nat,
    request: Request,
    out: Outcome,
    took: Receipts,
    vps: Map<VpIndex, Vp>,
) -> bool {
    let q = request@;
    &&& results(part, q.kind, q.vector, q.level, q.logical, q.dest, took)
    &&& vps == delivered(part, p, took).vps
    &&& bits(out.wake) == flags(woken(part, took), MAX_VPS as nat)
    &&& out.empty_destination == named(part, q.kind, q.dest, q.logical).is_empty()
}

} // verus!
