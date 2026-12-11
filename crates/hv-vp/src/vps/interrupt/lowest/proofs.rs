// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::abi::apic::{APIC_SVR, software_enabled, stored};
use hv_spec::hypercall::InterruptKind::LowestPriority;
use hv_spec::hypercall::interrupt::{
    delivered, lowest, named, proofs::lemma_lowest, receivers, results, takes,
};
use hv_spec::state::{Partition, Vp};
use hv_vlapic::vlapic::Destination;
use vstd::prelude::*;

use super::super::spec::applied;
use super::{Fixed, Outcome, Receipts};
use crate::apic::history::LocalView;
use crate::apic::regs::spec::reads_side;

verus! {

pub(super) proof fn lemma_candidate(part: Partition, i: nat, l: LocalView, dest: u64, logical: bool)
    requires
        part.vps.contains_key(i),
        reads_side(part.vps[i].regs, l),
        l.apic.xapic_id == l.apic.x2apic_id as u8,
    ensures
        ({
            let d = if logical {
                Destination::Logical(dest)
            } else {
                Destination::Physical(dest)
            };
            d.names(l.base, l.apic) == named(part, LowestPriority, dest, logical).contains(i)
        }),
        hv_hwspec::lapic::software_enabled(l.apic.ints) == software_enabled(part.vps[i].regs),
{
    crate::vps::proofs::lemma_interrupt_destination(part, i, l, LowestPriority, dest, logical);
    assert(stored(APIC_SVR));
    let s = l.apic.ints.svr;
    assert((s & 0x100u32 == 0) == ((s as u64) & (1u64 << 8) == 0)) by (bit_vector);
}

pub(super) proof fn lemma_winner(part: Partition, names: Set<nat>, i: nat)
    requires
        names.contains(i),
        software_enabled(part.vps[i].regs),
        forall|j: nat| #[trigger]
            names.contains(j) && j < i ==> !software_enabled(part.vps[j].regs),
    ensures
        lowest(part, names) == Some(i),
{
    lemma_lowest(part, names);
    let w = lowest(part, names)->Some_0;
    assert(names.contains(w) && software_enabled(part.vps[w].regs) && w <= i);
}

pub(super) proof fn lemma_fallback(part: Partition, names: Set<nat>, first: Option<u32>)
    requires
        first matches Some(i) ==> names.contains(i as nat),
        forall|j: nat| #[trigger]
            names.contains(j) ==> !software_enabled(part.vps[j].regs) && (first matches Some(i) && i
                <= j),
    ensures
        lowest(part, names) == match first {
            Some(i) => Some(i as nat),
            None => None,
        },
{
    lemma_lowest(part, names);
    if let Some(w) = lowest(part, names) {
        assert(names.contains(w) && !software_enabled(part.vps[w].regs));
    }
}

pub(super) proof fn lemma_result(
    part: Partition,
    p: nat,
    q: Fixed,
    took: Receipts,
    vps: Map<nat, Vp>,
    out: Outcome,
)
    requires
        applied(part, p, took, vps, out),
        match lowest(part, named(part, LowestPriority, q.dest, q.logical)) {
            Some(i) => took.dom() == set![i],
            None => took.dom().is_empty(),
        },
        forall|i: nat| #[trigger]
            took.contains_key(i) ==> takes(
                part.vps[i],
                LowestPriority,
                q.vector as nat,
                q.level,
                took[i],
            ),
    ensures
        results(part, LowestPriority, q.vector as nat, q.level, q.logical, q.dest, took),
        vps == delivered(part, p, took).vps,
        out.empty_destination == named(part, LowestPriority, q.dest, q.logical).is_empty(),
{
    reveal(receivers);
    reveal(results);
    reveal(delivered);
    lemma_lowest(part, named(part, LowestPriority, q.dest, q.logical));
    assert(took.dom() =~= receivers(part, LowestPriority, q.dest, q.logical));
    assert(vps =~= delivered(part, p, took).vps);
}

} // verus!
