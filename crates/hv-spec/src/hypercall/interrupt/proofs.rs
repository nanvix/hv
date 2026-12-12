// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The receivers of the VMM's destination-based interrupts against hv-hwspec's IPI model: a VP that
//! a destination names is one that an IPI's destination may address (`lemma_addressed`), the
//! receivers are among the APICs that may receive such an IPI (`lemma_receivers`), and a
//! lowest-priority interrupt goes to the VP that hv picks (`lemma_lowest`). The receivers are some
//! of the partition's VPs (`lemma_receivers_named`), and delivering the interrupt to them preserves
//! the invariant (`lemma_delivered`).
use vstd::prelude::*;

use hv_hwspec::apic::{icr_destination, icr_logical, icr_shorthand};
use hv_hwspec::bits::mask;
use hv_hwspec::lapic::ipi::{self, xapic_destination};

use super::*;
use crate::invariant::*;
use crate::state::proofs::*;

verus! {

/// `least` gives the lowest index in `s`, whenever `s` holds any.
pub proof fn lemma_least(s: Set<VpIndex>)
    ensures
        least(s) is Some <==> exists|i: VpIndex| s.contains(i),
        least(s) matches Some(m) ==> s.contains(m) && forall|j: VpIndex| #[trigger]
            s.contains(j) ==> m <= j,
{
    reveal(least);
    if exists|i: VpIndex| s.contains(i) {
        let i = choose|i: VpIndex| s.contains(i);
        lemma_minimal(s, i);
    }
}

/// Set `s`, which holds `i`, holds a lowest index.
proof fn lemma_minimal(s: Set<VpIndex>, i: VpIndex)
    requires
        s.contains(i),
    ensures
        exists|m: VpIndex| s.contains(m) && forall|j: VpIndex| #[trigger] s.contains(j) ==> m <= j,
    decreases i,
{
    if exists|j: VpIndex| s.contains(j) && j < i {
        let j = choose|j: VpIndex| s.contains(j) && j < i;
        lemma_minimal(s, j);
    } else {
        assert(forall|j: VpIndex| #[trigger] s.contains(j) ==> i <= j);
    }
}

/// The VP that `lowest` picks among the VPs `named` of partition `part` is one of them: the
/// lowest-index one whose vLAPIC is software-enabled, or, if none is, the lowest-index one. It
/// picks one whenever `named` holds any.
pub proof fn lemma_lowest(part: Partition, named: Set<VpIndex>)
    ensures
        lowest(part, named) is Some <==> exists|i: VpIndex| named.contains(i),
        lowest(part, named) matches Some(i) ==> {
            &&& named.contains(i)
            &&& forall|j: VpIndex| #[trigger]
                named.contains(j) && software_enabled(part.vps[j].regs) ==> software_enabled(
                    part.vps[i].regs,
                ) && i <= j
            &&& !software_enabled(part.vps[i].regs) ==> forall|j: VpIndex| #[trigger]
                named.contains(j) ==> i <= j
        },
{
    let enabled = named.filter(|i: VpIndex| software_enabled(part.vps[i].regs));
    assert forall|j: VpIndex| #[trigger]
        named.contains(j) && software_enabled(part.vps[j].regs) implies enabled.contains(j) by {}
    lemma_least(enabled);
    lemma_least(named);
}

/// The VPs that receive the VMM's interrupt are among those that its destination names, which are
/// some of the partition's.
pub proof fn lemma_receivers_named(part: Partition, kind: InterruptKind, dest: u64, logical: bool)
    ensures
        receivers(part, kind, dest, logical) <= named(part, kind, dest, logical),
        named(part, kind, dest, logical) <= part.vps.dom(),
{
    reveal(receivers);
    lemma_lowest(part, named(part, kind, dest, logical));
}

/// The fields of an ICR value from `icr` that hv-hwspec's IPI model reads: no shorthand, the
/// destination mode, and the destination, which fits the mode's field.
pub proof fn lemma_icr(dest: u64, logical: bool, x2apic: bool)
    requires
        fits(dest, x2apic),
    ensures
        icr_shorthand(icr(dest, logical, x2apic)) == 0,
        icr_logical(icr(dest, logical, x2apic)) == logical,
        x2apic ==> icr_destination(icr(dest, logical, x2apic)) == dest,
        !x2apic ==> xapic_destination(icr(dest, logical, x2apic)) == dest,
{
    assert(mask(19, 18) == 0xc_0000 && mask(63, 56) == 0xff00_0000_0000_0000) by (compute);
    assert(1u64 << 11u64 == 0x800) by (compute);
    if x2apic {
        assert({
            let (p, l) = (dest << 32u64, (dest << 32u64) | 0x800);
            &&& (p & 0xc_0000) >> 18u64 == 0 && p & 0x800 == 0 && p >> 32u64 == dest
            &&& (l & 0xc_0000) >> 18u64 == 0 && l & 0x800 != 0 && l >> 32u64 == dest
        }) by (bit_vector)
            requires
                dest < 0x1_0000_0000,
        ;
    } else {
        assert({
            let (p, l) = (dest << 56u64, (dest << 56u64) | 0x800);
            let high = 0xff00_0000_0000_0000u64;
            &&& (p & 0xc_0000) >> 18u64 == 0 && p & 0x800 == 0 && (p & high) >> 56u64 == dest
            &&& (l & 0xc_0000) >> 18u64 == 0 && l & 0x800 != 0 && (l & high) >> 56u64 == dest
        }) by (bit_vector)
            requires
                dest < 0x100,
        ;
    }
}

/// Whether destination `dest` names VP `x` is an answer that hv-hwspec's model of IPI destinations
/// allows, for an IPI without a shorthand in the mode of the VP's enabled vLAPIC, to a destination
/// in that mode's field. Without a shorthand, the sender plays no part, so the VP stands alone.
pub proof fn lemma_addressed(x: Vp, dest: u64, logical: bool)
    requires
        enabled(x.regs),
        fits(dest, x2apic(x.regs)),
    ensures
        ipi::addresses(
            seq![apic_of(x)],
            0,
            icr(dest, logical, x2apic(x.regs)),
            x2apic(x.regs),
            0,
            addressed(x, dest, logical),
        ),
{
    reveal(addressed);
    lemma_icr(dest, logical, x2apic(x.regs));
    assert(seq![apic_of(x)][0] == apic_of(x));
}

/// The delivery mode, in ICR bits 10:8, of an IPI that stands for the VMM's interrupt `kind`, other
/// than a pulse: fixed (000b), lowest priority (001b), or NMI (100b).
pub open spec fn delivery_icr(kind: InterruptKind) -> u64 {
    match kind {
        InterruptKind::LowestPriority => 0x100,
        InterruptKind::Nmi => 0x400,
        _ => 0,
    }
}

/// The delivery modes that `delivery_icr` gives, as hv-hwspec's IPI model reads them in xAPIC
/// mode, where none of them makes the ICR invalid.
proof fn lemma_delivery_icr(kind: InterruptKind)
    ensures
        ipi::delivery(delivery_icr(kind), false) == match kind {
            InterruptKind::LowestPriority => Some(ipi::Delivery::LowestPriority),
            InterruptKind::Nmi => Some(ipi::Delivery::Nmi),
            _ => Some(ipi::Delivery::Fixed),
        },
        !ipi::xapic_invalid(delivery_icr(kind)),
{
    assert(ipi::delivery(0, false) == Some(ipi::Delivery::Fixed) && !ipi::xapic_invalid(0))
        by (compute);
    assert(ipi::delivery(0x100, false) == Some(ipi::Delivery::LowestPriority)
        && !ipi::xapic_invalid(0x100)) by (compute);
    assert(ipi::delivery(0x400, false) == Some(ipi::Delivery::Nmi) && !ipi::xapic_invalid(0x400))
        by (compute);
}

/// One flag per index below `n`: whether `s` holds it.
pub open spec fn flags(s: Set<VpIndex>, n: nat) -> Seq<bool> {
    Seq::new(n, |i: int| s.contains(i as nat))
}

/// The VPs that receive the VMM's interrupt `kind`, other than a pulse, are among those that
/// hv-hwspec's model lets receive an IPI with its delivery mode, in xAPIC mode, which has
/// lowest-priority delivery, of the VPs that its destination names, by index below `n`: each of
/// them, but for a lowest-priority interrupt exactly one, if it names any.
pub proof fn lemma_receivers(part: Partition, kind: InterruptKind, dest: u64, logical: bool, n: nat)
    requires
        !(kind is Lint),
        forall|i: VpIndex| #[trigger] part.vps.contains_key(i) ==> i < n,
    ensures
        ipi::receivers(
            delivery_icr(kind),
            false,
            true,
            flags(named(part, kind, dest, logical), n),
            flags(receivers(part, kind, dest, logical), n),
        ),
{
    reveal(receivers);
    lemma_delivery_icr(kind);
    let named = named(part, kind, dest, logical);
    let (addressed, received) = (flags(named, n), flags(receivers(part, kind, dest, logical), n));
    if kind is LowestPriority {
        lemma_lowest(part, named);
        if let Some(i) = lowest(part, named) {
            assert(received[i as int]);
            assert forall|u: int| 0 <= u < received.len() && #[trigger] received[u] implies u
                == i as int by {}
        } else {
            assert forall|t: int| 0 <= t < addressed.len() implies !#[trigger] addressed[t] by {}
        }
    } else {
        assert(received =~= addressed);
    }
}

/// The events of VP `x`, VP `v`, once it takes the VMM's event `e` with `receipt`: its own, `e`,
/// and the error interrupts that it raises itself.
proof fn lemma_received_events(x: Vp, v: VpRef, e: Event, receipt: Receipt, f: Event)
    requires
        received(x, v, e, receipt).events.contains(f),
    ensures
        x.events.contains(f) || f == e || f.source == (IrqSource::Vp { from: v }),
{
}

/// Delivering the VMM's interrupt to the VPs of child `p` preserves the invariant: each VP keeps
/// its run state and run page, and gains only the VMM's event and the error interrupts that it
/// raises itself.
pub proof fn lemma_delivered(s: State, p: PartitionId, took: Map<VpIndex, (nat, Receipt)>)
    requires
        inv(s),
        s.is_child(p),
    ensures
        inv(s.with_partition(p, delivered(s.partitions[p], p, took))),
{
    reveal(delivered);
    let t = s.with_partition(p, delivered(s.partitions[p], p, took));
    assert(t.partitions.dom() =~= s.partitions.dom());
    lemma_shared_kept(s, t);
    lemma_run_pages_kept(s, t);
    assert forall|w: VpRef| #![trigger t.vp(w)] t.has_vp(w) implies {
        &&& s.has_vp(w)
        &&& t.vp(w).run == s.vp(w).run
    } by {}
    assert(inv_vps(t));
    assert forall|q: PartitionId, b: Gfn|
        t.is_child(q) && #[trigger] t.partitions[q].large.contains(b) implies large_mapped(
        t.aspace(q),
        b,
    ) by {
        assert(s.partitions[q].large.contains(b));
    }
    assert forall|w: VpRef, e: Event|
        t.has_vp(w) && #[trigger] t.vp(w).events.contains(e) implies t.permitted_source(w, e.source)
        && (e.source is Pic ==> s.vp(w).events.contains(e)) by {
        if w.partition == p && took.contains_key(w.index) {
            assert(w == VpRef { partition: p, index: w.index });
            let event = Event { source: IrqSource::Vmm, vector: took[w.index].0 };
            lemma_received_events(s.vp(w), w, event, took[w.index].1, e);
        }
        if s.vp(w).events.contains(e) {
            assert(s.permitted_source(w, e.source));
        }
    }
    assert(inv_interrupts(t));
    assert(inv_pic(t)) by {
        crate::invariant::pic::lemma_pic_kept(s, t);
    }
}

} // verus!
