// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the registers that a stage B VP's APIC side holds: GetVpRegisters reads them of
//! the VP's model as `spec::read` says; SetVpRegisters' entries that the side refuses refuse every
//! longer list; and a change of IA32_APIC_BASE to or from the disabled state leaves the side's
//! events tied to its cleared IRR.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::timer::timer_mode;
use hv_spec::abi::apic::{
    APIC_LVT_TIMER, APIC_TPR, apic_names, irr, nmi_pending, pending, vlapic_events,
};
use hv_spec::abi::latched;
use hv_spec::exit::{SIPI_SIGNAL, is_init, is_sipi};
use hv_spec::hypercall::vp::{read_regs, sipi_vector};
use hv_spec::prim::{RegId, Regs, VpRef};
use hv_spec::state::{Event, IrqSource, State};
use hv_virt::block::ControlBlock;
use hv_vlapic::registers::proofs::lemma_timer_mode;

use super::spec::{held, read, relatched, reset_events, unlatched, vector_of, written};
use crate::apic::history::LocalView;
use crate::apic::latch::proofs::lemma_latch_fields;
use crate::apic::{Local, from_child, latch, lemma_sourced, same_latches, sourced, tied};
use crate::record::Record;

verus! {

/// GetVpRegisters reads register `n`, one that the APIC side holds, of a stage B VP whose model is
/// its record's with APIC side `l` and the PIC's vector `pic` (`Record::view_b`) as `spec::read`
/// says, whatever the register page's dirty fields `dirty`, which don't name it: hv-spec's
/// `read_regs` takes IA32_APIC_BASE and `InitialApicId` from the registers that `view_b` stores,
/// and CR8, IA32_TSC_DEADLINE, and the internal activity state from `abi::apic::derived`, which
/// reads the TPR and the LVT timer entry that `view_b` stores. The latched INIT and SIPI come from
/// the VP's events, which are the side's without a PIC's event.
pub proof fn lemma_read<B: ControlBlock>(
    s: State,
    v: VpRef,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
    ids: Set<RegId>,
    dirty: Regs,
    n: nat,
)
    requires
        s.partitions[v.partition].apic,
        s.vp(v) == rec.view_b(l, pic),
        held(n),
        n == name::LATCHED_INIT_SIPI.0 ==> pic is None,
        ids.contains(n),
        !dirty.contains_key(n),
    ensures
        read_regs(s, v, ids, dirty).contains_key(n),
        read_regs(s, v, ids, dirty)[n] == read(l, n),
{
    broadcast use vstd::set_lib::range_set_properties;

    let regs = rec.view_b(l, pic).regs;
    assert(apic_names().contains(APIC_TPR) && apic_names().contains(APIC_LVT_TIMER));
    assert(regs.contains_key(APIC_TPR) && regs[APIC_TPR] == l.apic.ints.tpr as int);
    assert(regs.contains_key(APIC_LVT_TIMER) && regs[APIC_LVT_TIMER] == l.apic.lvt[1] as int);
    let (tpr, timer) = (l.apic.ints.tpr, l.apic.lvt[1]);
    assert(tpr >> 4u8 == tpr / 16u8) by (bit_vector);
    lemma_timer_mode(timer);
    assert(((timer >> 17u32) & 3u32) as u64 == (timer as u64 >> 17u64) & 3u64) by (bit_vector);
    assert(timer_mode(l.apic) == (timer as u64 >> 17u64) & 3u64);
    assert(n != name::HYPERCALL.0 && n != name::GUEST_OS_ID.0);
}

/// Once SetVpRegisters' first `k` entries are refused, so are its first `j`, from `k` on.
pub proof fn lemma_refused(l: LocalView, width: u64, entries: Seq<(u32, u128)>, k: nat, j: nat)
    requires
        k <= j,
        written(l, width, entries, k) is None,
    ensures
        written(l, width, entries, j) is None,
    decreases j - k,
{
    if j > k {
        lemma_refused(l, width, entries, k, (j - 1) as nat);
    }
}

/// Once the side takes SetVpRegisters' first `j` entries, it takes its first `k`, up to `j`.
pub proof fn lemma_taken(l: LocalView, width: u64, entries: Seq<(u32, u128)>, k: nat, j: nat)
    requires
        k <= j,
        written(l, width, entries, j) is Some,
    ensures
        written(l, width, entries, k) is Some,
{
    if written(l, width, entries, k) is None {
        lemma_refused(l, width, entries, k, j);
    }
}

/// The events that a change of IA32_APIC_BASE to or from the disabled state leaves
/// (`reset_events`) hold no vector of the IRR, and the NMI that they held, if any, as the VMM's.
pub proof fn lemma_reset_events(events: Set<Event>)
    ensures
        irr(reset_events(events)) == Seq::new(256, |_v: int| false),
        nmi_pending(reset_events(events)) == nmi_pending(events),
        forall|e: Event| #[trigger]
            reset_events(events).contains(e) ==> events.contains(e) || e == (Event {
                source: IrqSource::Vmm,
                vector: 2,
            }),
{
    let after = reset_events(events);
    assert forall|v: int| 0 <= v < 256 implies !#[trigger] irr(after)[v] by {
        if 16 <= v && pending(vlapic_events(after), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(after).contains(e) && e.vector == v;
            assert(after.contains(e));
        }
    }
    assert(irr(after) =~= Seq::new(256, |_v: int| false));
    if !nmi_pending(events) && nmi_pending(after) {
        let e = choose|e: Event| #[trigger] after.contains(e) && e.vector == 2;
    }
    if nmi_pending(events) {
        assert(after.contains(Event { source: IrqSource::Vmm, vector: 2 }));
    }
}

/// The events that a change of IA32_APIC_BASE to or from the disabled state leaves
/// (`reset_events`) keep the latched INIT and SIPI, above the IRR's vectors.
pub proof fn lemma_reset_latches(events: Set<Event>)
    ensures
        same_latches(events, reset_events(events)),
{
}

/// A write of the internal activity state, which drops a tied side's latched INIT and SIPI from its
/// events (`unlatched`), leaves the IRR and the NMI that they give, and events with x86 vectors,
/// none of them the PIC's, so the side is tied once its fields drop them too.
pub proof fn lemma_unlatched(l: Local)
    requires
        tied(l),
    ensures
        irr(unlatched(l.events@)) == irr(l.events@),
        nmi_pending(unlatched(l.events@)) == nmi_pending(l.events@),
        forall|e: Event| #[trigger]
            unlatched(l.events@).contains(e) ==> !(e.source is Pic) && e.vector < 256,
{
    let (events, after) = (l.events@, unlatched(l.events@));
    assert forall|v: int| 0 <= v < 256 implies #[trigger] irr(after)[v] == irr(events)[v] by {
        if 16 <= v && pending(vlapic_events(events), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(events).contains(e) && e.vector == v;
            assert(vlapic_events(after).contains(e));
        }
        if 16 <= v && pending(vlapic_events(after), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(after).contains(e) && e.vector == v;
            assert(vlapic_events(events).contains(e));
        }
    }
    assert(irr(after) =~= irr(events));
    if nmi_pending(events) {
        let e = choose|e: Event| #[trigger] events.contains(e) && e.vector == 2;
        assert(after.contains(e));
    }
    if nmi_pending(after) {
        let e = choose|e: Event| #[trigger] after.contains(e) && e.vector == 2;
        assert(events.contains(e));
    }
}

/// The register of a tied side's latches reads as the value of its `init` and `sipi` fields
/// (hv-spec's `abi::latched::read`, `abi::latched::value_of`): its events hold a latch exactly when
/// the fields do, and every SIPI among them has `sipi`'s vector.
pub proof fn lemma_latches_read(l: Local)
    requires
        tied(l),
    ensures
        latched::read(l.events@) == latched::value_of(l.init, vector_of(l.sipi)),
{
    reveal(latched::read);
    lemma_latch_fields(l);
    if let Some(v) = l.sipi {
        assert forall|e: Event| #[trigger] l.events@.contains(e) && is_sipi(e) implies e.vector
            == SIPI_SIGNAL + v as nat by {
            assert(latch(e, l.init, l.sipi));
        }
        assert(sipi_vector(l.events@) == v as nat);
    }
}

/// A write of `value` to the latches' register, which puts its latches in place of a tied side's
/// (`relatched`), leaves the IRR and the NMI that the side's events give, and only events with x86
/// vectors, none of them the PIC's, but for its own latches: so the side is tied once its fields
/// hold those too.
pub proof fn lemma_relatched(l: Local, value: int)
    requires
        tied(l),
    ensures
        ({
            let after = relatched(l.events@, value);
            let (init, sipi) = (latched::sets_init(value), latched::sets_sipi(value));
            &&& irr(after) == irr(l.events@)
            &&& nmi_pending(after) == nmi_pending(l.events@)
            &&& forall|e: Event| #[trigger]
                after.contains(e) ==> !(e.source is Pic) && (e.vector < 256 || init && is_init(e)
                    || (sipi matches Some(v) && e.vector == SIPI_SIGNAL + v))
            &&& init ==> exists|e: Event| #[trigger] after.contains(e) && is_init(e)
            &&& sipi matches Some(v) ==> exists|e: Event| #[trigger]
                after.contains(e) && e.vector == SIPI_SIGNAL + v
        }),
{
    let (kept, after) = (unlatched(l.events@), relatched(l.events@, value));
    lemma_unlatched(l);
    let latches = latched::events(value);
    if latched::sets_init(value) {
        let e = Event { source: IrqSource::Vmm, vector: hv_spec::exit::INIT_SIGNAL };
        assert(latches.contains(e) && after.contains(e) && is_init(e));
    }
    if let Some(v) = latched::sets_sipi(value) {
        let e = Event { source: IrqSource::Vmm, vector: SIPI_SIGNAL + v };
        assert(latches.contains(e) && after.contains(e));
    }
    assert forall|v: int| 0 <= v < 256 implies #[trigger] irr(after)[v] == irr(kept)[v] by {
        if 16 <= v && pending(vlapic_events(kept), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(kept).contains(e) && e.vector == v;
            assert(vlapic_events(after).contains(e));
        }
        if 16 <= v && pending(vlapic_events(after), v as nat) {
            let e = choose|e: Event| #[trigger] vlapic_events(after).contains(e) && e.vector == v;
            assert(vlapic_events(kept).contains(e));
        }
    }
    assert(irr(after) =~= irr(kept));
    if nmi_pending(kept) {
        let e = choose|e: Event| #[trigger] kept.contains(e) && e.vector == 2;
        assert(after.contains(e));
    }
    if nmi_pending(after) {
        let e = choose|e: Event| #[trigger] after.contains(e) && e.vector == 2;
        assert(kept.contains(e));
    }
}

/// The events that SetVpRegisters' first `k` entries leave the side with (`written`) are some of
/// its events, and the VMM's: the NMI that a reset keeps (`reset_events`), and the latches that
/// their register's entry writes (`relatched`).
pub proof fn lemma_written_events(l: LocalView, width: u64, entries: Seq<(u32, u128)>, k: nat)
    ensures
        written(l, width, entries, k) matches Some(m) ==> forall|e: Event| #[trigger]
            m.events.contains(e) ==> l.events.contains(e) || e.source is Vmm,
    decreases k,
{
    if k > 0 {
        lemma_written_events(l, width, entries, (k - 1) as nat);
        if let Some(m) = written(l, width, entries, (k - 1) as nat) {
            let value = entries[k - 1].1 as int;
            assert forall|e: Event| #[trigger]
                reset_events(m.events).contains(e) implies m.events.contains(e)
                || e.source is Vmm by {}
            assert forall|e: Event| #[trigger]
                unlatched(m.events).contains(e) implies m.events.contains(e) by {}
            assert forall|e: Event| #[trigger]
                relatched(m.events, value).contains(e) implies m.events.contains(e)
                || e.source is Vmm by {}
        }
    }
}

/// The side that SetVpRegisters' `entries` leave, when it takes them all, keeps its events from
/// sources that hv-spec permits at a VP of partition `p` (`apic::sourced`) if `l`'s are.
pub proof fn lemma_entries_sourced(l: LocalView, width: u64, entries: Seq<(u32, u128)>, p: nat)
    requires
        sourced(l.events, p),
        written(l, width, entries, entries.len()) is Some,
    ensures
        sourced(written(l, width, entries, entries.len())->Some_0.events, p),
{
    let m = written(l, width, entries, entries.len())->Some_0;
    lemma_written_events(l, width, entries, entries.len());
    assert forall|e: Event| #[trigger] m.events.contains(e) implies l.events.contains(e)
        || from_child(e, p) by {}
    lemma_sourced(l.events, m.events, p);
}

} // verus!
