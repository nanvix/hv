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
use hv_spec::hypercall::vp::read_regs;
use hv_spec::prim::{RegId, Regs, VpRef};
use hv_spec::state::{Event, IrqSource, State};
use hv_virt::block::ControlBlock;
use hv_vlapic::registers::proofs::lemma_timer_mode;

use super::spec::{held, read, reset_events, unlatched, written};
use crate::apic::history::LocalView;
use crate::apic::{from_child, lemma_sourced, sourced};
use crate::record::Record;

verus! {

/// GetVpRegisters reads register `n`, one that the APIC side holds, of a stage B VP whose model is
/// its record's with APIC side `l` and the PIC's vector `pic` (`Record::view_b`) as `spec::read`
/// says, whatever the register page's dirty fields `dirty`, which don't name it: hv-spec's
/// `read_regs` takes IA32_APIC_BASE and `InitialApicId` from the registers that `view_b` stores,
/// and CR8, IA32_TSC_DEADLINE, and the internal activity state from `abi::apic::derived`, which
/// reads the TPR and the LVT timer entry that `view_b` stores.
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

/// Events whose vectors are below 256, as a tied side's are (`apic::tied`), hold no latched INIT
/// or SIPI, so a write of the internal activity state leaves them as they are (`unlatched`).
pub proof fn lemma_unlatched(events: Set<Event>)
    requires
        forall|e: Event| #[trigger] events.contains(e) ==> e.vector < 256,
    ensures
        unlatched(events) == events,
{
    assert(unlatched(events) =~= events);
}

/// The events that SetVpRegisters' first `k` entries leave the side with (`written`) are some of
/// its events, and the VMM's NMI, which a reset keeps (`reset_events`).
pub proof fn lemma_written_events(l: LocalView, width: u64, entries: Seq<(u32, u128)>, k: nat)
    ensures
        written(l, width, entries, k) matches Some(m) ==> forall|e: Event| #[trigger]
            m.events.contains(e) ==> l.events.contains(e) || e == (Event {
                source: IrqSource::Vmm,
                vector: 2,
            }),
    decreases k,
{
    if k > 0 {
        lemma_written_events(l, width, entries, (k - 1) as nat);
        if let Some(m) = written(l, width, entries, (k - 1) as nat) {
            let nmi = Event { source: IrqSource::Vmm, vector: 2 };
            assert forall|e: Event| #[trigger]
                reset_events(m.events).contains(e) implies m.events.contains(e) || e == nmi by {}
            assert forall|e: Event| #[trigger]
                unlatched(m.events).contains(e) implies m.events.contains(e) by {}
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
