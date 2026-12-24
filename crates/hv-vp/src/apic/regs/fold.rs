// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SetVpRegisters' entries on a stage B VP's APIC side, in hv-spec's terms (`lemma_fold`): the
//! side takes them exactly when hv-spec's stage B fold does (hv-partition's `apic_fold`, over
//! hv-spec's `decode::vp::apic_entry`), and then holds what hv-spec's SetVpState leaves of the VP
//! (hv-partition's `apic_written`): its registers, with the vLAPIC's in place of the APIC's names
//! (`spec::side_regs`), its pending events, and its activity. GetVpRegisters reads the side's
//! registers as hv-partition's `apic_read` says (`lemma_read_side`). The VP port's operations on
//! the side show their effect on the VP's view through them.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::mode::init;
use hv_hwspec::lapic::timer::{count_power_up, deadline_after, timer_mode};
use hv_hwspec::lapic::{cr8_from_tpr, tpr_from_cr8};
use hv_hwspec::msr::{apic_base_write_faults, apic_mode};
use hv_partition::ports::spec::{apic_fold, apic_held, apic_read, apic_written};
use hv_spec::abi::apic::{
    APIC_ICR, APIC_IRR0, APIC_LDR, APIC_LVT_TIMER, APIC_TPR, apic_names, apic_of, base,
    base_effect, count_name, deadline_mode, flag, folded_name, irr_word, kept, lvt_entry, mode,
    nmi_pending, regs_of, set_irr, stored, to_x2apic, value_of, word, written_vector,
};
use hv_spec::abi::decode::vp::apic_entry;
use hv_spec::abi::latched::proofs::lemma_same_write;
use hv_spec::abi::{U64_RANGE, latched, reg};
use hv_spec::exit::maxphyaddr;
use hv_spec::prim::{RegId, Regs};
use hv_spec::state::{Activity, Event, IrqSource, Vp};
use hv_vlapic::registers::proofs::lemma_timer_mode;

use super::proofs::lemma_reset_events;
use super::spec::{
    activity_state, entry, held, holds_side, read, relatched, reset_events, sets_activity,
    side_regs, tpr_class, unlatched, written,
};
use crate::apic::history::LocalView;

verus! {

/// What SetVpRegisters' entries keep between APIC side `m`, which the side's writes left of side
/// `l`, and hv-spec's fold of the same entries on VP `v`, whose registers hold `l`'s and whose
/// events are `l`'s, which wrote `w` and left the activity `act`:
/// - the VP's registers with `w` hold `m`'s (`spec::holds_side`), and `w` names only registers
///   that the fold writes (hv-spec's `abi::apic::folded_name`);
/// - once a change of IA32_APIC_BASE reset the APIC, `w` holds the IRR's eight words, clear but
///   for `l`'s pending NMI, and `m`'s events are those that the reset left (`spec::reset_events`).
///   Before, `w` holds none of them, and `m`'s events are `l`'s. Either way, `m` has the latched
///   INIT and SIPI that `w` writes, if it writes them (hv-spec's `abi::latched::write`);
/// - once `w` writes the internal activity state, `act` is `m`'s activity. Before, `act` is
///   `v`'s, and `m`'s activity is `l`'s.
pub open spec fn folds(v: Vp, l: LocalView, w: Regs, act: Activity, m: LocalView) -> bool {
    &&& holds_side(v.regs.union_prefer_right(w), m)
    &&& names_folded(w)
    &&& irr_folded(l, w, m)
    &&& activity_folded(v, l, w, act, m)
}

/// The fold's writes `w` name only registers that it writes (hv-spec's `abi::apic::folded_name`)
/// (`folds`).
pub open spec fn names_folded(w: Regs) -> bool {
    forall|id: RegId| #[trigger] w.contains_key(id) ==> folded_name(id)
}

/// The events that the fold's writes `w` leave of events `events`: a reset's (`spec::reset_events`)
/// if `w` holds the IRR's words, with the latched INIT and SIPI that `w` writes in place of theirs
/// (hv-spec's `abi::latched::write`).
pub open spec fn folded_events(events: Set<Event>, w: Regs) -> Set<Event> {
    let reset = if w.contains_key(APIC_IRR0) {
        reset_events(events)
    } else {
        events
    };
    latched::write(reset, w)
}

/// The IRR's words in the fold's writes `w`, and side `m`'s events, from side `l`'s (`folds`).
pub open spec fn irr_folded(l: LocalView, w: Regs, m: LocalView) -> bool {
    &&& if w.contains_key(APIC_IRR0) {
        irr_reset(w, nmi_pending(l.events))
    } else {
        forall|id: RegId| #[trigger] w.contains_key(id) ==> !irr_word(id)
    }
    &&& m.events == folded_events(l.events, w)
}

/// Registers `w` hold the IRR's eight words as an INIT leaves them (hv-spec's
/// `abi::apic::base_effect`): clear but for the pending NMI, `nmi`, in the first word's bit 2.
pub open spec fn irr_reset(w: Regs, nmi: bool) -> bool {
    forall|id: RegId| #[trigger]
        irr_word(id) ==> w.contains_key(id) && w[id] == if id == APIC_IRR0 && nmi {
            4int
        } else {
            0int
        }
}

/// Registers `w2` that hold the IRR's words as `w` does hold them as an INIT leaves them if `w`
/// does.
proof fn lemma_irr_kept(w: Regs, w2: Regs, nmi: bool)
    requires
        irr_reset(w, nmi),
        forall|id: RegId| #[trigger]
            irr_word(id) ==> w2.contains_key(id) == w.contains_key(id) && w2[id] == w[id],
    ensures
        irr_reset(w2, nmi),
{
}

/// The fold's activity `act`, and side `m`'s, from VP `v`'s and side `l`'s (`folds`).
pub open spec fn activity_folded(
    v: Vp,
    l: LocalView,
    w: Regs,
    act: Activity,
    m: LocalView,
) -> bool {
    if w.contains_key(reg(name::INTERNAL_ACTIVITY_STATE)) {
        act == m.activity
    } else {
        act == v.activity && m.activity == l.activity
    }
}

/// The names that `regs_of` writes are the stored ones and the IRR's words.
proof fn lemma_apic_names(id: RegId)
    ensures
        apic_names().contains(id) == (stored(id) || irr_word(id)),
{
    broadcast use vstd::set_lib::range_set_properties;

}

/// A word of clear flags is clear.
pub(super) proof fn lemma_word_clear(s: Seq<bool>, n: nat, k: nat)
    requires
        n < 8,
        k <= 32,
        forall|i: int| 0 <= i < 256 ==> !#[trigger] s[i],
    ensures
        word(s, n, k) == 0,
    decreases k,
{
    if k > 0 {
        lemma_word_clear(s, n, (k - 1) as nat);
    }
}

/// A second reset leaves the events that the first one left.
proof fn lemma_reset_twice(events: Set<Event>)
    ensures
        reset_events(reset_events(events)) == reset_events(events),
{
    let once = reset_events(events);
    lemma_reset_events(events);
    assert(reset_events(once) =~= once);
}

/// The latches that `w2` writes replace the ones that `w` wrote before.
proof fn lemma_latches_twice(events: Set<Event>, w: Regs, w2: Regs)
    requires
        w2.contains_key(reg(name::LATCHED_INIT_SIPI)),
    ensures
        latched::write(latched::write(events, w), w2) == latched::write(events, w2),
{
    reveal(latched::write);
    assert(latched::write(latched::write(events, w), w2) =~= latched::write(events, w2));
}

/// A write of the latches replaces them as the side's does (`spec::relatched`), and one of 0 drops
/// them (`spec::unlatched`).
proof fn lemma_latches_written(events: Set<Event>, w: Regs)
    requires
        w.contains_key(reg(name::LATCHED_INIT_SIPI)),
    ensures
        latched::write(events, w) == relatched(events, w[reg(name::LATCHED_INIT_SIPI)]),
        w[reg(name::LATCHED_INIT_SIPI)] == 0 ==> latched::write(events, w) == unlatched(events),
{
    reveal(latched::write);
    let value = w[reg(name::LATCHED_INIT_SIPI)];
    assert(latched::write(events, w) =~= relatched(events, value));
    if value == 0 {
        assert(relatched(events, value) =~= unlatched(events));
    }
}

/// A reset and a write of the latches commute: they change apart events, the IRR's and the NMI's,
/// and the latches, above them.
proof fn lemma_reset_latches(events: Set<Event>, w: Regs)
    ensures
        reset_events(latched::write(events, w)) == latched::write(reset_events(events), w),
        nmi_pending(latched::write(events, w)) == nmi_pending(events),
{
    reveal(latched::write);
    let after = latched::write(events, w);
    if nmi_pending(events) {
        let e = choose|e: Event| #[trigger] events.contains(e) && e.vector == 2;
        assert(after.contains(e));
    }
    if nmi_pending(after) {
        let e = choose|e: Event| #[trigger] after.contains(e) && e.vector == 2;
        assert(events.contains(e));
    }
    assert(reset_events(after) =~= latched::write(reset_events(events), w));
}

/// The events that the fold's writes leave (`folded_events`) don't change with a write of a
/// register that's none of the IRR's words nor the latches.
proof fn lemma_folded_kept(events: Set<Event>, w: Regs, id: RegId, value: int)
    requires
        !irr_word(id),
        id != reg(name::LATCHED_INIT_SIPI),
    ensures
        folded_events(events, w.insert(id, value)) == folded_events(events, w),
{
    assert(irr_word(APIC_IRR0));
    lemma_same_write(events, w.insert(id, value), w);
    lemma_same_write(reset_events(events), w.insert(id, value), w);
}

/// The registers that `side_regs` gives hold the side's (`holds_side`).
pub proof fn lemma_side_regs(regs: Regs, l: LocalView)
    ensures
        holds_side(side_regs(regs, l), l),
{
    broadcast use vstd::set_lib::range_set_properties;

    let r = side_regs(regs, l);
    assert forall|id: RegId| #[trigger] stored(id) implies r.contains_key(id) && r[id] == value_of(
        l.apic,
        false,
        id,
    ) by {
        lemma_apic_names(id);
    }
}

/// The TPR's class that the registers `side_regs` gives hold is side `l`'s CR8 (`spec::read`).
pub proof fn lemma_side_class(regs: Regs, l: LocalView)
    ensures
        tpr_class(side_regs(regs, l)) == cr8_from_tpr(l.apic.ints.tpr) as int,
{
    lemma_side_regs(regs, l);
    assert(stored(APIC_TPR));
    let tpr = l.apic.ints.tpr;
    assert(tpr >> 4u8 == tpr / 16u8) by (bit_vector);
}

/// An entry for IA32_APIC_BASE that changes no mode keeps `folds`.
proof fn lemma_base_same(v: Vp, l: LocalView, w: Regs, act: Activity, m: LocalView, to: u64)
    requires
        folds(v, l, w, act, m),
        apic_mode(m.base) == apic_mode(to),
    ensures
        folds(
            v,
            l,
            w.insert(reg(name::APIC_BASE), to as int),
            act,
            LocalView { base: to, deadline: deadline_after(m.apic, m.apic, m.deadline), ..m },
        ),
{
    let w2 = w.insert(reg(name::APIC_BASE), to as int);
    let m2 = LocalView { base: to, deadline: deadline_after(m.apic, m.apic, m.deadline), ..m };
    let (regs, regs2) = (v.regs.union_prefer_right(w), v.regs.union_prefer_right(w2));
    assert forall|id: RegId| #[trigger] stored(id) implies regs2.contains_key(id) && regs2[id]
        == value_of(m2.apic, false, id) by {
        assert(regs.contains_key(id) && regs[id] == value_of(m.apic, false, id));
    }
    assert(holds_side(regs2, m2));
    lemma_keeps(v, l, w, act, m, reg(name::APIC_BASE), to as int, act, m2);
}

/// `folds` but for its registers' clause (`holds_side`) holds of `w` with name `id` written, which
/// isn't one of the IRR's words, nor the internal activity state's unless `activity` is `m2`'s,
/// and of side `m2`, with `m`'s events, but with the latches that `id` writes if it's theirs, and,
/// unless it's the internal activity state, `m`'s activity: so `folds` holds of them once
/// `holds_side` does.
proof fn lemma_keeps(
    v: Vp,
    l: LocalView,
    w: Regs,
    act: Activity,
    m: LocalView,
    id: RegId,
    value: int,
    activity: Activity,
    m2: LocalView,
)
    requires
        folds(v, l, w, act, m),
        folded_name(id),
        !irr_word(id),
        if id == reg(name::INTERNAL_ACTIVITY_STATE) {
            activity == m2.activity
        } else {
            activity == act && m2.activity == m.activity
        },
        m2.events == if id == reg(name::LATCHED_INIT_SIPI) {
            latched::write(m.events, w.insert(id, value))
        } else {
            m.events
        },
        holds_side(v.regs.union_prefer_right(w.insert(id, value)), m2),
    ensures
        folds(v, l, w.insert(id, value), activity, m2),
{
    let w2 = w.insert(id, value);
    assert(w2.contains_key(APIC_IRR0) == w.contains_key(APIC_IRR0)) by {
        assert(irr_word(APIC_IRR0));
    }
    if id == reg(name::LATCHED_INIT_SIPI) {
        let reset = if w.contains_key(APIC_IRR0) {
            reset_events(l.events)
        } else {
            l.events
        };
        lemma_latches_twice(reset, w, w2);
        assert(m2.events == folded_events(l.events, w2));
    } else {
        lemma_folded_kept(l.events, w, id, value);
    }
    if w.contains_key(APIC_IRR0) {
        lemma_irr_kept(w, w2, nmi_pending(l.events));
    } else {
        assert forall|k: RegId| #[trigger] w2.contains_key(k) implies !irr_word(k) by {
            if k != id {
                assert(w.contains_key(k));
            }
        }
    }
    assert(irr_folded(l, w2, m2));
    assert forall|k: RegId| #[trigger] w2.contains_key(k) implies folded_name(k) by {
        if k != id {
            assert(w.contains_key(k));
        }
    }
    assert(names_folded(w2));
    assert(activity_folded(v, l, w2, activity, m2));
}

/// An entry for IA32_APIC_BASE that changes xAPIC mode to x2APIC mode keeps `folds`: both clear
/// the LDR and ICR bits 63:32.
proof fn lemma_base_x2(v: Vp, l: LocalView, w: Regs, act: Activity, m: LocalView, to: u64)
    requires
        folds(v, l, w, act, m),
        apic_mode(m.base) is XApic,
        apic_mode(to) is X2Apic,
    ensures
        ({
            let cur = Vp { regs: v.regs.union_prefer_right(w), ..v };
            let apic = to_x2apic(m.apic);
            folds(
                v,
                l,
                w.union_prefer_right(base_effect(cur, to)).insert(reg(name::APIC_BASE), to as int),
                act,
                LocalView {
                    apic,
                    base: to,
                    deadline: deadline_after(m.apic, apic, m.deadline),
                    ..m
                },
            )
        }),
{
    let regs = v.regs.union_prefer_right(w);
    let cur = Vp { regs, ..v };
    let a = apic_of(cur);
    assert(stored(APIC_ICR) && stored(APIC_LDR));
    assert(a.icr == m.apic.icr);
    assert(mode(regs) == apic_mode(m.base));
    let apic = to_x2apic(m.apic);
    let w2 = w.union_prefer_right(base_effect(cur, to)).insert(reg(name::APIC_BASE), to as int);
    let regs2 = v.regs.union_prefer_right(w2);
    let m2 = LocalView { apic, base: to, deadline: deadline_after(m.apic, apic, m.deadline), ..m };
    assert forall|id: RegId| #[trigger] stored(id) implies regs2.contains_key(id) && regs2[id]
        == value_of(apic, false, id) by {
        if id != APIC_LDR && id != APIC_ICR {
            assert(regs2[id] == regs[id]);
        }
    }
    assert(timer_mode(apic) == timer_mode(m.apic));
    assert(holds_side(regs2, m2));
    assert forall|id: RegId| #[trigger] w2.contains_key(id) implies folded_name(id) && (
    w.contains_key(id) || id == APIC_LDR || id == APIC_ICR || id == reg(name::APIC_BASE)) by {}
    assert(names_folded(w2));
    assert(w2.contains_key(reg(name::INTERNAL_ACTIVITY_STATE)) == w.contains_key(
        reg(name::INTERNAL_ACTIVITY_STATE),
    ));
    assert(w2.contains_key(APIC_IRR0) == w.contains_key(APIC_IRR0));
    lemma_same_write(l.events, w2, w);
    lemma_same_write(reset_events(l.events), w2, w);
    assert(folded_events(l.events, w2) == folded_events(l.events, w));
    if w.contains_key(APIC_IRR0) {
        lemma_irr_kept(w, w2, nmi_pending(l.events));
        assert(irr_folded(l, w2, m2));
    } else {
        assert(irr_folded(l, w2, m2));
    }
    assert(activity_folded(v, l, w2, act, m2));
}

/// The IRR's words that an INIT leaves, with the pending NMI `nmi` (`abi::apic::regs_of`): clear
/// but for the NMI's bit in the first word.
proof fn lemma_init_irr(a: hv_hwspec::lapic::access::Apic, nmi: bool, id: RegId)
    requires
        irr_word(id),
    ensures
        regs_of(init(a), nmi).contains_key(id),
        regs_of(init(a), nmi)[id] == if id == APIC_IRR0 && nmi {
            4int
        } else {
            0int
        },
{
    lemma_apic_names(id);
    lemma_word_clear(init(a).ints.irr, (id - APIC_IRR0) as nat, 32);
    assert(0u32 | 4u32 == 4u32) by (bit_vector);
    assert(0u32 | 0u32 == 0u32) by (bit_vector);
}

/// An entry for IA32_APIC_BASE that changes the mode to or from the disabled state keeps `folds`:
/// both take the registers that an INIT leaves, with the timer's count stopped, and the events but
/// the IRR's, with the pending NMI as the VMM's.
proof fn lemma_base_reset(v: Vp, l: LocalView, w: Regs, act: Activity, m: LocalView, to: u64)
    requires
        folds(v, l, w, act, m),
        v.events == l.events,
        apic_mode(m.base) != apic_mode(to),
        !(apic_mode(m.base) is XApic && apic_mode(to) is X2Apic),
    ensures
        ({
            let cur = Vp { regs: v.regs.union_prefer_right(w), ..v };
            let apic = init(m.apic);
            folds(
                v,
                l,
                w.union_prefer_right(base_effect(cur, to)).insert(reg(name::APIC_BASE), to as int),
                act,
                LocalView {
                    apic,
                    base: to,
                    deadline: deadline_after(m.apic, apic, m.deadline),
                    count: count_power_up(),
                    events: reset_events(m.events),
                    ..m
                },
            )
        }),
{
    let regs = v.regs.union_prefer_right(w);
    let cur = Vp { regs, ..v };
    let a = apic_of(cur);
    let nmi = nmi_pending(l.events);
    let (ias, iai, tsd) = (
        reg(name::INTERNAL_ACTIVITY_STATE),
        reg(name::INITIAL_APIC_ID),
        reg(name::TSC_DEADLINE),
    );
    lemma_apic_names(reg(name::LATCHED_INIT_SIPI));
    lemma_apic_names(ias);
    lemma_apic_names(iai);
    lemma_apic_names(tsd);
    assert(stored(APIC_LVT_TIMER));
    assert(a.lvt[1] == m.apic.lvt[1]);
    assert(timer_mode(a) == timer_mode(m.apic));
    assert(mode(regs) == apic_mode(m.base));
    let apic = init(m.apic);
    assert(timer_mode(init(a)) == timer_mode(apic));
    let effect = base_effect(cur, to);
    let w2 = w.union_prefer_right(effect).insert(reg(name::APIC_BASE), to as int);
    let regs2 = v.regs.union_prefer_right(w2);
    let m2 = LocalView {
        apic,
        base: to,
        deadline: deadline_after(m.apic, apic, m.deadline),
        count: count_power_up(),
        events: reset_events(m.events),
        ..m
    };
    assert forall|id: RegId| #[trigger] stored(id) implies regs2.contains_key(id) && regs2[id]
        == value_of(apic, false, id) by {
        lemma_apic_names(id);
    }
    assert(regs2.contains_key(tsd) && regs2[tsd] == m2.deadline as int);
    assert(regs2.contains_key(iai) && regs2[iai] == m2.apic.x2apic_id as int);
    assert(holds_side(regs2, m2));
    assert forall|id: RegId| #[trigger] irr_word(id) implies w2.contains_key(id) && w2[id] == if id
        == APIC_IRR0 && nmi {
        4int
    } else {
        0int
    } by {
        lemma_init_irr(a, nmi, id);
    }
    assert(irr_reset(w2, nmi));
    assert(w2.contains_key(APIC_IRR0)) by {
        assert(irr_word(APIC_IRR0));
    }
    assert forall|id: RegId| #[trigger] w2.contains_key(id) implies folded_name(id) by {
        lemma_apic_names(id);
    }
    let before = if w.contains_key(APIC_IRR0) {
        reset_events(l.events)
    } else {
        l.events
    };
    lemma_reset_twice(l.events);
    lemma_reset_latches(before, w);
    lemma_same_write(reset_events(l.events), w2, w);
    assert(reset_events(before) == reset_events(l.events));
    assert(w2.contains_key(ias) == w.contains_key(ias));
    assert(m2.events == folded_events(l.events, w2));
    assert(names_folded(w2));
    assert(irr_folded(l, w2, m2));
    assert(activity_folded(v, l, w2, act, m2));
}

/// An entry of `value` for IA32_APIC_BASE keeps `folds`: the side takes it exactly when hv-spec's
/// fold does, against the same IA32_APIC_BASE and the guest's MAXPHYADDR, and both change the
/// APIC alike (`abi::apic::base_effect`, `abi::apic::base_change`).
pub proof fn lemma_base(
    v: Vp,
    l: LocalView,
    w: Regs,
    act: Activity,
    m: LocalView,
    width: u64,
    value: int,
)
    requires
        folds(v, l, w, act, m),
        v.events == l.events,
        width as nat == maxphyaddr(v),
    ensures
        ({
            let n = name::APIC_BASE.0 as nat;
            let cur = Vp { regs: v.regs.union_prefer_right(w), ..v };
            let fold = apic_entry(cur, w, act, n, value);
            let ias = reg(name::INTERNAL_ACTIVITY_STATE);
            &&& (entry(m, width, n, value) is Some) == (fold is Some)
            &&& entry(m, width, n, value) matches Some(m2) ==> folds(
                v,
                l,
                fold->Some_0.0,
                fold->Some_0.1,
                m2,
            )
            &&& fold matches Some((w2, _)) ==> w2.contains_key(ias) == w.contains_key(ias)
        }),
{
    let regs = v.regs.union_prefer_right(w);
    let cur = Vp { regs, ..v };
    assert(base(regs) == m.base);
    assert(maxphyaddr(cur) == maxphyaddr(v));
    lemma_apic_names(reg(name::INTERNAL_ACTIVITY_STATE));
    if 0 <= value < U64_RANGE && !apic_base_write_faults(true, false, width, m.base, value as u64) {
        let to = value as u64;
        assert(to as int == value);
        if apic_mode(m.base) == apic_mode(to) {
            lemma_base_same(v, l, w, act, m, to);
            assert(base_effect(cur, to) =~= Map::<RegId, int>::empty());
            assert(w.union_prefer_right(base_effect(cur, to)) =~= w);
        } else if apic_mode(m.base) is XApic && apic_mode(to) is X2Apic {
            lemma_base_x2(v, l, w, act, m, to);
        } else {
            lemma_base_reset(v, l, w, act, m, to);
        }
    }
}

/// An entry of `value` for `InitialApicId` keeps `folds`: both take the same IDs.
proof fn lemma_id(v: Vp, l: LocalView, w: Regs, act: Activity, m: LocalView, value: int)
    requires
        folds(v, l, w, act, m),
        0 <= value < 0xffff_ffff,
    ensures
        folds(
            v,
            l,
            w.insert(reg(name::INITIAL_APIC_ID), value),
            act,
            LocalView {
                apic: hv_hwspec::lapic::access::Apic {
                    x2apic_id: value as u32,
                    xapic_id: value as u8,
                    ..m.apic
                },
                ..m
            },
        ),
{
    let iai = reg(name::INITIAL_APIC_ID);
    let m2 = LocalView {
        apic: hv_hwspec::lapic::access::Apic {
            x2apic_id: value as u32,
            xapic_id: value as u8,
            ..m.apic
        },
        ..m
    };
    let (regs, regs2) = (
        v.regs.union_prefer_right(w),
        v.regs.union_prefer_right(w.insert(iai, value)),
    );
    assert forall|id: RegId| #[trigger] stored(id) implies regs2.contains_key(id) && regs2[id]
        == value_of(m2.apic, false, id) by {
        assert(regs.contains_key(id) && regs[id] == value_of(m.apic, false, id));
    }
    assert(holds_side(regs2, m2));
    lemma_keeps(v, l, w, act, m, iai, value, act, m2);
}

/// A write of `value` to the latched INIT and SIPI keeps `folds`: the side takes them at once
/// (`spec::relatched`), and the fold once it ends (hv-spec's `abi::latched::write`).
proof fn lemma_latched(v: Vp, l: LocalView, w: Regs, act: Activity, m: LocalView, value: int)
    requires
        folds(v, l, w, act, m),
    ensures
        folds(
            v,
            l,
            w.insert(reg(name::LATCHED_INIT_SIPI), value),
            act,
            LocalView { events: relatched(m.events, value), ..m },
        ),
{
    let latched = reg(name::LATCHED_INIT_SIPI);
    let w2 = w.insert(latched, value);
    let m2 = LocalView { events: latched::write(m.events, w2), ..m };
    let (regs, regs2) = (v.regs.union_prefer_right(w), v.regs.union_prefer_right(w2));
    assert forall|id: RegId| #[trigger] stored(id) implies regs2.contains_key(id) && regs2[id]
        == value_of(m2.apic, false, id) by {
        assert(regs.contains_key(id) && regs[id] == value_of(m.apic, false, id));
    }
    assert(holds_side(regs2, m2));
    lemma_latches_written(m.events, w2);
    lemma_keeps(v, l, w, act, m, latched, value, act, m2);
}

/// An entry of `value` for the internal activity state keeps `folds`: both take the activity, and
/// both drop the latched INIT and SIPI (`spec::unlatched`), which the fold writes as 0.
proof fn lemma_activity(
    v: Vp,
    l: LocalView,
    w: Regs,
    act: Activity,
    m: LocalView,
    value: int,
    activity: Activity,
)
    requires
        folds(v, l, w, act, m),
    ensures
        folds(
            v,
            l,
            w.insert(reg(name::INTERNAL_ACTIVITY_STATE), value).insert(
                reg(name::LATCHED_INIT_SIPI),
                0,
            ),
            activity,
            LocalView { activity, events: unlatched(m.events), ..m },
        ),
{
    let ias = reg(name::INTERNAL_ACTIVITY_STATE);
    let (w2, m2) = (w.insert(ias, value), LocalView { activity, ..m });
    let (regs, regs2) = (v.regs.union_prefer_right(w), v.regs.union_prefer_right(w2));
    assert forall|id: RegId| #[trigger] stored(id) implies regs2.contains_key(id) && regs2[id]
        == value_of(m2.apic, false, id) by {
        assert(regs.contains_key(id) && regs[id] == value_of(m.apic, false, id));
    }
    assert(holds_side(regs2, m2));
    lemma_keeps(v, l, w, act, m, ias, value, activity, m2);
    lemma_latched(v, l, w2, activity, m2, 0);
    lemma_latches_written(m.events, w2.insert(reg(name::LATCHED_INIT_SIPI), 0));
}

/// An entry of `value` for IA32_TSC_DEADLINE keeps `folds`: both take it in TSC-deadline mode
/// only, which the LVT's timer entry, the same in both, selects.
proof fn lemma_deadline(v: Vp, l: LocalView, w: Regs, act: Activity, m: LocalView, value: u64)
    requires
        folds(v, l, w, act, m),
    ensures
        deadline_mode(v.regs.union_prefer_right(w)) == (timer_mode(m.apic) == 2),
        folds(
            v,
            l,
            w.insert(reg(name::TSC_DEADLINE), value as int),
            act,
            LocalView { deadline: value, ..m },
        ),
{
    let tsd = reg(name::TSC_DEADLINE);
    let regs = v.regs.union_prefer_right(w);
    let timer = m.apic.lvt[1];
    assert(stored(APIC_LVT_TIMER));
    assert(lvt_entry(regs, 1) == timer);
    lemma_timer_mode(timer);
    assert(((timer >> 17u32) & 3u32) as u64 == (timer as u64 >> 17u64) & 3u64) by (bit_vector);
    let m2 = LocalView { deadline: value, ..m };
    let regs2 = v.regs.union_prefer_right(w.insert(tsd, value as int));
    assert forall|id: RegId| #[trigger] stored(id) implies regs2.contains_key(id) && regs2[id]
        == value_of(m2.apic, false, id) by {
        assert(regs.contains_key(id) && regs[id] == value_of(m.apic, false, id));
    }
    assert(holds_side(regs2, m2));
    lemma_keeps(v, l, w, act, m, tsd, value as int, act, m2);
}

/// An entry of `value` for CR8 keeps `folds`: both set the TPR to the class, with the sub-class
/// clear.
proof fn lemma_cr8(v: Vp, l: LocalView, w: Regs, act: Activity, m: LocalView, value: u64)
    requires
        folds(v, l, w, act, m),
        value < 0x10,
    ensures
        folds(
            v,
            l,
            w.insert(APIC_TPR, value * 16),
            act,
            LocalView {
                apic: hv_hwspec::lapic::access::Apic {
                    ints: hv_hwspec::lapic::Lapic { tpr: tpr_from_cr8(value), ..m.apic.ints },
                    ..m.apic
                },
                ..m
            },
        ),
{
    assert(((value & 0xf) << 4u64) as u8 == (value * 16) as u8) by (bit_vector)
        requires
            value < 0x10,
    ;
    assert(tpr_from_cr8(value) as int == value * 16);
    assert(stored(APIC_TPR));
    let m2 = LocalView {
        apic: hv_hwspec::lapic::access::Apic {
            ints: hv_hwspec::lapic::Lapic { tpr: tpr_from_cr8(value), ..m.apic.ints },
            ..m.apic
        },
        ..m
    };
    let (regs, regs2) = (
        v.regs.union_prefer_right(w),
        v.regs.union_prefer_right(w.insert(APIC_TPR, value * 16)),
    );
    assert forall|id: RegId| #[trigger] stored(id) implies regs2.contains_key(id) && regs2[id]
        == value_of(m2.apic, false, id) by {
        if id != APIC_TPR {
            assert(regs.contains_key(id) && regs[id] == value_of(m.apic, false, id));
        }
    }
    assert(holds_side(regs2, m2));
    lemma_keeps(v, l, w, act, m, APIC_TPR, value * 16, act, m2);
}

/// SetVpRegisters' first `k` entries keep `folds` between APIC side `l` and VP `v`, whose
/// registers hold `l`'s, whose events are `l`'s, and whose physical addresses have `width` bits,
/// the guest's (hv-spec's `exit::maxphyaddr`): the side takes them exactly when hv-spec's fold does
/// (`ports::spec::apic_fold`), and the fold writes the internal activity state exactly when one of
/// them names it.
pub proof fn lemma_folds(v: Vp, l: LocalView, width: u64, entries: Seq<(u32, u128)>, k: nat)
    requires
        k <= entries.len(),
        holds_side(v.regs, l),
        v.events == l.events,
        width as nat == maxphyaddr(v),
    ensures
        (written(l, width, entries, k) is Some) == (apic_fold(v, entries, k) is Some),
        written(l, width, entries, k) matches Some(m) ==> {
            let (w, act) = apic_fold(v, entries, k)->Some_0;
            &&& folds(v, l, w, act, m)
            &&& w.contains_key(reg(name::INTERNAL_ACTIVITY_STATE)) == exists|j: int|
                0 <= j < k && #[trigger] entries[j].0 == name::INTERNAL_ACTIVITY_STATE.0
        },
    decreases k,
{
    if k == 0 {
        assert(v.regs.union_prefer_right(Map::<RegId, int>::empty()) =~= v.regs);
        assert(folded_events(l.events, Map::empty()) == l.events) by {
            reveal(latched::write);
        }
    } else {
        let j = (k - 1) as nat;
        lemma_folds(v, l, width, entries, j);
        if let Some(m) = written(l, width, entries, j) {
            let (w, act) = apic_fold(v, entries, j)->Some_0;
            let (n, value) = entries[j as int];
            let cur = Vp { regs: v.regs.union_prefer_right(w), ..v };
            if n == name::APIC_BASE.0 {
                lemma_base(v, l, w, act, m, width, value as int);
            } else if n == name::INITIAL_APIC_ID.0 {
                if 0 <= value < 0xffff_ffff {
                    lemma_id(v, l, w, act, m, value as int);
                }
            } else if n == name::INTERNAL_ACTIVITY_STATE.0 {
                if value <= 2 {
                    let activity = if value == 0 {
                        Activity::Active
                    } else if value == 1 {
                        Activity::WaitForSipi
                    } else {
                        Activity::Halted
                    };
                    lemma_activity(v, l, w, act, m, value as int, activity);
                }
            } else if n == name::LATCHED_INIT_SIPI.0 {
                lemma_latched(v, l, w, act, m, value as int);
            } else if n == name::TSC_DEADLINE.0 {
                if (value as int) < U64_RANGE {
                    lemma_deadline(v, l, w, act, m, value as u64);
                    assert(apic_held(n as nat));
                }
            } else if n == name::CR8.0 {
                if value < 0x10 {
                    lemma_cr8(v, l, w, act, m, value as u64);
                }
            } else {
                assert(!apic_held(n as nat));
            }
            if written(l, width, entries, k) is Some {
                let (w2, _) = apic_fold(v, entries, k)->Some_0;
                assert(w2.contains_key(reg(name::INTERNAL_ACTIVITY_STATE)) == exists|i: int|
                    0 <= i < k && #[trigger] entries[i].0 == name::INTERNAL_ACTIVITY_STATE.0) by {
                    if n == name::INTERNAL_ACTIVITY_STATE.0 {
                        assert(entries[j as int].0 == name::INTERNAL_ACTIVITY_STATE.0);
                    }
                }
            }
        }
    }
}

/// The events that SetVpState leaves of events `events`, which hold no PIC's event, once a fold
/// whose writes are `w` wrote them (`abi::apic::set_irr`, after `abi::latched::write`):
/// `folded_events`, as hv's side leaves them. The IRR's words, if `w` holds all eight, clear but for
/// the pending NMI, leave the events that a reset leaves (`spec::reset_events`), while none leaves
/// them as they are.
proof fn lemma_set_irr(events: Set<Event>, w: Regs)
    requires
        forall|e: Event| #[trigger] events.contains(e) ==> !(e.source is Pic),
        w.contains_key(APIC_IRR0) ==> irr_reset(w, nmi_pending(events)),
        !w.contains_key(APIC_IRR0) ==> forall|id: RegId| #[trigger]
            w.contains_key(id) ==> !irr_word(id),
    ensures
        set_irr(latched::write(events, w), w) == folded_events(events, w),
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

    let kept = latched::write(events, w);
    lemma_reset_latches(events, w);
    assert forall|e: Event| #[trigger] kept.contains(e) implies !(e.source is Pic) by {
        reveal(latched::write);
    }
    let after = set_irr(kept, w);
    if w.contains_key(APIC_IRR0) {
        assert forall|v: nat| v < 256 implies #[trigger] written_vector(w, v) == (v == 2 || 16
            <= v) by {
            assert(irr_word(APIC_IRR0 + v / 32));
        }
        assert forall|v: nat| v < 256 && written_vector(w, v) implies #[trigger] flag(
            w,
            APIC_IRR0,
            v,
        ) == (v == 2 && nmi_pending(events)) by {
            let k = (v % 32) as u32;
            assert(irr_word(APIC_IRR0 + v / 32));
            assert(w[APIC_IRR0 + v / 32] == if v / 32 == 0 && nmi_pending(events) {
                4int
            } else {
                0int
            });
            assert((4u32 & (1u32 << k) != 0) == (k == 2)) by (bit_vector)
                requires
                    k < 32,
            ;
            assert(0u32 & (1u32 << k) == 0) by (bit_vector);
        }
        assert(after =~= reset_events(kept));
    } else {
        assert forall|v: nat| #[trigger] written_vector(w, v) implies false by {
            assert(irr_word(APIC_IRR0 + v / 32));
        }
        assert(after =~= kept);
    }
}

/// The registers that SetVpState leaves once it writes `w` over a VP's registers `side_regs(regs,
/// l)` (`abi::apic::kept`), when `w`, over them, holds side `m`'s (`folds`), are `side_regs(regs,
/// m)`.
proof fn lemma_kept(regs: Regs, l: LocalView, w: Regs, m: LocalView)
    requires
        holds_side(side_regs(regs, l).union_prefer_right(w), m),
        forall|id: RegId| #[trigger] w.contains_key(id) ==> folded_name(id),
    ensures
        side_regs(regs, l).union_prefer_right(kept(w)) == side_regs(regs, m),
{
    broadcast use vstd::set_lib::range_set_properties;

    let (before, after) = (side_regs(regs, l), side_regs(regs, m));
    let got = before.union_prefer_right(kept(w));
    lemma_side_regs(regs, l);
    lemma_side_regs(regs, m);
    assert forall|id: RegId| #[trigger] got.contains_key(id) == after.contains_key(id) by {
        lemma_apic_names(id);
    }
    assert forall|id: RegId| #[trigger] got.contains_key(id) implies got[id] == after[id] by {
        lemma_apic_names(id);
        if count_name(id) {
            assert(before.union_prefer_right(w)[id] == after[id]);
        }
    }
    assert(got =~= after);
}

/// SetVpRegisters' `entries` do to APIC side `l` what hv-spec's stage B fold and SetVpState do to
/// a VP `v` whose registers are `regs` with `l`'s in place of the APIC's names (`side_regs`),
/// whose pending events are `l`'s, with no PIC event, and whose physical addresses have `width`
/// bits, the guest's (hv-spec's `exit::maxphyaddr`): the side takes them exactly when the fold
/// does (`ports::spec::apic_fold`), and then leaves the VP as hv-spec's SetVpState does
/// (`ports::spec::apic_written`): `regs` with the new side's in place of the APIC's names, its
/// events, and the activity that the fold leaves, which is the new side's if the entries write the
/// internal activity state (`spec::sets_activity`), and `v`'s otherwise, while the side keeps its
/// own.
pub proof fn lemma_fold(v: Vp, regs: Regs, l: LocalView, width: u64, entries: Seq<(u32, u128)>)
    requires
        v.regs == side_regs(regs, l),
        v.events == l.events,
        forall|e: Event| #[trigger] l.events.contains(e) ==> !(e.source is Pic),
        width as nat == maxphyaddr(v),
    ensures
        ({
            let n = entries.len();
            &&& (written(l, width, entries, n) is Some) == (apic_fold(v, entries, n) is Some)
            &&& written(l, width, entries, n) matches Some(m) ==> {
                let (w, act) = apic_fold(v, entries, n)->Some_0;
                &&& apic_written(v, w, act) == (Vp {
                    regs: side_regs(regs, m),
                    events: m.events,
                    activity: act,
                    ..v
                })
                &&& if sets_activity(entries) {
                    act == m.activity
                } else {
                    act == v.activity && m.activity == l.activity
                }
            }
        }),
{
    let n = entries.len();
    lemma_side_regs(regs, l);
    lemma_folds(v, l, width, entries, n);
    if let Some(m) = written(l, width, entries, n) {
        let (w, act) = apic_fold(v, entries, n)->Some_0;
        lemma_kept(regs, l, w, m);
        lemma_set_irr(l.events, w);
    }
}

/// GetVpRegisters reads register `n`, one that the APIC side holds, of a VP whose registers are
/// `regs` with APIC side `l`'s in place of the APIC's names (`spec::side_regs`), as hv-partition's
/// `apic_read` says: as the side reads it (`spec::read`), but the internal activity state, which
/// the VP's activity gives (`spec::activity_state`).
pub proof fn lemma_read_side(v: Vp, regs: Regs, l: LocalView, n: nat)
    requires
        v.regs == side_regs(regs, l),
        v.events == l.events,
        held(n),
    ensures
        apic_read(v, n) == if n == name::INTERNAL_ACTIVITY_STATE.0 {
            activity_state(v.activity)
        } else {
            read(l, n)
        },
{
    lemma_side_regs(regs, l);
    assert(stored(APIC_TPR) && stored(APIC_LVT_TIMER));
    let (tpr, timer) = (l.apic.ints.tpr, l.apic.lvt[1]);
    assert(tpr >> 4u8 == tpr / 16u8) by (bit_vector);
    lemma_timer_mode(timer);
    assert(((timer >> 17u32) & 3u32) as u64 == (timer as u64 >> 17u64) & 3u64) by (bit_vector);
    assert(lvt_entry(v.regs, 1) == timer);
}

} // verus!
