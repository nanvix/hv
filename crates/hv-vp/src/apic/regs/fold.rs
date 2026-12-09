// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SetVpRegisters' entries on a stage B VP's APIC side, in hv-spec's terms: what the side's writes
//! (`spec::entry`) keep between the side and hv-spec's stage B fold of the same entries on the VP
//! (`folds`, over hv-spec's `decode::vp::apic_entry`), one entry at a time. An entry for
//! IA32_APIC_BASE takes the same values in both, and changes the APIC alike (`lemma_base`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::mode::init;
use hv_hwspec::lapic::timer::{deadline_after, timer_mode};
use hv_hwspec::msr::{apic_base_write_faults, apic_mode};
use hv_spec::abi::apic::{
    APIC_BLOB, APIC_ICR, APIC_IRR0, APIC_LDR, APIC_LVT_TIMER, apic_names, apic_of, base,
    base_effect, folded_name, irr_word, mode, nmi_pending, regs_of, stored, to_x2apic, value_of,
    word,
};
use hv_spec::abi::decode::vp::apic_entry;
use hv_spec::abi::{U64_RANGE, reg};
use hv_spec::exit::maxphyaddr;
use hv_spec::prim::{RegId, Regs};
use hv_spec::state::{Activity, Event, Vp};

use super::proofs::lemma_reset_events;
use super::spec::{entry, holds_side, reset_events};
use crate::apic::history::LocalView;

verus! {

/// What SetVpRegisters' entries keep between APIC side `m`, which the side's writes left of side
/// `l`, and hv-spec's fold of the same entries on VP `v`, whose registers hold `l`'s and whose
/// events are `l`'s, which wrote `w` and left the activity `act`:
/// - the VP's registers with `w` hold `m`'s (`spec::holds_side`), and `w` names only registers
///   that the fold writes (hv-spec's `abi::apic::folded_name`), never `APIC_BLOB`;
/// - once a change of IA32_APIC_BASE reset the APIC, `w` holds the IRR's eight words, clear but
///   for `l`'s pending NMI, and `m`'s events are those that the reset left (`spec::reset_events`).
///   Before, `w` holds none of them, and `m`'s events are `l`'s;
/// - once `w` writes the internal activity state, `act` is `m`'s activity. Before, `act` is
///   `v`'s, and `m`'s activity is `l`'s.
pub open spec fn folds(v: Vp, l: LocalView, w: Regs, act: Activity, m: LocalView) -> bool {
    &&& holds_side(v.regs.union_prefer_right(w), m)
    &&& names_folded(w)
    &&& irr_folded(l, w, m)
    &&& activity_folded(v, l, w, act, m)
}

/// The fold's writes `w` name only registers that it writes (hv-spec's `abi::apic::folded_name`),
/// never `APIC_BLOB` (`folds`).
pub open spec fn names_folded(w: Regs) -> bool {
    forall|id: RegId| #[trigger] w.contains_key(id) ==> folded_name(id) && id != APIC_BLOB
}

/// The IRR's words in the fold's writes `w`, and side `m`'s events, from side `l`'s (`folds`).
pub open spec fn irr_folded(l: LocalView, w: Regs, m: LocalView) -> bool {
    if w.contains_key(APIC_IRR0) {
        irr_reset(w, nmi_pending(l.events)) && m.events == reset_events(l.events)
    } else {
        &&& forall|id: RegId| #[trigger] w.contains_key(id) ==> !irr_word(id)
        &&& m.events == l.events
    }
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
proof fn lemma_word_clear(s: Seq<bool>, n: nat, k: nat)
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
/// and of side `m2`, with `m`'s events and, unless `id` is the internal activity state, its
/// activity: so `folds` holds of them once `holds_side` does.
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
        id != APIC_BLOB,
        !irr_word(id),
        m2.events == m.events,
        if id == reg(name::INTERNAL_ACTIVITY_STATE) {
            activity == m2.activity
        } else {
            activity == act && m2.activity == m.activity
        },
        holds_side(v.regs.union_prefer_right(w.insert(id, value)), m2),
    ensures
        folds(v, l, w.insert(id, value), activity, m2),
{
    let w2 = w.insert(id, value);
    assert(w2.contains_key(APIC_IRR0) == w.contains_key(APIC_IRR0));
    if w.contains_key(APIC_IRR0) {
        lemma_irr_kept(w, w2, nmi_pending(l.events));
        assert(irr_folded(l, w2, m2));
    } else {
        assert forall|k: RegId| #[trigger] w2.contains_key(k) implies !irr_word(k) by {
            if k != id {
                assert(w.contains_key(k));
            }
        }
        assert(irr_folded(l, w2, m2));
    }
    assert forall|k: RegId| #[trigger] w2.contains_key(k) implies folded_name(k) && k
        != APIC_BLOB by {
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
    assert forall|id: RegId| #[trigger] w2.contains_key(id) implies folded_name(id) && id
        != APIC_BLOB && (w.contains_key(id) || id == APIC_LDR || id == APIC_ICR || id == reg(
        name::APIC_BASE,
    )) by {}
    assert(names_folded(w2));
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
/// both take the registers that an INIT leaves, and the events but the IRR's, with the pending NMI
/// as the VMM's.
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
    assert forall|id: RegId| #[trigger] w2.contains_key(id) implies folded_name(id) && id
        != APIC_BLOB by {
        lemma_apic_names(id);
    }
    lemma_reset_twice(l.events);
    assert(m2.events == reset_events(l.events));
    assert(w2.contains_key(ias) == w.contains_key(ias));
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

} // verus!
