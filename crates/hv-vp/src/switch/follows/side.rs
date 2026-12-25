// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a state of hv-spec's has of a stage B VP's APIC side (`super::spec::sided`), as `switch`'s
//! lemmas on the VP's model take it (`switch::stage_b::side::models`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{
    APIC_CLOCK_RATE, APIC_IRR0, apic_of, base, clock_rate, count, count_name, deadline, stored,
    value_of, vlapic_events, vlapic_names, with_count,
};
use hv_spec::abi::reg;
use hv_spec::prim::{Regs, VpRef};
use hv_spec::state::{State, Vp};
use hv_virt::block::ControlBlock;

use super::spec::{holds, sided};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::apic::regs::fold::lemma_side_regs;
use crate::apic::regs::spec::{holds_side, side_name, side_regs};
use crate::apic::state::model::{lemma_apic_of, lemma_holds_reads, vlapic_wf};
use crate::record::Record;
use crate::switch::stage_b::early::lemma_split;
use crate::switch::stage_b::side::models;
use crate::vps::regs::spec::{held, names};

verus! {

/// Registers `regs` that hold none of the IRR's words, with APIC side `l`'s in place of the vLAPIC's
/// (`side_regs`), hold `l`'s there, whatever `regs` holds, and `regs` outside of them.
proof fn lemma_written_over(regs: Regs, l: LocalView)
    requires
        forall|n: nat| #[trigger] regs.contains_key(n) ==> !(APIC_IRR0 <= n < APIC_IRR0 + 8),
    ensures
        side_regs(regs, l).restrict(vlapic_names()) == side_regs(Map::empty(), l).restrict(
            vlapic_names(),
        ),
        side_regs(regs, l).remove_keys(vlapic_names()) == regs.remove_keys(vlapic_names()),
{
    broadcast use vstd::set_lib::range_set_properties;

    let n = vlapic_names();
    assert(side_regs(regs, l).restrict(n) =~= side_regs(Map::empty(), l).restrict(n));
    assert(side_regs(regs, l).remove_keys(n) =~= regs.remove_keys(n));
}

/// `lemma_written_over` for the registers that a record holds: none of them is one of the IRR's.
pub(in crate::switch) proof fn lemma_held_over<B: ControlBlock>(rec: Record<B>, l: LocalView)
    ensures
        ({
            let regs = held(rec, rec.limits.features);
            &&& side_regs(regs, l).restrict(vlapic_names()) == side_regs(Map::empty(), l).restrict(
                vlapic_names(),
            )
            &&& side_regs(regs, l).remove_keys(vlapic_names()) == regs.remove_keys(vlapic_names())
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let regs = held(rec, rec.limits.features);
    assert forall|n: nat| #[trigger] regs.contains_key(n) implies !(APIC_IRR0 <= n < APIC_IRR0
        + 8) by {
        assert(names().contains(n));
    }
    lemma_written_over(regs, l);
}

/// A state holds a stage B VP as its record does (`holds`), with the APIC side `l` and the PIC's vector
/// `pic` (`sided`): so the model holds it with them (`models`).
pub(super) proof fn lemma_models<B: ControlBlock>(
    s: State,
    v: VpRef,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        rec.apic,
        holds(s, v, rec),
        sided(s.vp(v), l, pic),
    ensures
        models(s.vp(v), rec, l, pic),
{
    let regs = held(rec, rec.limits.features);
    lemma_held_over(rec, l);
    lemma_split(s.vp(v).regs, side_regs(regs, l));
}

/// The converse of `lemma_models`, for a tied side, and a vector from 16.
pub(super) proof fn lemma_modeled<B: ControlBlock>(
    s: State,
    v: VpRef,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
)
    requires
        rec.apic,
        models(s.vp(v), rec, l, pic),
        tied_view(l),
        pic matches Some(v) ==> 16 <= v,
    ensures
        holds(s, v, rec),
        sided(s.vp(v), l, pic),
{
    lemma_held_over(rec, l);
}

/// hv-spec reads a VP's vLAPIC from the VP as the VP's APIC side has it (`side::lemma_apic_of_b`),
/// whatever its other registers.
pub(super) proof fn lemma_reads(x: Vp, l: LocalView, pic: Option<u8>)
    requires
        sided(x, l, pic),
        vlapic_wf(l.apic),
    ensures
        apic_of(x) == l.apic,
        base(x.regs) == l.base,
        deadline(x.regs) == l.deadline,
        count(x.regs) == l.count,
        clock_rate(x.regs) == l.rate as nat,
{
    broadcast use vstd::set_lib::range_set_properties;

    let (empty, n) = (side_regs(Map::empty(), l), vlapic_names());
    lemma_side_regs(Map::empty(), l);
    assert forall|id: nat| #[trigger] n.contains(id) implies x.regs.contains_key(id)
        == empty.contains_key(id) && (empty.contains_key(id) ==> x.regs[id] == empty[id]) by {
        assert(x.regs.restrict(n).contains_key(id) == empty.restrict(n).contains_key(id));
        if empty.contains_key(id) {
            assert(x.regs.restrict(n)[id] == empty.restrict(n)[id]);
        }
    }
    assert forall|id: nat| #[trigger] side_name(id) implies n.contains(id) by {}
    assert forall|id: nat| #[trigger] stored(id) implies x.regs.contains_key(id) && x.regs[id]
        == value_of(l.apic, false, id) by {
        assert(side_name(id));
    }
    assert forall|id: nat| #[trigger] count_name(id) implies x.regs.contains_key(id) && x.regs[id]
        == with_count(x.regs, l.count)[id] by {
        assert(side_name(id));
        assert(empty[id] == with_count(empty, l.count)[id]);
    }
    assert(side_name(reg(name::APIC_BASE)) && side_name(reg(name::INITIAL_APIC_ID)) && side_name(
        reg(name::TSC_DEADLINE),
    ) && side_name(APIC_CLOCK_RATE));
    assert(holds_side(x.regs, l));
    lemma_holds_reads(x.regs, l);
    assert(vlapic_events(x.events) =~= vlapic_events(l.events));
    lemma_apic_of(x, l);
}

} // verus!
