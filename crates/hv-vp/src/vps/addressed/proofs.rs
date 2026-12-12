// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_partition::ports::spec::stage_b;
use hv_spec::abi::apic::vlapic_names;
use hv_spec::abi::reg_value;
use hv_spec::prim::RegId;
use hv_spec::state::{Event, Vp};
use vstd::prelude::*;

use crate::apic::history::LocalView;
use crate::apic::regs::fold::{lemma_side_class, lemma_side_regs};
use crate::apic::regs::spec::{cached, side_name, tpr_class};
use crate::apic::{from_child, lemma_sourced_events, sourced};
use crate::directory::slot::addressed::spec::at;

verus! {

/// The port view has no run-page PIC event. Overlaying the held APIC therefore takes precisely
/// its marked events, without changing record-owned register values or claiming a new activity.
pub(super) proof fn lemma_view(v: Vp, side: LocalView, p: nat)
    requires
        forall|e: Event| #[trigger] v.events.contains(e) ==> from_child(e, p),
        sourced(side.events, p),
    ensures
        ({
            let x = at(v, side);
            &&& stage_b(x)
            &&& x.events == side.events
            &&& forall|e: Event| #[trigger] x.events.contains(e) ==> from_child(e, p)
            &&& reg_value(x.regs, name::TSC_DEADLINE.0 as nat) == cached(side).0 as int
            &&& tpr_class(x.regs) == cached(side).1 as int
            &&& x.regs.remove_keys(vlapic_names()) == v.regs.remove_keys(vlapic_names())
            &&& forall|id: RegId|
                #![trigger x.regs.contains_key(id)]
                #![trigger v.regs.contains_key(id)]
                !side_name(id) ==> x.regs.contains_key(id) == v.regs.contains_key(id) && (
                v.regs.contains_key(id) ==> x.regs[id] == v.regs[id])
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    lemma_side_regs(v.regs, side);
    lemma_side_class(v.regs, side);
    lemma_sourced_events(side.events, p);
    assert(v.events.filter(|e: Event| e.source is Pic) =~= Set::<Event>::empty());
    assert(at(v, side).events =~= side.events);
    assert(at(v, side).regs.remove_keys(vlapic_names()) =~= v.regs.remove_keys(vlapic_names()));
}

} // verus!
