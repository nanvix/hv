// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's PIC event, as hv-spec's model holds it (`Record::view_b`). The PIC's vector that
//! hv keeps for the VP stands for the model's one PIC event, if any, and the model meets the clause
//! of hv-spec's invariant for the VP's PIC events (`invariant::inv_pic`), whatever that vector is
//! (`lemma_pic_b`). Two things stay the composition's (docs/composition.md), since the VP port's
//! views hold no PIC event: that an idle VP's vector is the one that its last dispatch left in the
//! run page (`child::Host::ended`), not the page's current one, which the VMM may rewrite; and that
//! hv's states meet the whole invariant (`env::runs_settle`).

use vstd::prelude::*;

use hv_spec::state::{Event, IrqSource, pic_one};
use hv_virt::block::ControlBlock;
use hv_virt::event::spec::pic_vector;

use super::lemma_events_b;
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::record::Record;

verus! {

/// The model of a stage B VP (`Record::view_b`) with a tied APIC side `l`, whose pending events
/// hold no PIC event, and the PIC's vector `pic` that hv keeps for the VP, which DispatchVp takes
/// from 16 on (`dispatch::take_injection`), holds one PIC event at most, with an external
/// interrupt's vector, as hv-spec's invariant has it (`state::pic_one`, which `invariant::inv_pic`
/// requires of every VP): the one that `pic` stands for, whose vector hv-virt reads back as `pic`
/// (`pic_vector`).
pub proof fn lemma_pic_b<B: ControlBlock>(rec: Record<B>, l: LocalView, pic: Option<u8>)
    requires
        tied_view(l),
        pic matches Some(v) ==> 16 <= v,
    ensures
        pic_one(rec.view_b(l, pic).events),
        pic_vector(rec.view_b(l, pic).events) == pic,
{
    let events = rec.view_b(l, pic).events;
    lemma_events_b(l, pic, events);
    if let Some(p) = pic {
        let e = Event { source: IrqSource::Pic, vector: p as nat };
        assert(events.contains(e));
        let f = choose|f: Event| #[trigger] events.contains(f) && f.source is Pic;
        assert(f.vector as u8 == p && f.vector < 256);
    }
}

} // verus!
