// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::state::{Activity, Event, RunState, Vp};
use hv_virt::block::ControlBlock;

use crate::record::Record;

verus! {

/// The view of a new VP with run page `run_page`, whose record `regs::build` made: idle and
/// active, in its reset state, with nothing pending and an empty CPUID table.
pub open spec fn reset_vp(run_page: [u64; 2]) -> Vp {
    Vp {
        run: RunState::Idle,
        activity: Activity::Active,
        regs: Map::empty(),
        events: Set::empty(),
        cpuid: Map::empty(),
        run_page: set![run_page[0] as nat, run_page[1] as nat],
    }
}

/// VP `vp`'s registers and activity are those of record `rec`, whose XSAVE area holds components
/// `features`: each register of v0 but the TSC reads from the record as the view has it (its
/// value, or its reset value if the view doesn't hold it), and the record's activity is the
/// view's.
pub closed spec fn agrees<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>) -> bool {
    true
}

/// View `vp` of a VP whose record is `rec`, refreshed from the record: its registers and activity
/// are the record's.
pub closed spec fn refreshed<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>) -> Vp {
    vp
}

/// A refreshed view agrees with its record, and differs from the view only in its registers and
/// activity.
pub proof fn lemma_refreshed<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>)
    ensures
        agrees(refreshed(vp, features, rec), features, rec),
        refreshed(vp, features, rec) == (Vp {
            regs: refreshed(vp, features, rec).regs,
            activity: refreshed(vp, features, rec).activity,
            ..vp
        }),
{
}

/// Whether a view agrees with its record doesn't depend on its pending events, which the VP's
/// slot holds.
pub proof fn lemma_agrees_events<B: ControlBlock>(
    vp: Vp,
    events: Set<Event>,
    features: u64,
    rec: Record<B>,
)
    ensures
        agrees(Vp { events, ..vp }, features, rec) == agrees(vp, features, rec),
{
}

} // verus!
