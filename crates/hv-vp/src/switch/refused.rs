// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A VP's run that returns the CPU to the root because hv's checks refused the entry that it planned
//! (`child::steps::refused`) is hv-spec's `exit::to_root` for `Exit::EntryRefused` (T7, #3031): the
//! root reads `EXIT`, with an `INVALID_VP_REGISTER_VALUE` message for the VMM, and the VP stays as hv
//! left it. The record that the run returns holds it: its view in stage A (`lemma_refused_a`), and in
//! stage B its model with the APIC side and the run page's PIC vector (`lemma_refused_b`).
//!
//! hv-spec has that exit only where hv may refuse the VP (`exit::refusable`). What the run's contract
//! says of its checks gives it (`child::turned_away`, `lemma_refusable`):
//! - The VP has a delivery to redo, the one that the entry was to make or held back, which is hv-spec's
//!   pending interruption. Of the checks, the contract says nothing then: that they refused the entry is
//!   the run's code.
//! - Or it has none. Then the checks refused the guest's state, which the record's view gives back
//!   (`record::proofs::lemma_state_of`), and the platform can't enter the VP in it: every state that it
//!   can enter is one that hv's checks admit (`admits`). That's so for the enterable set that the
//!   refinement gives the platform (`lemma_admits`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::vlapic_names;
use hv_spec::exit::{Exit, ExitInfo as Report, exit, refusable, to_root};
use hv_spec::prim::{CpuId, ROOT, Regs, VpRef};
use hv_spec::state::{Activity, Event, RunState, State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::processor::Processor;

use super::halt::lemma_redo_fields;
use super::stage_b::side::models;
use super::stage_b::valid::{apart, lemma_same, lemma_state_apart};
use super::view::lemma_held;
use crate::apic::history::LocalView;
use crate::child::steps::{Point, refused};
use crate::child::turned_away;
use crate::exits::MsrRules;
use crate::record::Record;
use crate::record::proofs::lemma_state_of;
use crate::record::spec::{admitted, enterable, state_of};

verus! {

/// Every state in which a platform can enter a child's VP, `enterable` (hv-spec's
/// `Platform::enterable`), gives a guest state that hv's checks before an entry admit on CPUs whose
/// entry capabilities are `caps` (`record::spec::admitted`).
pub open spec fn admits<P: Processor>(
    caps: P::EntryCaps,
    enterable: ISet<(Regs, Activity)>,
) -> bool {
    forall|p: (Regs, Activity)| #[trigger]
        enterable.contains(p) ==> admitted::<P>(caps).contains(
            state_of(p.0, p.1, P::Block::spec_fixed()),
        )
}

/// The enterable set that the refinement gives the platform (`record::spec::enterable`) has only
/// states that hv's checks admit on CPUs with the same entry capabilities.
pub proof fn lemma_admits<P: Processor>(caps: P::EntryCaps, rules: MsrRules)
    ensures
        admits::<P>(caps, enterable::<P>(caps, rules)),
{
}

/// hv-spec lets hv refuse VP `v` of state `s` where the run's checks refused its entry from point
/// `from` to point `to`, on a CPU whose entry capabilities are `caps`: the VP has the registers that
/// the view of `to`'s record has, but for a vLAPIC's, and is active, as the record's VP is.
pub proof fn lemma_refusable<P: Processor>(
    s: State,
    v: VpRef,
    caps: P::EntryCaps,
    from: Point<P::Block>,
    to: Point<P::Block>,
    events: Set<Event>,
)
    requires
        refused(from, to),
        turned_away::<P>(caps, to.rec),
        admits::<P>(caps, s.platform.enterable),
        apart(s.vp(v).regs, to.rec.view(events).regs),
        s.vp(v).activity is Active,
    ensures
        refusable(s, v),
{
    reveal(refusable);
    let (vp, view, pending) = (s.vp(v), to.rec.view(events), name::PENDING_INTERRUPTION.0 as nat);
    lemma_state_of(to.rec, events);
    lemma_state_apart(vp.regs, view.regs, Activity::Active, P::Block::spec_fixed());
    lemma_same(vp.regs, view.regs, pending);
    lemma_held(to.rec, events, pending);
    lemma_redo_fields(to.rec.redo);
    assert(view.activity is Active);
}

/// hv's return where its checks refused a stage A VP's entry, with record `rec`, from a state `s` whose
/// VP on CPU `cpu` the model holds as the record's view, whatever its run state and window request, and
/// which hv may refuse there (`lemma_refusable`), is hv-spec's `Exit::EntryRefused`, with any report
/// `m`: it leaves the VP as the record's view. The planned entry's injection is in the VP's registers
/// already, by the plan's own step (`super::unplanned::lemma_late_a`).
pub proof fn lemma_refused_a<B: ControlBlock>(s: State, cpu: CpuId, rec: Record<B>, m: Report)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        refusable(s, s.running(cpu)),
        ({
            let vp = s.vp(s.running(cpu));
            vp == Vp { run: vp.run, window: vp.window, ..rec.view(vp.events) }
        }),
    ensures
        ({
            let (v, t) = (s.running(cpu), to_root(s, cpu, Exit::EntryRefused, m));
            &&& exit(s, t, cpu, Exit::EntryRefused, m)
            &&& t.vp(v) == rec.view(s.vp(v).events)
        }),
{
    let (v, t) = (s.running(cpu), to_root(s, cpu, Exit::EntryRefused, m));
    assert(t.vp(v) == Vp { run: RunState::Idle, window: false, ..s.vp(v) });
}

/// `lemma_refused_a` for a stage B VP, which the model holds with APIC side `l` and the run page's PIC
/// vector `pic` (`stage_b::side::models`): hv-spec's `Exit::EntryRefused` leaves it as the record's
/// model with that side and vector (`Record::view_b`).
pub proof fn lemma_refused_b<B: ControlBlock>(
    s: State,
    cpu: CpuId,
    rec: Record<B>,
    l: LocalView,
    pic: Option<u8>,
    m: Report,
)
    requires
        s.cpus.contains_key(cpu),
        s.running(cpu).partition != ROOT,
        refusable(s, s.running(cpu)),
        models(s.vp(s.running(cpu)), rec, l, pic),
    ensures
        ({
            let (v, t) = (s.running(cpu), to_root(s, cpu, Exit::EntryRefused, m));
            &&& exit(s, t, cpu, Exit::EntryRefused, m)
            &&& t.vp(v) == rec.view_b(l, pic)
        }),
{
    let (v, t) = (s.running(cpu), to_root(s, cpu, Exit::EntryRefused, m));
    assert(t.vp(v) == Vp { run: RunState::Idle, window: false, ..s.vp(v) });
}

/// `lemma_refusable` for a stage B VP that the model holds with an active APIC side (`models`).
pub proof fn lemma_refusable_b<P: Processor>(
    s: State,
    v: VpRef,
    caps: P::EntryCaps,
    from: Point<P::Block>,
    to: Point<P::Block>,
    l: LocalView,
)
    requires
        refused(from, to),
        turned_away::<P>(caps, to.rec),
        admits::<P>(caps, s.platform.enterable),
        models(s.vp(v), to.rec, l, to.left),
        l.activity is Active,
    ensures
        refusable(s, v),
{
    let view = to.rec.view(l.events);
    assert(s.vp(v).regs.remove_keys(vlapic_names()) =~= view.regs.remove_keys(vlapic_names()));
    lemma_refusable::<P>(s, v, caps, from, to, l.events);
}

} // verus!
