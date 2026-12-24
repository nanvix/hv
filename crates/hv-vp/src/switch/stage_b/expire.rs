// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's timer expiry, the first write of a hold that found the timer due, is hv-spec's
//! `Step::Expire` on the VP's model (`Record::view_b`): from a state whose VP the model holds with
//! the APIC side that the hold found (`super::side::models`), the step takes the side's
//! vLAPIC, deadline and count from the expiry, and leaves the VP as the model holds it with the
//! side that the expiry left, hv-spec's `exit::expired` of it (`lemma_expire_b`). The plan's hold
//! (`apic::plan::plan_take`), the halt decision's (`apic::halt::spec::holds`) and the dispatch's
//! latch hold (`dispatch::latch::spec::expiry`, which its refusal's T5 hook carries) expire the
//! timer as `apic::plan::spec::expires` says, from a side whose vLAPIC is as hv-vlapic's always is
//! (`apic::plan::spec::vlapic_regs_wf`), so this one lemma maps each of their expiries.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::timer::{Count, count_expire_allows, due, expire_allows};
use hv_spec::abi::apic::{apic_names, apic_of, count, deadline, irr, timer_clock, vlapic_events};
use hv_spec::abi::reg;
use hv_spec::exit::{expire, expired, timer_expires, written_events};
use hv_spec::prim::{ROOT, VpRef};
use hv_spec::state::{Event, IrqSource, State, Vp};
use hv_virt::block::ControlBlock;

use super::side::{lemma_apic_of_b, models};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::{expires, tied_view};
use crate::apic::state::model::vlapic_wf;
use crate::apic::timer::Now;
use crate::apic::timer::spec::{clock_of, ends};
use crate::record::Record;

verus! {

/// The pending events that an expiry's write leaves (hv-spec's `exit::written_events`) keep the
/// PIC's event `p`, apart from the vLAPIC's: the run page's vector, as the model has it, is no
/// vector of the IRR's.
proof fn lemma_written_pic(events: Set<Event>, p: Event, a: Apic, v: VpRef)
    requires
        p.source is Pic,
    ensures
        written_events(events.insert(p), a, v) == written_events(events, a, v).insert(p),
{
    assert(vlapic_events(events.insert(p)) =~= vlapic_events(events));
    assert(irr(events.insert(p)) =~= irr(events));
    assert(written_events(events.insert(p), a, v) =~= written_events(events, a, v).insert(p));
}

/// hv-spec's `exit::expired` of the model of a stage B VP with APIC side `start`, as the expiry of
/// its timer at `now` takes the side to `after` (`expires`), is the model with `after`: the expiry
/// writes the vLAPIC's registers, the deadline and the count over the side's, at the side's
/// IA32_APIC_BASE, and pends the IRR's new vectors from the VP itself, with the PIC's event apart.
proof fn lemma_expired_b<B: ControlBlock>(
    x: Vp,
    v: VpRef,
    rec: Record<B>,
    start: LocalView,
    after: LocalView,
    pic: Option<u8>,
    now: Now,
)
    requires
        models(x, rec, start, pic),
        tied_view(start),
        vlapic_wf(start.apic),
        expires(start, v, now, after),
    ensures
        models(expired(x, v, after.apic, after.deadline, after.count), rec, after, pic),
{
    broadcast use vstd::set_lib::range_set_properties;

    let m = rec.view_b(after, pic);
    let y = expired(x, v, after.apic, after.deadline, after.count);
    lemma_apic_of_b(rec, start, pic);
    assert(!apic_names().contains(reg(name::APIC_BASE)));
    assert(!apic_names().contains(reg(name::TSC_DEADLINE)));
    assert(!apic_names().contains(reg(name::INITIAL_APIC_ID)));
    assert(y.regs =~= m.regs);
    if let Some(p) = pic {
        lemma_written_pic(
            start.events,
            Event { source: IrqSource::Pic, vector: p as nat },
            after.apic,
            v,
        );
    }
    assert(y.events =~= m.events);
}

/// The timer of `x` may expire (hv-spec's `exit::timer_expires`) as its deadline passed by TSC `tsc`.
proof fn lemma_deadline_expires(x: Vp, mid: Apic, after: u64, left: Count, tsc: u64)
    requires
        due(apic_of(x), deadline(x.regs), tsc),
        expire_allows(apic_of(x), deadline(x.regs), mid, after),
        left == count(x.regs),
    ensures
        timer_expires(x, mid, after, left),
{
    let (a, d) = (apic_of(x), deadline(x.regs));
    assert(due(a, d, tsc));
    assert(exists|tsc: u64| #[trigger] due(a, d, tsc));
}

/// The timer of `x` may expire (hv-spec's `exit::timer_expires`) as its count ended by TSC `tsc`.
proof fn lemma_count_expires(x: Vp, mid: Apic, after: u64, left: Count, tsc: u64)
    requires
        count_expire_allows(apic_of(x), count(x.regs), timer_clock(x.regs, tsc as nat), mid, left),
        after == deadline(x.regs),
    ensures
        timer_expires(x, mid, after, left),
{
}

/// Where a stage B VP's hold found its APIC side `start` with the timer due at `now`, and the
/// expiry left the side `after` (`expires`), hv-spec's `Step::Expire` of VP `v` with `after`'s
/// vLAPIC, deadline and count takes any state `s` whose VP `v` the model holds with `start`
/// (`models`) to the state whose VP the model holds with `after`: hv-spec's `exit::expired` of the
/// first.
pub proof fn lemma_expire_b<B: ControlBlock>(
    s: State,
    v: VpRef,
    rec: Record<B>,
    start: LocalView,
    after: LocalView,
    pic: Option<u8>,
    now: Now,
)
    requires
        s.has_vp(v),
        v.partition != ROOT,
        s.partitions[v.partition].apic,
        models(s.vp(v), rec, start, pic),
        tied_view(start),
        vlapic_wf(start.apic),
        expires(start, v, now, after),
    ensures
        models(expired(s.vp(v), v, after.apic, after.deadline, after.count), rec, after, pic),
        expire(
            s,
            s.with_vp(v, expired(s.vp(v), v, after.apic, after.deadline, after.count)),
            v,
            after.apic,
            after.deadline,
            after.count,
        ),
{
    let x = s.vp(v);
    lemma_apic_of_b(rec, start, pic);
    assert(apic_of(x) == start.apic && deadline(x.regs) == start.deadline);
    assert(count(x.regs) == start.count);
    assert(timer_clock(x.regs, now.tsc as nat) == clock_of(start.rate, now.tsc));
    let mid = choose|mid: Apic| #[trigger]
        ends(start, now, mid, after) && error_allows(start.apic.ints.errors, mid, after.apic);
    if due(start.apic, start.deadline, now.guest()) && expire_allows(
        start.apic,
        start.deadline,
        mid,
        after.deadline,
    ) && after.count == start.count {
        lemma_deadline_expires(x, mid, after.deadline, after.count, now.guest());
    } else {
        lemma_count_expires(x, mid, after.deadline, after.count, now.tsc);
    }
    lemma_expired_b(x, v, rec, start, after, pic, now);
}

} // verus!
