// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the register of a stage B VP's latched INIT and SIPI: it reads as a value that a
//! write takes (`lemma_read_valid`), and as it was written (`lemma_read_back`). So once a VMM
//! saves it, and writes it back to a VP that has the rest of the saved one's state, the VP's next
//! dispatch starts it as the saved VP's would have (`lemma_restored`).
use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::mode::init;

use super::*;
use crate::abi::apic::{apic_of, init_regs, kept, set_irr, written_vector};
use crate::hypercall::vp::{
    apply_latches, init_applied, own_regs, set_state, sipi_applied, tsc_register,
};
use crate::prim::{ROOT, RegId, Regs, VpRef};
use crate::state::{State, Vp};

verus! {

/// The register's value for an INIT and a SIPI is valid, and sets those two.
pub proof fn lemma_value(init: bool, sipi: Option<nat>)
    requires
        sipi matches Some(vector) ==> vector < 0x100,
    ensures
        valid(value_of(init, sipi)),
        sets_init(value_of(init, sipi)) == init,
        sets_sipi(value_of(init, sipi)) == sipi,
{
}

/// The latches that events `events` hold, as `read` gives them: the register reads as a value that
/// a write takes, which sets the INIT if one is latched, and the SIPI, with its vector, if one is.
pub proof fn lemma_read_valid(events: Set<Event>)
    ensures
        valid(read(events)),
        sets_init(read(events)) == exists|e: Event| #[trigger] events.contains(e) && is_init(e),
        sets_sipi(read(events)) == if exists|e: Event| #[trigger] events.contains(e) && is_sipi(e) {
            Some(sipi_vector(events))
        } else {
            None
        },
{
    reveal(read);
    let init = exists|e: Event| #[trigger] events.contains(e) && is_init(e);
    if exists|e: Event| #[trigger] events.contains(e) && is_sipi(e) {
        lemma_value(init, Some(sipi_vector(events)));
    } else {
        lemma_value(init, None);
    }
}

/// The register reads as a set call of `regs` wrote it, if it wrote a valid value, and as before if
/// the call doesn't name it.
pub proof fn lemma_read_back(events: Set<Event>, regs: Regs)
    requires
        regs.contains_key(reg(name::LATCHED_INIT_SIPI)) ==> valid(
            regs[reg(name::LATCHED_INIT_SIPI)],
        ),
    ensures
        read(write(events, regs)) == if regs.contains_key(reg(name::LATCHED_INIT_SIPI)) {
            regs[reg(name::LATCHED_INIT_SIPI)]
        } else {
            read(events)
        },
{
    reveal(write);
    if regs.contains_key(reg(name::LATCHED_INIT_SIPI)) {
        let (after, value) = (write(events, regs), regs[reg(name::LATCHED_INIT_SIPI)]);
        lemma_read_valid(after);
        if sets_init(value) {
            assert(after.contains(Event { source: IrqSource::Vmm, vector: INIT_SIGNAL }));
        }
        if let Some(vector) = sets_sipi(value) {
            let sipi = Event { source: IrqSource::Vmm, vector: SIPI_SIGNAL + vector };
            assert(after.contains(sipi) && is_sipi(sipi));
        }
    }
}

/// A set call's registers `a` and `b` that write the same latches, or both none, leave the same
/// events.
pub proof fn lemma_same_write(events: Set<Event>, a: Regs, b: Regs)
    requires
        a.contains_key(reg(name::LATCHED_INIT_SIPI)) == b.contains_key(
            reg(name::LATCHED_INIT_SIPI),
        ),
        b.contains_key(reg(name::LATCHED_INIT_SIPI)) ==> a[reg(name::LATCHED_INIT_SIPI)] == b[reg(
            name::LATCHED_INIT_SIPI,
        )],
    ensures
        write(events, a) == write(events, b),
{
    reveal(write);
}

/// Pending events `events` hold latches as a VP does: one SIPI at most, since `env::latch` keeps
/// the first, and none from the PIC, whose event is an external interrupt (`invariant::inv_pic`).
pub open spec fn latches_wf(events: Set<Event>) -> bool {
    &&& forall|e: Event, f: Event|
        #![trigger events.contains(e), events.contains(f)]
        events.contains(e) && events.contains(f) && is_sipi(e) && is_sipi(f) ==> e == f
    &&& forall|e: Event| #[trigger]
        events.contains(e) && (is_init(e) || is_sipi(e)) ==> !(e.source is Pic)
}

/// Events `after` that have the SIPI of `events`, and no other, have one latched exactly if
/// `events` do, with the same vector.
proof fn lemma_same_sipi(events: Set<Event>, after: Set<Event>)
    requires
        latches_wf(events),
        forall|e: Event| is_sipi(e) ==> #[trigger] after.contains(e) == events.contains(e),
    ensures
        (exists|e: Event| #[trigger] after.contains(e) && is_sipi(e)) == exists|e: Event|
         #[trigger]
            events.contains(e) && is_sipi(e),
        (exists|e: Event| #[trigger] events.contains(e) && is_sipi(e)) ==> sipi_vector(after)
            == sipi_vector(events),
{
    if exists|e: Event| #[trigger] events.contains(e) && is_sipi(e) {
        let e = choose|e: Event| #[trigger] events.contains(e) && is_sipi(e);
        assert(after.contains(e));
        let f = choose|e: Event| #[trigger] after.contains(e) && is_sipi(e);
        assert(events.contains(f));
    }
}

/// A snapshot keeps the latches. Say that VP `v` of `t` has the registers and the other events of
/// `v` in `s`, as once the VMM restored them, but no latch, since the write of the `APIC` state
/// cleared both. A call then writes `regs`: what the latches' register read in `s`, and, unless an
/// earlier call did, `v`'s activity in `s`, which goes first in the call (docs/abi.md, "Stage B").
/// The next dispatch gives `v` the state that it gives `v` in `s`
/// (`hypercall::vp::apply_latches`).
pub proof fn lemma_restored(s: State, t: State, v: VpRef, regs: Regs, offset: int)
    requires
        v.partition != ROOT,
        s.partitions[v.partition].apic,
        t.partitions[v.partition].apic,
        t.has_vp(v),
        latches_wf(s.vp(v).events),
        t.vp(v) == (Vp {
            events: s.vp(v).events.filter(|e: Event| !(is_init(e) || is_sipi(e))),
            activity: t.vp(v).activity,
            ..s.vp(v)
        }),
        regs.contains_key(reg(name::LATCHED_INIT_SIPI)),
        regs[reg(name::LATCHED_INIT_SIPI)] == read(s.vp(v).events),
        forall|id: RegId| #[trigger]
            regs.contains_key(id) ==> id == reg(name::LATCHED_INIT_SIPI) || id == reg(
                name::INTERNAL_ACTIVITY_STATE,
            ),
    ensures
        ({
            let restored = set_state(t, v, regs, s.vp(v).activity, offset);
            apply_latches(restored, v).vp(v) == apply_latches(s, v).vp(v)
        }),
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

    let restored = set_state(t, v, regs, s.vp(v).activity, offset);
    let (was, events) = (s.vp(v).events, write(t.vp(v).events, regs));
    // The call writes the latches and the activity, and nothing else.
    reveal(tsc_register);
    assert(kept(regs) =~= Map::empty());
    assert(s.vp(v).regs.union_prefer_right(own_regs(kept(regs)).remove(tsc_register())) =~= s.vp(
        v,
    ).regs);
    assert forall|n: nat| !#[trigger] written_vector(regs, n) by {}
    assert(set_irr(events, regs) =~= events);
    assert(restored.vp(v) == (Vp { events, ..s.vp(v) }));
    // They're the ones that `v` has in `s`, but for where they came from.
    lemma_read_valid(was);
    lemma_read_valid(events);
    lemma_read_back(t.vp(v).events, regs);
    reveal(write);
    assert(latches_wf(events));
    // Both VPs take the same INIT, which reads none of their events, and then the same SIPI.
    reveal(init_applied);
    reveal(sipi_applied);
    let (a, b) = (init_applied(s, v), init_applied(restored, v));
    assert(init(apic_of(s.vp(v))) == init(apic_of(restored.vp(v))));
    assert(init_regs(s.vp(v)) == init_regs(restored.vp(v)));
    assert(a.regs == b.regs && a.activity == b.activity);
    lemma_same_sipi(was, a.events);
    lemma_same_sipi(events, b.events);
    assert(sipi_applied(a).events =~= sipi_applied(b).events);
}

} // verus!
