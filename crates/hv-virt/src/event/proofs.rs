// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::lapic::proofs::lemma_highest;
use hv_spec::abi::apic::{irr, lapic_of, nmi_pending, vlapic_events};
use hv_spec::exit as model;
use hv_spec::invariant::inv;
use hv_spec::prim::{CpuId, VpRef};
use hv_spec::state::{Event, IrqSource, State, pic_lone, pic_one};

use super::spec::*;
use super::*;

verus! {

/// What `plan` injects fresh is hv-spec's injection of a pending event: if a pending NMI and a
/// pending interrupt stand for pending hv-spec events, and hv-spec's `exit::can_take` agrees with
/// `state` on them (a fact of the register refinement, which defines it), the planned injection
/// delivers one of them, and injecting it is hv-spec's `exit::inject` step. With `first_pending`,
/// which relates hv's view to every event that waits, no event that the VP can take outranks the
/// injected one in hv-abi's order (an NMI first, then the highest vector). The VP's partition is
/// stage A's, whose VMM keeps the APIC, so hv-spec's `delivers` lets every event through. A debug
/// exception that the entry delivers first (`debug`), the processor's trap of the VP's last
/// instruction, goes ahead of them all: hv then injects nothing fresh, and every event stays
/// pending.
pub proof fn lemma_plan_injects_pending(
    s: State,
    cpu: CpuId,
    nmi: bool,
    interrupt: Option<u8>,
    state: Interruptibility,
    debug: bool,
    nmi_event: Event,
    interrupt_event: Event,
)
    requires
        s.cpus.contains_key(cpu),
        !s.partitions[s.running(cpu).partition].apic,
        nmi ==> s.vp(s.running(cpu)).events.contains(nmi_event) && nmi_event.vector == 2,
        interrupt matches Some(vector) ==> s.vp(s.running(cpu)).events.contains(interrupt_event)
            && interrupt_event.vector == vector as nat,
        state.can_take(Injection::Nmi) ==> model::can_take(
            s.vp(s.running(cpu)).regs,
            s.vp(s.running(cpu)).activity,
            nmi_event,
        ),
        interrupt matches Some(vector) ==> (state.can_take(Injection::Interrupt { vector })
            ==> model::can_take(
            s.vp(s.running(cpu)).regs,
            s.vp(s.running(cpu)).activity,
            interrupt_event,
        )),
        first_pending(s.vp(s.running(cpu)), nmi, interrupt, state),
    ensures
        chosen(None, nmi, interrupt, state, debug) matches Some(i) ==> {
            let e = if i is Nmi {
                nmi_event
            } else {
                interrupt_event
            };
            delivers(i, e) && model::inject(s, after_inject(s, cpu, e), cpu, e)
        },
        debug ==> chosen(None, nmi, interrupt, state, debug) is None,
{
}

/// The child loop's premises for `lemma_plan_injects_pending` (T5), from what it knows of the VP
/// that `cpu` runs. `nmi` and `vectors` are a snapshot of the events asserted for it, which stands
/// for hv-spec's pending events, none of them the VMM's PIC's (stage A, whose events are the
/// VMM's, in a partition whose VMM keeps the APIC), and `interrupt` is the highest of `vectors`. `state` is hv's view of what the VP can
/// take, which agrees with hv-spec's. Then what `plan` injects fresh is hv-spec's injection of a
/// pending event `e`, which comes first in hv-abi's order, unless the entry delivers a debug
/// exception first (`debug`), which goes ahead of every event, so that hv injects nothing fresh.
pub proof fn lemma_plan_injects_first(
    s: State,
    cpu: CpuId,
    nmi: bool,
    vectors: Set<nat>,
    interrupt: Option<u8>,
    state: Interruptibility,
    debug: bool,
) -> (e: Event)
    requires
        s.cpus.contains_key(cpu),
        !s.partitions[s.running(cpu).partition].apic,
        stands_for(s.vp(s.running(cpu)).events, nmi, vectors),
        without_pic(s.vp(s.running(cpu)).events),
        highest(vectors, interrupt),
        agrees(state, s.vp(s.running(cpu)).regs, s.vp(s.running(cpu)).activity),
    ensures
        chosen(None, nmi, interrupt, state, debug) matches Some(i) ==> {
            &&& s.vp(s.running(cpu)).events.contains(e)
            &&& delivers(i, e)
            &&& model::inject(s, after_inject(s, cpu, e), cpu, e)
        },
        debug ==> chosen(None, nmi, interrupt, state, debug) is None,
{
    let vp = s.vp(s.running(cpu));
    // Without a pending NMI, an event with an NMI's vector still tells what `state` says of NMIs.
    let nmi_event = if nmi {
        choose|f: Event| #[trigger] vp.events.contains(f) && f.vector == 2
    } else {
        Event { source: IrqSource::Vmm, vector: 2 }
    };
    let interrupt_event = match interrupt {
        Some(v) => {
            assert(vectors.contains(v as nat));
            choose|f: Event| #[trigger] vp.events.contains(f) && f.vector == v as nat
        },
        None => nmi_event,
    };
    assert(first_pending(vp, nmi, interrupt, state)) by {
        assert forall|f: Event| #[trigger]
            vp.events.contains(f) && f.vector == 2 && !(nmi && state.can_take(
                Injection::Nmi,
            )) implies !model::can_take(vp.regs, vp.activity, f) by {
            assert(model::can_take(vp.regs, vp.activity, f) == state.can_take(Injection::Nmi));
        }
        if let Some(v) = interrupt {
            assert forall|f: Event| #[trigger]
                vp.events.contains(f) && f.vector != 2 && model::can_take(
                    vp.regs,
                    vp.activity,
                    f,
                ) implies f.vector <= v as nat by {
                assert(vectors.contains(f.vector));
            }
        }
    }
    if let Some(v) = interrupt {
        assert(interrupt_event.vector == v as nat && interrupt_event.vector < 256);
    }
    lemma_plan_injects_pending(s, cpu, nmi, interrupt, state, debug, nmi_event, interrupt_event);
    match chosen(None, nmi, interrupt, state, debug) {
        Some(Injection::Nmi) => nmi_event,
        _ => interrupt_event,
    }
}

/// Stage B's counterpart of `lemma_plan_injects_first` (T5), in a partition whose APICs hv keeps:
/// hv plans the entry of the VP that `cpu` runs from its pending NMI, as the model derives it from
/// the VP's events, and from the interrupt that the PIC's vector `pic` in its run page and its
/// vLAPIC give (`interrupt_b`). `pic` stands for the VP's PIC event (`pic_alone`), and `state`
/// agrees with hv-spec's blocking. Then what `plan` injects fresh is hv-spec's injection of a
/// pending event that the vLAPIC lets through (`exit::delivers`) and that comes first in hv-abi's
/// order: an NMI, then the PIC's interrupt, then the vLAPIC's highest vector above its processor
/// priority. A debug exception that the entry delivers first goes ahead of every event.
pub proof fn lemma_plan_injects_first_b(
    s: State,
    cpu: CpuId,
    pic: Option<u8>,
    state: Interruptibility,
    debug: bool,
) -> (e: Event)
    requires
        s.cpus.contains_key(cpu),
        s.partitions[s.running(cpu).partition].apic,
        pic_alone(s.vp(s.running(cpu)).events, pic),
        agrees(state, s.vp(s.running(cpu)).regs, s.vp(s.running(cpu)).activity),
    ensures
        ({
            let vp = s.vp(s.running(cpu));
            let i = chosen(None, nmi_pending(vp.events), interrupt_b(vp, pic), state, debug);
            &&& i matches Some(j) ==> {
                &&& vp.events.contains(e)
                &&& delivers(j, e)
                &&& model::inject(s, after_inject(s, cpu, e), cpu, e)
            }
            &&& debug ==> i is None
        }),
{
    let vp = s.vp(s.running(cpu));
    let (nmi, interrupt, l) = (nmi_pending(vp.events), interrupt_b(vp, pic), lapic_of(vp));
    // An NMI that the VP can take is one that `plan` would inject first.
    assert forall|f: Event| #[trigger]
        vp.events.contains(f) && f.vector == 2 && model::can_take(
            vp.regs,
            vp.activity,
            f,
        ) implies nmi && state.can_take(Injection::Nmi) by {}
    match chosen(None, nmi, interrupt, state, debug) {
        Some(Injection::Nmi) => choose|e: Event| #[trigger] vp.events.contains(e) && e.vector == 2,
        Some(Injection::Interrupt { vector }) => if pic is Some && model::accepts_pic(vp) {
            Event { source: IrqSource::Pic, vector: vector as nat }
        } else {
            lemma_highest(l.irr);
            assert(hv_hwspec::lapic::highest(l.irr) == Some(vector) && irr(
                vp.events,
            )[vector as int]);
            let e = choose|e: Event| #[trigger]
                vlapic_events(vp.events).contains(e) && e.vector == vector as nat;
            assert forall|f: Event| #[trigger]
                vp.events.contains(f) && model::can_take(vp.regs, vp.activity, f)
                    && model::delivers(true, vp, f) implies !model::outranks(f, e) by {
                if f.source is Pic {
                    assert(pic == Some(f.vector as u8));
                }
            }
            e
        },
        _ => Event { source: IrqSource::Vmm, vector: 2 },
    }
}

/// Pending events that hold at most one PIC event, with an external interrupt's vector (hv-spec's
/// `pic_one`), have its vector stand for it alone (`pic_alone`).
pub proof fn lemma_pic_vector(events: Set<Event>)
    requires
        pic_one(events),
    ensures
        pic_alone(events, pic_vector(events)),
{
    if exists|e: Event| #[trigger] events.contains(e) && e.source is Pic {
        let e = choose|e: Event| #[trigger] events.contains(e) && e.source is Pic;
        assert(pic_lone(events, e));
        assert(e == Event { source: IrqSource::Pic, vector: (e.vector as u8) as nat });
    }
}

/// Every VP of a state that meets hv-spec's invariant has the vector of its PIC event, if any,
/// stand for it alone (`pic_alone`), as the invariant keeps at most one (`invariant::inv_pic`): the
/// premise that the finalized scan's observation of each receiver takes (hv-vp's
/// `Directory::lemma_bus_observation` and `lemma_pin_observation`), whichever CPU runs it.
pub proof fn lemma_pic_alone(s: State, v: VpRef)
    requires
        inv(s),
        s.has_vp(v),
    ensures
        pic_alone(s.vp(v).events, pic_vector(s.vp(v).events)),
{
    hv_spec::invariant::pic::lemma_pic_one(s, v);
    lemma_pic_vector(s.vp(v).events);
}

} // verus!
