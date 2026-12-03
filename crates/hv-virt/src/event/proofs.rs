// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_spec::exit as model;
use hv_spec::prim::CpuId;
use hv_spec::state::{Event, State};

use super::spec::*;
use super::*;

verus! {

/// What `plan` injects fresh is hv-spec's injection of a pending event: if a pending NMI and a
/// pending interrupt stand for pending hv-spec events, and hv-spec's `exit::can_take` agrees with
/// `state` on them (a fact of the register refinement, which defines it), the planned injection
/// delivers one of them, and injecting it is hv-spec's `exit::inject` step. With `first_pending`,
/// which relates hv's view to every event that waits, no event that the VP can take outranks the
/// injected one in hv-abi's order (an NMI first, then the highest vector).
pub proof fn lemma_plan_injects_pending(
    s: State,
    cpu: CpuId,
    nmi: bool,
    interrupt: Option<u8>,
    state: Interruptibility,
    nmi_event: Event,
    interrupt_event: Event,
)
    requires
        s.cpus.contains_key(cpu),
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
        chosen(None, nmi, interrupt, state) matches Some(i) ==> {
            let e = if i is Nmi {
                nmi_event
            } else {
                interrupt_event
            };
            delivers(i, e) && model::inject(s, after_inject(s, cpu, e), cpu, e)
        },
{
}

} // verus!
