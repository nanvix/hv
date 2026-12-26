// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's injection planning reads of a child's VP agrees with hv-spec's model (T5). What blocks
//! events, as the VP's record holds it, is `alike::blocking` of its view's registers, and it
//! decides as hv-spec's `exit::can_take` does while the VP is active or halted, as it is whenever
//! hv plans its entry (`lemma_record_agrees`). That's the premise `agrees` of
//! `hv_virt::event::proofs::lemma_plan_injects_first`.

use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::register_name as name;
use hv_spec::abi::reg_value;
use hv_spec::exit::{can_take, delivers, first, outranks};
use hv_spec::prim::Regs;
use hv_spec::state::{Activity, Event, IrqSource};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::agrees;

use super::alike::{blocking, lemma_blocking_held};
use super::view::lemma_held;
use crate::directory::events::Entry;
use crate::directory::events::spec::{covers, took};
use crate::record::Record;

verus! {

/// What blocks events for an active VP, `blocking` of its registers, agrees with hv-spec's
/// `can_take`, when its RFLAGS and its interrupt state hold 64-bit values: both read RFLAGS.IF and
/// the interrupt state's shadow and NMI masking.
pub proof fn lemma_blocking_agrees(regs: Regs, activity: Activity)
    requires
        activity is Active,
        0 <= reg_value(regs, name::RFLAGS.0 as nat) < 0x1_0000_0000_0000_0000,
        0 <= reg_value(regs, name::INTERRUPT_STATE.0 as nat) < 0x1_0000_0000_0000_0000,
    ensures
        agrees(blocking(regs), regs, activity),
{
    reveal(can_take);
    let r = reg_value(regs, name::RFLAGS.0 as nat) as u64;
    let s = reg_value(regs, name::INTERRUPT_STATE.0 as nat) as u64;
    vstd::arithmetic::power2::lemma2_to64();
    assert(interrupt_state::INTERRUPT_SHADOW == 1 && interrupt_state::NMI_MASKED == 2)
        by (compute_only);
    assert((s % 2 == 0) == (s & 1 == 0)) by (bit_vector);
    assert(((s / 2) % 2 == 0) == (s & 2 == 0)) by (bit_vector);
    assert(((r / 512) % 2 == 1) == (r & 0x200 != 0)) by (bit_vector);
}

/// What blocks events for a child's VP, as its record holds it, agrees with hv-spec's `can_take`
/// of the record's view, while the VP is active or halted, as it is whenever hv plans its entry.
pub proof fn lemma_record_agrees<B: ControlBlock>(rec: Record<B>, events: Set<Event>)
    requires
        rec.block.guest().activity is Active || rec.block.guest().activity is Halted,
    ensures
        agrees(
            rec.block.guest().interruptibility(),
            rec.view(events).regs,
            rec.view(events).activity,
        ),
{
    lemma_blocking_held(rec, events);
    lemma_held(rec, events, name::RFLAGS.0 as nat);
    lemma_held(rec, events, name::INTERRUPT_STATE.0 as nat);
    assert(rec.view(events).activity == hv_spec::state::Activity::Active);
    lemma_blocking_agrees(rec.view(events).regs, rec.view(events).activity);
}

/// hv took the interrupt with vector `v` that it injects from a slot's events, at the history's
/// entry `found`, which the take left as `left`, and read the words again, which showed `nmi` and
/// `interrupt`, no lower than any event of `left`'s (`covers`): if that read shows no NMI that the
/// VP can take, as its record has it, and no higher vector, no event that the take found goes
/// before the interrupt, as hv-spec's `Inject` requires (`first`). An NMI that the VP can't take,
/// and a lower vector, go after it.
pub proof fn lemma_first_taken<B: ControlBlock>(
    rec: Record<B>,
    found: Entry,
    left: Entry,
    v: u8,
    nmi: bool,
    interrupt: Option<u8>,
)
    requires
        rec.block.guest().activity is Active || rec.block.guest().activity is Halted,
        v != 2,
        took(found, left, v as nat),
        covers(left.value(), nmi, interrupt),
        !(nmi && rec.block.guest().interruptibility().can_take(Injection::Nmi)),
        interrupt matches Some(w) ==> w <= v,
    ensures
        first(
            false,
            rec.view(found.value().events),
            Event { source: IrqSource::Vmm, vector: v as nat },
        ),
{
    let vp = rec.view(found.value().events);
    let e = Event { source: IrqSource::Vmm, vector: v as nat };
    lemma_record_agrees(rec, found.value().events);
    assert forall|f: Event| #[trigger]
        vp.events.contains(f) && can_take(vp.regs, vp.activity, f) && delivers(
            false,
            vp,
            f,
        ) implies !outranks(f, e) by {
        if f != e {
            assert(left.value().events.contains(f));
        }
    }
}

} // verus!
