// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers that a stage B VP's APIC side holds, in hv-spec's terms: what GetVpRegisters
//! reads of them, as hv-spec's `hypercall::vp::read_regs` reads them of the VP's model
//! (`proofs::lemma_read`), and what SetVpRegisters' entries do to them (hv-spec's
//! `decode::vp::apic_entry`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::access::{Apic, LVT_MASK};
use hv_hwspec::lapic::timer::{count_power_up, deadline_after, timer_mode};
use hv_hwspec::lapic::{Lapic, cr8_from_tpr, tpr_from_cr8};
use hv_hwspec::msr::{apic_base_write_faults, apic_mode};
use hv_spec::abi::U64_RANGE;
use hv_spec::abi::apic::{
    APIC_CLOCK_RATE, APIC_DFR, APIC_LVT_TIMER, APIC_SVR, APIC_TPR, base_change, count, count_name,
    nmi_pending, stored, value_of, value_or, with_count, written_regs,
};
use hv_spec::abi::{latched, reg};
use hv_spec::exit::{is_init, is_sipi};
use hv_spec::prim::{RegId, Regs};
use hv_spec::state::{Activity, Event, IrqSource};

use crate::apic::history::LocalView;

verus! {

/// Register `n` is one that a stage B VP's APIC side holds: IA32_APIC_BASE, `InitialApicId`,
/// IA32_TSC_DEADLINE, CR8, the latched INIT and SIPI, or the internal activity state.
pub open spec fn held(n: nat) -> bool {
    ||| n == name::APIC_BASE.0
    ||| n == name::INITIAL_APIC_ID.0
    ||| n == name::TSC_DEADLINE.0
    ||| n == name::CR8.0
    ||| n == name::LATCHED_INIT_SIPI.0
    ||| n == name::INTERNAL_ACTIVITY_STATE.0
}

/// The SIPI's vector that an APIC side's `sipi` field holds, as hv-spec's `abi::latched` numbers it.
pub open spec fn vector_of(sipi: Option<u8>) -> Option<nat> {
    match sipi {
        Some(vector) => Some(vector as nat),
        None => None,
    }
}

/// The internal activity state of a VP whose activity is `a` (hv-spec's `abi::apic::derived`):
/// bit 0 (startup suspend) while it waits for a SIPI, bit 1 (halt suspend) while it's halted, and
/// 0 otherwise.
pub open spec fn activity_state(a: Activity) -> int {
    match a {
        Activity::WaitForSipi => 1,
        Activity::Halted => 2,
        _ => 0,
    }
}

/// Register `n` of APIC side `l`, one that the side holds, as GetVpRegisters reads it:
/// IA32_APIC_BASE; the x2APIC ID as `InitialApicId`; the deadline as IA32_TSC_DEADLINE in
/// TSC-deadline mode, and 0 in the other modes; the TPR's class as CR8; the latched INIT and SIPI,
/// from its events (hv-spec's `abi::latched::read`); and the internal activity state
/// (`activity_state`).
pub open spec fn read(l: LocalView, n: nat) -> int {
    if n == name::APIC_BASE.0 {
        l.base as int
    } else if n == name::INITIAL_APIC_ID.0 {
        l.apic.x2apic_id as int
    } else if n == name::TSC_DEADLINE.0 {
        if timer_mode(l.apic) == 2 {
            l.deadline as int
        } else {
            0
        }
    } else if n == name::CR8.0 {
        cr8_from_tpr(l.apic.ints.tpr) as int
    } else if n == name::LATCHED_INIT_SIPI.0 {
        latched::read(l.events)
    } else {
        activity_state(l.activity)
    }
}

/// The class of the TPR that a stage B VP's registers `regs` hold, as its CR8 reads it (hv-spec's
/// `abi::apic::derived`): 0 where `regs` holds no TPR, as at power-up.
pub open spec fn tpr_class(regs: Regs) -> int {
    value_or(regs, APIC_TPR, 0) / 16
}

/// What the VP port keeps of APIC side `l` beside a held stage B VP's view: IA32_TSC_DEADLINE as the
/// vLAPIC keeps it, whatever the timer's mode, and CR8, the TPR's class (`read`).
pub open spec fn cached(l: LocalView) -> (u64, u64) {
    (l.deadline, cr8_from_tpr(l.apic.ints.tpr))
}

/// A write of IA32_APIC_BASE from `from` to `to` changes the mode to or from the disabled state,
/// which leaves the registers that INIT leaves (hv-spec's `abi::apic::base_change`).
pub open spec fn resets(from: u64, to: u64) -> bool {
    apic_mode(from) != apic_mode(to) && !(apic_mode(from) is XApic && apic_mode(to) is X2Apic)
}

/// Pending events `events` once a change of IA32_APIC_BASE to or from the disabled state clears
/// the IRR: the events of the vectors that the IRR's words hold, the NMI's and 16 to 255, give
/// way to the pending NMI, which the processor keeps, as the VMM's, as hv-spec's
/// `abi::apic::set_irr` takes the words that `abi::apic::base_effect` writes.
pub open spec fn reset_events(events: Set<Event>) -> Set<Event> {
    let rest = events.filter(|e: Event| !(e.vector == 2 || 16 <= e.vector < 256));
    if nmi_pending(events) {
        rest.insert(Event { source: IrqSource::Vmm, vector: 2 })
    } else {
        rest
    }
}

/// Pending events `events` without the latched INIT and SIPI (hv-spec's `exit::is_init` and
/// `exit::is_sipi`), as a write of the internal activity state leaves them (hv-spec's
/// `abi::latched::write` of 0): a tied side's latches, which its `init` and `sipi` fields hold
/// (`apic::tied`).
pub open spec fn unlatched(events: Set<Event>) -> Set<Event> {
    events.filter(|e: Event| !(is_init(e) || is_sipi(e)))
}

/// Pending events `events` with the latches of their register's value `value` (hv-spec's
/// `abi::latched::events`) in place of theirs, as a write of `value` leaves them (`write`).
pub open spec fn relatched(events: Set<Event>, value: int) -> Set<Event> {
    unlatched(events).union(latched::events(value))
}

/// What SetVpRegisters' entry of `value` for register `n` does to APIC side `l`, on a VP whose
/// physical addresses have `width` bits, as hv-spec's `decode::vp::apic_entry` says: the side
/// after it, or `None` if the side refuses the value. An entry for a register that the side
/// doesn't hold leaves it as it is.
/// - IA32_APIC_BASE takes a value that the guest's WRMSR takes, and changes the vLAPIC as that
///   WRMSR does (`abi::apic::base_change`), with the events and the deadline that it leaves. A
///   change to or from the disabled state stops the timer's count.
/// - `InitialApicId` takes a 32-bit ID but FFFF_FFFFh, the x2APIC broadcast: the x2APIC ID, and
///   its bits 7:0 the xAPIC ID.
/// - The internal activity state takes 0 (active), 1 (waiting for a SIPI), or 2 (halted), and
///   drops the latched INIT and SIPI (`unlatched`), whatever the activity was.
/// - The latched INIT and SIPI take a value that hv-spec's `abi::latched::valid` allows, whose
///   latches replace the side's (`relatched`).
/// - IA32_TSC_DEADLINE takes a 64-bit deadline, which only TSC-deadline mode keeps.
/// - CR8 sets the TPR's class, with the sub-class clear.
pub open spec fn entry(l: LocalView, width: u64, n: nat, value: int) -> Option<LocalView> {
    if n == name::APIC_BASE.0 {
        if 0 <= value < U64_RANGE && !apic_base_write_faults(
            true,
            false,
            width,
            l.base,
            value as u64,
        ) {
            let apic = base_change(l.apic, l.base, value as u64);
            Some(
                LocalView {
                    apic,
                    base: value as u64,
                    deadline: deadline_after(l.apic, apic, l.deadline),
                    count: if resets(l.base, value as u64) {
                        count_power_up()
                    } else {
                        l.count
                    },
                    held: if resets(l.base, value as u64) {
                        0
                    } else {
                        l.held
                    },
                    events: if resets(l.base, value as u64) {
                        reset_events(l.events)
                    } else {
                        l.events
                    },
                    ..l
                },
            )
        } else {
            None
        }
    } else if n == name::INITIAL_APIC_ID.0 {
        if 0 <= value < 0xffff_ffff {
            Some(
                LocalView {
                    apic: Apic { x2apic_id: value as u32, xapic_id: value as u8, ..l.apic },
                    ..l
                },
            )
        } else {
            None
        }
    } else if n == name::INTERNAL_ACTIVITY_STATE.0 {
        let events = unlatched(l.events);
        if value == 0 {
            Some(LocalView { activity: Activity::Active, events, ..l })
        } else if value == 1 {
            Some(LocalView { activity: Activity::WaitForSipi, events, ..l })
        } else if value == 2 {
            Some(LocalView { activity: Activity::Halted, events, ..l })
        } else {
            None
        }
    } else if n == name::LATCHED_INIT_SIPI.0 {
        if latched::valid(value) {
            Some(LocalView { events: relatched(l.events, value), ..l })
        } else {
            None
        }
    } else if n == name::TSC_DEADLINE.0 {
        if !(0 <= value < U64_RANGE) {
            None
        } else if timer_mode(l.apic) == 2 {
            Some(LocalView { deadline: value as u64, ..l })
        } else {
            Some(l)
        }
    } else if n == name::CR8.0 {
        if 0 <= value < 0x10 {
            Some(
                LocalView {
                    apic: Apic {
                        ints: Lapic { tpr: tpr_from_cr8(value as u64), ..l.apic.ints },
                        ..l.apic
                    },
                    ..l
                },
            )
        } else {
            None
        }
    } else {
        Some(l)
    }
}

/// The first `k` of SetVpRegisters' `entries`, by name and value, applied to APIC side `l` in
/// their order, each to the side that the earlier ones left (`entry`), or `None` once one is
/// refused.
pub open spec fn written(l: LocalView, width: u64, entries: Seq<(u32, u128)>, k: nat) -> Option<
    LocalView,
>
    decreases k,
{
    if k == 0 {
        Some(l)
    } else {
        match written(l, width, entries, (k - 1) as nat) {
            Some(m) => entry(m, width, entries[k - 1].0 as nat, entries[k - 1].1 as int),
            None => None,
        }
    }
}

/// SetVpRegisters' `entries` write the internal activity state.
pub open spec fn sets_activity(entries: Seq<(u32, u128)>) -> bool {
    exists|k: int|
        0 <= k < entries.len() && #[trigger] entries[k].0 == name::INTERNAL_ACTIVITY_STATE.0
}

/// Registers `regs` hold APIC side `l`'s, as a stage B VP's model does (`Record::view_b`): the
/// vLAPIC's stored registers (hv-spec's `abi::apic::stored`), as `abi::apic::regs_of` writes them,
/// IA32_APIC_BASE, the x2APIC ID as `InitialApicId`, IA32_TSC_DEADLINE as the vLAPIC keeps it, the
/// timer's count, as `abi::apic::with_count` writes it, and its clock's rate (`APIC_CLOCK_RATE`).
pub open spec fn holds_side(regs: Regs, l: LocalView) -> bool {
    &&& forall|id: RegId| #[trigger]
        stored(id) ==> regs.contains_key(id) && regs[id] == value_of(l.apic, false, id)
    &&& regs.contains_key(reg(name::APIC_BASE)) && regs[reg(name::APIC_BASE)] == l.base as int
    &&& regs.contains_key(reg(name::INITIAL_APIC_ID)) && regs[reg(name::INITIAL_APIC_ID)]
        == l.apic.x2apic_id as int
    &&& regs.contains_key(reg(name::TSC_DEADLINE)) && regs[reg(name::TSC_DEADLINE)]
        == l.deadline as int
    &&& forall|id: RegId| #[trigger]
        count_name(id) ==> regs.contains_key(id) && regs[id] == with_count(regs, l.count)[id]
    &&& regs.contains_key(APIC_CLOCK_RATE) && regs[APIC_CLOCK_RATE] == l.rate as int
}

/// Registers `regs` with APIC side `l`'s in place of the APIC's names, as a stage B VP's model has
/// them (`Record::view_b`): the vLAPIC's stored registers, IA32_APIC_BASE, IA32_TSC_DEADLINE, and
/// the timer's count (hv-spec's `abi::apic::written_regs`), and what no write changes: the x2APIC
/// ID, as `InitialApicId`, and the rate of the timer's clock.
pub open spec fn side_regs(regs: Regs, l: LocalView) -> Regs {
    written_regs(regs, l.apic, l.base, l.deadline, l.count).insert(
        reg(name::INITIAL_APIC_ID),
        l.apic.x2apic_id as int,
    ).insert(APIC_CLOCK_RATE, l.rate as int)
}

/// Name `id` is one through which a stage B VP's registers hold its APIC side (`reads_side`): a
/// stored APIC register (hv-spec's `abi::apic::stored`), IA32_APIC_BASE, `InitialApicId`,
/// IA32_TSC_DEADLINE, one of the timer's count (`abi::apic::count_name`), or its clock's rate.
pub open spec fn side_name(id: RegId) -> bool {
    ||| stored(id)
    ||| id == reg(name::APIC_BASE)
    ||| id == reg(name::INITIAL_APIC_ID)
    ||| id == reg(name::TSC_DEADLINE)
    ||| count_name(id)
    ||| id == APIC_CLOCK_RATE
}

/// The value that hv-spec's model reads for stored APIC register `id` of a VP whose registers
/// don't hold it (`abi::apic::apic_of`): its power-up value, which `abi::apic::svr`, `dfr`, and
/// `lvt_entry` give the SVR, the DFR, and the LVT, and 0 for the others.
pub open spec fn absent_value(id: RegId) -> int {
    if id == APIC_SVR {
        0xff
    } else if id == APIC_DFR {
        0xf000_0000
    } else if APIC_LVT_TIMER <= id < APIC_LVT_TIMER + 6 {
        LVT_MASK as int
    } else {
        0
    }
}

/// Registers `regs` hold APIC side `l`'s as hv-spec's model reads them: each stored register as
/// `l`'s vLAPIC holds it, where `regs` holds it, and at the value that the model reads otherwise
/// (`absent_value`), which is the vLAPIC's; IA32_APIC_BASE, `InitialApicId` and the rate of the
/// timer's clock, which `regs` holds, as `l`'s; IA32_TSC_DEADLINE as `l`'s deadline, which is 0
/// where `regs` doesn't hold it; and the timer's count as `l`'s, which is stopped where `regs`
/// doesn't hold it. A stage B VP in setup, whose registers hold only CreateVp's and those that its
/// calls wrote, holds its side so (`vps::spec::side_view`); one whose view the port refreshed holds
/// all of them (`holds_side`).
pub open spec fn reads_side(regs: Regs, l: LocalView) -> bool {
    &&& forall|id: RegId| #[trigger]
        stored(id) ==> value_or(regs, id, absent_value(id)) == value_of(l.apic, false, id)
    &&& regs.contains_key(reg(name::APIC_BASE)) && regs[reg(name::APIC_BASE)] == l.base as int
    &&& regs.contains_key(reg(name::INITIAL_APIC_ID)) && regs[reg(name::INITIAL_APIC_ID)]
        == l.apic.x2apic_id as int
    &&& regs.contains_key(APIC_CLOCK_RATE) && regs[APIC_CLOCK_RATE] == l.rate as int
    &&& value_or(regs, reg(name::TSC_DEADLINE), 0) == l.deadline as int
    &&& count(regs) == l.count
}

} // verus!
