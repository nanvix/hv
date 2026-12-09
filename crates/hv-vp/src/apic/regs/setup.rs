// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's registers while its partition is in setup, when its APIC side is in its record:
//! they hold the side as hv-spec's model reads them (`spec::reads_side`), from CreateVp's on
//! (`lemma_power_up`), and the port's calls that write other registers keep them so
//! (`lemma_reads_kept`), since those registers aren't the side's (`lemma_names`). GetVpRegisters
//! then reads the side's registers of the VP as the side reads them (`lemma_reads_read`), and
//! SetVpRegisters' entries do to the VP what they do to the side (`lemma_setup_fold`): hv-spec's
//! fold reads only what such registers hold alike (`lemma_fold_alike`), so it takes the entries
//! on the VP as on the side's model, whose pending events are the side's, not the VP's.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::access::LVT_MASK;
use hv_hwspec::lapic::mode::{init, power_up};
use hv_hwspec::lapic::timer::timer_mode;
use hv_partition::ports::spec::{apic_fold, apic_held, apic_read, apic_written};
use hv_spec::abi::apic::{
    APIC_ICR, APIC_IRR0, APIC_ISR0, APIC_LVT_TIMER, APIC_TMR0, APIC_TPR, apic_of, base,
    base_effect, deadline_mode, defaults, kept, lvt_entry, nmi_pending, regs_of, set_irr, stored,
    value_of, value_or,
};
use hv_spec::abi::decode::vp::{known_register, xsave_regs};
use hv_spec::abi::reg;
use hv_spec::abi::xsave::XSAVE_REST;
use hv_spec::exit::maxphyaddr;
use hv_spec::hypercall::vp::{cpuid_reset_regs, unlatched};
use hv_spec::prim::{RegId, Regs};
use hv_spec::state::{CpuidKey, Event, Vp};
use hv_vlapic::registers::proofs::lemma_timer_mode;
use hv_vlapic::regs::VERSION;

use super::fold::{lemma_fold, lemma_folds, lemma_side_regs, lemma_word_clear};
use super::spec::{
    absent_value, activity_state, held, read, reads_side, side_name, side_regs, written,
};
use crate::apic::history::LocalView;

verus! {

/// The registers that the port's calls write besides the APIC side's hold none of its names
/// (`spec::side_name`) but IA32_TSC_DEADLINE: v0's registers, the XMM registers and XCR0 among
/// them, and the rest of the XSAVE state.
pub proof fn lemma_names()
    ensures
        forall|n: nat| #[trigger]
            known_register(n) && side_name(n) ==> n == reg(name::TSC_DEADLINE),
        !side_name(XSAVE_REST),
{
}

/// SetVpState's XSAVE state names none of the APIC side's registers (`spec::side_name`).
pub proof fn lemma_xsave_names(v: Vp, state: Seq<u8>)
    requires
        xsave_regs(v, state) is Some,
    ensures
        forall|id: RegId| #[trigger]
            xsave_regs(v, state)->Some_0.contains_key(id) ==> !side_name(id),
{
    broadcast use vstd::set_lib::range_set_properties;

    reveal(xsave_regs);
    lemma_names();
    assert forall|id: RegId| #[trigger]
        xsave_regs(v, state)->Some_0.contains_key(id) implies !side_name(id) by {
        if id != XSAVE_REST {
            assert(known_register(id));
        }
    }
}

/// The registers that a change of a VP's CPUID table resets are none of the APIC side's
/// (`spec::side_name`).
pub proof fn lemma_reset_names(
    old: Map<CpuidKey, (nat, nat, nat, nat)>,
    new: Map<CpuidKey, (nat, nat, nat, nat)>,
)
    ensures
        forall|id: RegId| #[trigger] cpuid_reset_regs(old, new).contains(id) ==> !side_name(id),
{
    reveal(cpuid_reset_regs);
    lemma_names();
    assert(known_register(reg(name::XFEM)));
}

/// CreateVp's registers for stage B VP `index` (hv-spec's `abi::apic::defaults`) hold its APIC
/// side at power-up (`apic::Local::power_up`): IA32_APIC_BASE at FEE0_0000h, in xAPIC mode, with
/// the BSP flag for VP 0, the index as `InitialApicId`, and every other register, which they
/// don't hold, at its power-up value, with the timer disarmed.
pub proof fn lemma_power_up(index: u32, l: LocalView)
    requires
        l.apic == power_up(index, VERSION),
        l.base == 0xfee0_0800 | if index == 0 {
            0x100u64
        } else {
            0
        },
        l.deadline == 0,
    ensures
        reads_side(defaults(index as nat), l),
{
    let regs = defaults(index as nat);
    let a = l.apic;
    assert forall|id: RegId| #[trigger] stored(id) implies value_or(regs, id, absent_value(id))
        == value_of(a, false, id) by {
        assert(!regs.contains_key(id));
        if APIC_ISR0 <= id < APIC_ISR0 + 8 {
            lemma_word_clear(a.ints.isr, (id - APIC_ISR0) as nat, 32);
        } else if APIC_TMR0 <= id < APIC_TMR0 + 8 {
            lemma_word_clear(a.ints.tmr, (id - APIC_TMR0) as nat, 32);
        } else if APIC_LVT_TIMER <= id < APIC_LVT_TIMER + 6 {
            assert(a.lvt[(id - APIC_LVT_TIMER + 1) as int] == LVT_MASK);
        }
    }
    assert((0xfee0_0800u64 | 0x100u64) == 0xfee0_0900u64) by (bit_vector);
    assert((0xfee0_0800u64 | 0u64) == 0xfee0_0800u64) by (bit_vector);
}

/// Registers that hold the APIC side's names (`spec::side_name`) as `regs` does hold the side as
/// `regs` does.
pub proof fn lemma_reads_kept(regs: Regs, kept: Regs, l: LocalView)
    requires
        reads_side(regs, l),
        forall|id: RegId| #[trigger]
            side_name(id) ==> kept.contains_key(id) == regs.contains_key(id) && (regs.contains_key(
                id,
            ) ==> kept[id] == regs[id]),
    ensures
        reads_side(kept, l),
{
    assert forall|id: RegId| #[trigger] stored(id) implies value_or(kept, id, absent_value(id))
        == value_of(l.apic, false, id) by {
        assert(side_name(id));
    }
    assert(side_name(reg(name::APIC_BASE)) && side_name(reg(name::INITIAL_APIC_ID)));
    assert(side_name(reg(name::TSC_DEADLINE)));
}

/// Registers that hold APIC side `l` hold it with its timer disarmed once IA32_TSC_DEADLINE is 0.
pub proof fn lemma_reads_disarmed(regs: Regs, l: LocalView)
    requires
        reads_side(regs, l),
    ensures
        reads_side(regs.insert(reg(name::TSC_DEADLINE), 0), LocalView { deadline: 0, ..l }),
{
    let after = regs.insert(reg(name::TSC_DEADLINE), 0);
    assert forall|id: RegId| #[trigger] stored(id) implies value_or(after, id, absent_value(id))
        == value_of(l.apic, false, id) by {
        assert(id != reg(name::TSC_DEADLINE));
    }
}

/// GetVpRegisters reads register `n`, one that the APIC side holds, of a VP whose registers hold
/// side `l` as hv-spec's model reads them (`spec::reads_side`), as hv-partition's `apic_read`
/// says: as the side reads it (`spec::read`), but the internal activity state, which the VP's
/// activity gives (`spec::activity_state`). A VP in setup reads so.
pub proof fn lemma_reads_read(v: Vp, l: LocalView, n: nat)
    requires
        reads_side(v.regs, l),
        held(n),
    ensures
        apic_read(v, n) == if n == name::INTERNAL_ACTIVITY_STATE.0 {
            activity_state(v.activity)
        } else {
            read(l, n)
        },
{
    assert(stored(APIC_TPR) && stored(APIC_LVT_TIMER));
    let (tpr, timer) = (l.apic.ints.tpr, l.apic.lvt[1]);
    assert(tpr >> 4u8 == tpr / 16u8) by (bit_vector);
    lemma_timer_mode(timer);
    assert(((timer >> 17u32) & 3u32) as u64 == (timer as u64 >> 17u64) & 3u64) by (bit_vector);
    assert(lvt_entry(v.regs, 1) == timer);
}

/// Registers `a` and `b` hold the same APIC side as hv-spec's model reads them: each stored
/// register at its value or its power-up value (`spec::absent_value`), IA32_APIC_BASE and
/// `InitialApicId`, which both hold, and IA32_TSC_DEADLINE, or 0.
pub open spec fn alike(a: Regs, b: Regs) -> bool {
    &&& forall|id: RegId| #[trigger]
        stored(id) ==> value_or(a, id, absent_value(id)) == value_or(b, id, absent_value(id))
    &&& a.contains_key(reg(name::APIC_BASE)) && b.contains_key(reg(name::APIC_BASE))
    &&& a[reg(name::APIC_BASE)] == b[reg(name::APIC_BASE)]
    &&& a.contains_key(reg(name::INITIAL_APIC_ID)) && b.contains_key(reg(name::INITIAL_APIC_ID))
    &&& a[reg(name::INITIAL_APIC_ID)] == b[reg(name::INITIAL_APIC_ID)]
    &&& value_or(a, reg(name::TSC_DEADLINE), 0) == value_or(b, reg(name::TSC_DEADLINE), 0)
}

/// The writes `a` and `b` of hv-spec's stage B fold on two VPs whose registers are `alike`, but
/// whose pending events may differ: they name the same registers, with the same values but the
/// IRR's first word, whose bit 2 holds each VP's pending NMI (`abi::apic::value_of`).
pub open spec fn writes_alike(a: Regs, b: Regs) -> bool {
    &&& forall|id: RegId| #[trigger] a.contains_key(id) == b.contains_key(id)
    &&& forall|id: RegId| #[trigger] a.contains_key(id) && id != APIC_IRR0 ==> a[id] == b[id]
}

/// Registers that hold side `l` as the model reads it hold it as each other does, and registers
/// alike to them hold it too.
pub proof fn lemma_alike(a: Regs, b: Regs, l: LocalView)
    requires
        reads_side(a, l),
    ensures
        reads_side(b, l) ==> alike(a, b),
        alike(a, b) ==> reads_side(b, l),
{
}

/// Registers that are alike stay alike once the fold's writes, alike too, are over them.
pub proof fn lemma_alike_union(a: Regs, b: Regs, wa: Regs, wb: Regs)
    requires
        alike(a, b),
        writes_alike(wa, wb),
    ensures
        alike(a.union_prefer_right(wa), b.union_prefer_right(wb)),
{
    let (ua, ub) = (a.union_prefer_right(wa), b.union_prefer_right(wb));
    assert forall|id: RegId| #[trigger] stored(id) implies value_or(ua, id, absent_value(id))
        == value_or(ub, id, absent_value(id)) by {
        assert(id != APIC_IRR0);
        assert(wa.contains_key(id) == wb.contains_key(id));
    }
    assert(wa.contains_key(reg(name::APIC_BASE)) == wb.contains_key(reg(name::APIC_BASE)));
    assert(wa.contains_key(reg(name::INITIAL_APIC_ID)) == wb.contains_key(
        reg(name::INITIAL_APIC_ID),
    ));
    assert(wa.contains_key(reg(name::TSC_DEADLINE)) == wb.contains_key(reg(name::TSC_DEADLINE)));
}

/// A write of IA32_APIC_BASE does alike to VPs whose registers are alike (`abi::apic::base_effect`):
/// the APIC that it leaves reads the same registers, the stored ones and IA32_APIC_BASE's, and
/// INIT's registers differ only in the pending NMI that the IRR's first word keeps.
proof fn lemma_base_alike(a: Vp, b: Vp, value: u64)
    requires
        alike(a.regs, b.regs),
    ensures
        writes_alike(base_effect(a, value), base_effect(b, value)),
{
    let (x, y) = (apic_of(a), apic_of(b));
    assert(stored(APIC_ICR) && stored(APIC_LVT_TIMER));
    assert(x.icr == y.icr);
    assert(x.lvt[1] == lvt_entry(a.regs, 1) && y.lvt[1] == lvt_entry(b.regs, 1));
    assert(timer_mode(x) == timer_mode(y));
    assert(init(x) == init(y));
    let (ra, rb) = (
        regs_of(init(x), nmi_pending(a.events)),
        regs_of(init(y), nmi_pending(b.events)),
    );
    assert forall|id: RegId| #[trigger] ra.contains_key(id) && id != APIC_IRR0 implies ra[id]
        == rb[id] by {}
}

/// hv-spec's stage B fold (`ports::spec::apic_fold`) does alike to VPs whose registers are
/// alike, with the same activity and CPUID table, whatever their pending events: it takes the
/// same entries, leaves the same activity, and writes alike (`writes_alike`).
pub proof fn lemma_fold_alike(a: Vp, b: Vp, entries: Seq<(u32, u128)>, k: nat)
    requires
        k <= entries.len(),
        alike(a.regs, b.regs),
        a.activity == b.activity,
        a.cpuid == b.cpuid,
    ensures
        (apic_fold(a, entries, k) is Some) == (apic_fold(b, entries, k) is Some),
        apic_fold(a, entries, k) is Some ==> {
            &&& apic_fold(a, entries, k)->Some_0.1 == apic_fold(b, entries, k)->Some_0.1
            &&& writes_alike(apic_fold(a, entries, k)->Some_0.0, apic_fold(b, entries, k)->Some_0.0)
        },
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_fold_alike(a, b, entries, j);
        if let Some((wa, act)) = apic_fold(a, entries, j) {
            let wb = apic_fold(b, entries, j)->Some_0.0;
            let (n, value) = entries[j as int];
            if apic_held(n as nat) {
                let ca = Vp { regs: a.regs.union_prefer_right(wa), ..a };
                let cb = Vp { regs: b.regs.union_prefer_right(wb), ..b };
                lemma_alike_union(a.regs, b.regs, wa, wb);
                assert(maxphyaddr(ca) == maxphyaddr(cb));
                assert(base(ca.regs) == base(cb.regs));
                assert(stored(APIC_LVT_TIMER));
                assert(lvt_entry(ca.regs, 1) == lvt_entry(cb.regs, 1));
                assert(deadline_mode(ca.regs) == deadline_mode(cb.regs));
                if n == name::APIC_BASE.0 {
                    lemma_base_alike(ca, cb, value as u64);
                }
            }
        }
    }
}

/// SetVpRegisters' `entries` on a stage B VP `v` in setup, whose registers hold APIC side `l` as
/// hv-spec's model reads them (`spec::reads_side`), whose activity is `l`'s, and whose physical
/// addresses have `width` bits, the guest's (hv-spec's `exit::maxphyaddr`): the side takes them
/// exactly when hv-spec's stage B fold does (`ports::spec::apic_fold`), and the VP that SetVpState
/// then leaves (`ports::spec::apic_written`) holds the side that they leave, with its activity,
/// and keeps every register that isn't the side's. Its pending events stay its own.
pub proof fn lemma_setup_fold(v: Vp, l: LocalView, width: u64, entries: Seq<(u32, u128)>)
    requires
        reads_side(v.regs, l),
        v.activity == l.activity,
        forall|e: Event| #[trigger] l.events.contains(e) ==> !(e.source is Pic) && e.vector < 256,
        width as nat == maxphyaddr(v),
    ensures
        ({
            let n = entries.len();
            &&& (written(l, width, entries, n) is Some) == (apic_fold(v, entries, n) is Some)
            &&& written(l, width, entries, n) matches Some(m) ==> {
                let (w, act) = apic_fold(v, entries, n)->Some_0;
                let after = apic_written(v, w, act);
                &&& reads_side(after.regs, m)
                &&& after.activity == m.activity
                &&& forall|id: RegId| #[trigger]
                    after.regs.contains_key(id) && !side_name(id) ==> v.regs.contains_key(id)
                        && after.regs[id] == v.regs[id]
                &&& forall|id: RegId| #[trigger]
                    v.regs.contains_key(id) && !side_name(id) ==> after.regs.contains_key(id)
            }
        }),
{
    let n = entries.len();
    let v3 = Vp { regs: side_regs(v.regs, l), events: l.events, ..v };
    lemma_side_regs(v.regs, l);
    lemma_alike(v.regs, v3.regs, l);
    lemma_fold(v3, v.regs, l, width, entries);
    lemma_folds(v3, l, width, entries, n);
    lemma_fold_alike(v, v3, entries, n);
    if let Some(m) = written(l, width, entries, n) {
        let (w, act) = apic_fold(v, entries, n)->Some_0;
        let w3 = apic_fold(v3, entries, n)->Some_0.0;
        assert(kept(w) =~= kept(w3)) by {
            broadcast use vstd::set_lib::range_set_properties;

            assert forall|id: RegId| #[trigger] kept(w).contains_key(id) implies kept(w)[id]
                == kept(w3)[id] by {
                assert(id != APIC_IRR0);
            }
        }
        let after = apic_written(v, w, act);
        lemma_side_regs(v.regs, m);
        assert(v3.regs.union_prefer_right(kept(w3)) == side_regs(v.regs, m));
        assert(alike(v.regs.union_prefer_right(kept(w)), v3.regs.union_prefer_right(kept(w3)))) by {
            lemma_alike_union(v.regs, v3.regs, kept(w), kept(w3));
        }
        lemma_alike(side_regs(v.regs, m), after.regs, m);
        assert forall|id: RegId| #[trigger] kept(w).contains_key(id) implies side_name(id) by {
            broadcast use vstd::set_lib::range_set_properties;

            assert(w3.contains_key(id));
        }
    }
}

/// The pending events that hv-spec's SetVpState leaves of events `events` once a stage B fold wrote
/// `w` (`abi::apic::set_irr`, after `hypercall::vp::unlatched`) are `events`' or the VMM's.
pub proof fn lemma_set_irr_from(events: Set<Event>, w: Regs)
    ensures
        forall|e: Event| #[trigger]
            set_irr(unlatched(events, w), w).contains(e) ==> events.contains(e) || e.source is Vmm,
{
    broadcast use vstd::set::Set::lemma_map_by_contains;

    reveal(unlatched);
}

} // verus!
