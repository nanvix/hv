// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's registers while its partition is in setup, when its APIC side is in its record:
//! they hold the side as hv-spec's model reads them (`spec::reads_side`), from CreateVp's on
//! (`lemma_power_up`), and the port's calls that write other registers keep them so
//! (`lemma_reads_kept`), since those registers aren't the side's (`lemma_names`). GetVpRegisters
//! then reads the side's registers of the VP as the side reads them (`lemma_reads_read`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::access::LVT_MASK;
use hv_hwspec::lapic::mode::power_up;
use hv_partition::ports::spec::apic_read;
use hv_spec::abi::apic::{
    APIC_ISR0, APIC_LVT_TIMER, APIC_TMR0, APIC_TPR, defaults, lvt_entry, stored, value_of, value_or,
};
use hv_spec::abi::decode::vp::{known_register, xsave_regs};
use hv_spec::abi::reg;
use hv_spec::abi::xsave::XSAVE_REST;
use hv_spec::hypercall::vp::cpuid_reset_regs;
use hv_spec::prim::{RegId, Regs};
use hv_spec::state::{CpuidKey, Vp};
use hv_vlapic::registers::proofs::lemma_timer_mode;
use hv_vlapic::regs::VERSION;

use super::fold::lemma_word_clear;
use super::spec::{absent_value, activity_state, held, read, reads_side, side_name};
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

} // verus!
