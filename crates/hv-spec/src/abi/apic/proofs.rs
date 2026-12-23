// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about a stage B VP's APIC in its registers: a VP whose registers hold none of the APIC's
//! has the APIC that power-up leaves, `regs_of` writes back what `apic_of` reads, and a write of
//! IA32_APIC_BASE changes the APIC as hv-vlapic's `set_apic_base` does.
use vstd::prelude::*;

use hv_hwspec::lapic::Lapic;
use hv_hwspec::lapic::access::{Apic, LVT_MASK};
use hv_hwspec::lapic::mode::{init, power_up};
use hv_hwspec::lapic::timer::{count_transition_allows, deadline_after};
use hv_hwspec::msr::apic_mode;

use super::*;
use crate::prim::*;
use crate::state::{Event, Vp};

verus! {

/// Setting bit `a` of a word sets that bit, and keeps the others.
proof fn lemma_set_bit(x: u32, a: u32, b: u32)
    requires
        a < 32,
        b < 32,
    ensures
        ((x | (1u32 << a)) & (1u32 << b) != 0) <==> (x & (1u32 << b) != 0 || a == b),
{
    assert(((x | (1u32 << a)) & (1u32 << b) != 0) <==> (x & (1u32 << b) != 0 || a == b))
        by (bit_vector)
        requires
            a < 32,
            b < 32,
    ;
}

/// Bit `k` of word `n` of flags `s`, after the first `j` flags, is flag `32n + k` if `k` is below
/// `j`, and clear otherwise.
pub proof fn lemma_word(s: Seq<bool>, n: nat, j: nat)
    requires
        j <= 32,
    ensures
        forall|k: nat|
            k < 32 ==> (#[trigger] bit(word(s, n, j), k) <==> (k < j && s[(32 * n + k) as int])),
    decreases j,
{
    if j == 0 {
        assert forall|k: nat| k < 32 implies !bit(0, k) by {
            let b = k as u32;
            assert(0u32 & (1u32 << b) == 0) by (bit_vector);
        }
    } else {
        lemma_word(s, n, (j - 1) as nat);
        let low = word(s, n, (j - 1) as nat);
        assert forall|k: nat| k < 32 implies (bit(word(s, n, j), k) <==> (k < j && s[(32 * n
            + k) as int])) by {
            assert(bit(low, k) <==> (k < j - 1 && s[(32 * n + k) as int]));
            if s[(32 * n + j - 1) as int] {
                lemma_set_bit(low, (j - 1) as u32, k as u32);
            }
        }
    }
}

/// Vector `v`'s flag in the words that `regs_of` writes from flags `s`, from name `first` on, is
/// `s[v]`.
proof fn lemma_flag(regs: Regs, first: RegId, s: Seq<bool>, v: nat)
    requires
        v < 256,
        regs.contains_key(first + v / 32),
        regs[first + v / 32] == word(s, v / 32, 32) as int,
    ensures
        flag(regs, first, v) == s[v as int],
{
    lemma_word(s, v / 32, 32);
    assert(32 * (v / 32) + v % 32 == v);
    assert(bit(word(s, v / 32, 32), v % 32) == s[(32 * (v / 32) + v % 32) as int]);
}

/// A VP whose registers hold none of the APIC's stored names (`stored`), and whose events have no
/// vector from 16 to 255, has the APIC that power-up leaves, with its `InitialApicId` as its ID:
/// hv-hwspec's `lapic::mode::power_up`.
pub proof fn lemma_power_up(vp: Vp)
    requires
        forall|id: RegId| #[trigger] stored(id) ==> !vp.regs.contains_key(id),
        forall|e: Event| #[trigger] vp.events.contains(e) ==> !(16 <= e.vector < 256),
    ensures
        apic_of(vp) == power_up(apic_id(vp.regs), VERSION),
{
    let (a, b) = (apic_of(vp), power_up(apic_id(vp.regs), VERSION));
    // The single registers hold their power-up values.
    assert(stored(APIC_TPR) && stored(APIC_LDR) && stored(APIC_SVR) && stored(APIC_ESR) && stored(
        APIC_ICR,
    ) && stored(APIC_DFR) && stored(APIC_ERRORS));
    assert forall|v: int|
        #![trigger a.ints.isr[v]]
        #![trigger a.ints.tmr[v]]
        0 <= v < 256 implies a.ints.isr[v] == b.ints.isr[v] && a.ints.tmr[v] == b.ints.tmr[v] by {
        let k = (v % 32) as u32;
        assert(stored(APIC_ISR0 + (v as nat) / 32) && stored(APIC_TMR0 + (v as nat) / 32));
        assert(0u32 & (1u32 << k) == 0) by (bit_vector);
        assert(!bit(0, (v as nat) % 32));
    }
    assert forall|v: int| 0 <= v < 256 implies #[trigger] a.ints.irr[v] == b.ints.irr[v] by {
        if 16 <= v && pending(vp.events, v as nat) {
            let e = choose|e: Event| #[trigger] vp.events.contains(e) && e.vector == v;
        }
    }
    assert forall|i: int| 1 <= i < 7 implies #[trigger] a.lvt[i] == b.lvt[i] by {
        assert(stored(APIC_LVT_TIMER + (i - 1) as nat));
    }
    assert(a.ints.irr =~= b.ints.irr);
    assert(a.ints.isr =~= b.ints.isr);
    assert(a.ints.tmr =~= b.ints.tmr);
    assert(a.lvt =~= b.lvt);
    assert(a.ints == b.ints);
}

/// The APIC state `a` is one that VP `vp` can hold in its registers: its IDs are the ones that
/// `InitialApicId` gives, its version is the vLAPIC's, its CMCI entry is masked, and its flags
/// and LVT have their lengths.
pub open spec fn fits(vp: Vp, a: Apic) -> bool {
    &&& a.x2apic_id == apic_id(vp.regs)
    &&& a.xapic_id == a.x2apic_id as u8
    &&& a.version == VERSION
    &&& a.ints.isr.len() == 256
    &&& a.ints.tmr.len() == 256
    &&& a.lvt.len() == 7
    &&& a.lvt[0] == LVT_MASK
}

/// `regs_of` writes back what `apic_of` reads: a VP whose registers take `regs_of(a, nmi)` has
/// APIC `a`, but for the IRR, which its events hold.
pub proof fn lemma_regs_of(vp: Vp, a: Apic, nmi: bool)
    requires
        fits(vp, a),
    ensures
        apic_of(Vp { regs: vp.regs.union_prefer_right(regs_of(a, nmi)), ..vp }) == (Apic {
            ints: Lapic { irr: irr(vp.events), ..a.ints },
            ..a
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let regs = vp.regs.union_prefer_right(regs_of(a, nmi));
    let after = apic_of(Vp { regs, ..vp });
    let want = Apic { ints: Lapic { irr: irr(vp.events), ..a.ints }, ..a };
    assert forall|id: RegId| stored(id) || irr_word(id) implies #[trigger] regs.contains_key(id)
        && regs[id] == value_of(a, nmi, id) by {}
    assert(apic_id(regs) == apic_id(vp.regs)) by {
        assert(!stored(reg(name::INITIAL_APIC_ID)) && !irr_word(reg(name::INITIAL_APIC_ID)));
    }
    assert forall|v: int|
        #![trigger after.ints.isr[v]]
        #![trigger after.ints.tmr[v]]
        0 <= v < 256 implies after.ints.isr[v] == a.ints.isr[v] && after.ints.tmr[v]
        == a.ints.tmr[v] by {
        let n = (v as nat) / 32;
        assert(stored(APIC_ISR0 + n) && stored(APIC_TMR0 + n));
        lemma_flag(regs, APIC_ISR0, a.ints.isr, v as nat);
        lemma_flag(regs, APIC_TMR0, a.ints.tmr, v as nat);
    }
    assert forall|i: int| 1 <= i < 7 implies #[trigger] after.lvt[i] == a.lvt[i] by {
        assert(stored(APIC_LVT_TIMER + (i - 1) as nat));
    }
    assert(after.ints.isr =~= want.ints.isr);
    assert(after.ints.tmr =~= want.ints.tmr);
    assert(after.lvt =~= want.lvt);
    assert(after.ints == want.ints);
}

/// A name that the APIC doesn't hold, nor `InitialApicId`, doesn't change the VP's APIC.
proof fn lemma_other(vp: Vp, id: RegId, value: int)
    requires
        !stored(id),
        id != reg(name::INITIAL_APIC_ID),
    ensures
        apic_of(Vp { regs: vp.regs.insert(id, value), ..vp }) == apic_of(vp),
{
    let (a, b) = (apic_of(Vp { regs: vp.regs.insert(id, value), ..vp }), apic_of(vp));
    assert(stored(APIC_TPR) && stored(APIC_LDR) && stored(APIC_SVR) && stored(APIC_ESR) && stored(
        APIC_ICR,
    ) && stored(APIC_DFR) && stored(APIC_ERRORS));
    assert forall|v: int|
        #![trigger a.ints.isr[v]]
        #![trigger a.ints.tmr[v]]
        0 <= v < 256 implies a.ints.isr[v] == b.ints.isr[v] && a.ints.tmr[v] == b.ints.tmr[v] by {
        assert(stored(APIC_ISR0 + (v as nat) / 32) && stored(APIC_TMR0 + (v as nat) / 32));
    }
    assert forall|i: int| 1 <= i < 7 implies #[trigger] a.lvt[i] == b.lvt[i] by {
        assert(stored(APIC_LVT_TIMER + (i - 1) as nat));
    }
    assert(a.ints.isr =~= b.ints.isr);
    assert(a.ints.tmr =~= b.ints.tmr);
    assert(a.lvt =~= b.lvt);
    assert(a.ints == b.ints);
}

/// The names of the timer's count (`with_count`) don't change the VP's APIC (`lemma_other`).
proof fn lemma_with_count(vp: Vp, c: Count)
    ensures
        apic_of(Vp { regs: with_count(vp.regs, c), ..vp }) == apic_of(vp),
{
    let initial = vp.regs.insert(APIC_INIT_COUNT, c.initial as int);
    let both = initial.insert(APIC_DIVIDE, c.dcr as int);
    let end = with_count(vp.regs, c)[APIC_COUNT_END];
    lemma_other(vp, APIC_INIT_COUNT, c.initial as int);
    lemma_other(Vp { regs: initial, ..vp }, APIC_DIVIDE, c.dcr as int);
    lemma_other(Vp { regs: both, ..vp }, APIC_COUNT_END, end);
}

/// A write of IA32_APIC_BASE changes the APIC as hv-vlapic's `Vlapic::set_apic_base` does: not at
/// all within a mode; from xAPIC to x2APIC mode, as `to_x2apic`; and to or from the disabled
/// state, to the registers that INIT leaves, but for the IRR, which the VP's events hold. The
/// deadline is hv-hwspec's `deadline_after`, as in `set_apic_base`'s ensures: 0 where the timer's
/// mode changed, and the old one otherwise. The timer's count stops where INIT's registers come,
/// and stays otherwise, as hv-hwspec's `count_transition_allows` has it.
pub proof fn lemma_base_effect(vp: Vp, value: u64)
    ensures
        ({
            let regs = vp.regs.union_prefer_right(base_effect(vp, value)).insert(
                reg(name::APIC_BASE),
                value as int,
            );
            let after = apic_of(Vp { regs, ..vp });
            let (from, to) = (mode(vp.regs), apic_mode(value));
            let a = apic_of(vp);
            &&& from == to ==> after == a
            &&& from is XApic && to is X2Apic ==> after == to_x2apic(a)
            &&& from != to && !(from is XApic && to is X2Apic) ==> after == (Apic {
                ints: Lapic { irr: irr(vp.events), ..init(a).ints },
                ..init(a)
            })
            &&& deadline(regs) == deadline_after(a, after, deadline(vp.regs))
            &&& count_transition_allows(count(vp.regs), from, to, count(regs))
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    let base = reg(name::APIC_BASE);
    let tsc = reg(name::TSC_DEADLINE);
    assert(!stored(base) && !irr_word(base) && !stored(tsc) && !irr_word(tsc));
    let (from, to) = (mode(vp.regs), apic_mode(value));
    let a = apic_of(vp);
    let effect = base_effect(vp, value);
    let mid = vp.regs.union_prefer_right(effect);
    let regs = mid.insert(base, value as int);
    lemma_other(Vp { regs: mid, ..vp }, base, value as int);
    let after = apic_of(Vp { regs, ..vp });
    if from == to {
        assert(mid =~= vp.regs);
    } else if from is XApic && to is X2Apic {
        let b = to_x2apic(a);
        let x = apic_of(Vp { regs: mid, ..vp });
        assert(x.ints.isr =~= b.ints.isr);
        assert(x.ints.tmr =~= b.ints.tmr);
        assert(x.lvt =~= b.lvt);
    } else {
        let nmi = nmi_pending(vp.events);
        let plain = vp.regs.union_prefer_right(regs_of(init(a), nmi));
        assert(fits(vp, init(a)));
        lemma_regs_of(vp, init(a), nmi);
        let stopped = with_count(plain, count_power_up());
        lemma_with_count(Vp { regs: plain, ..vp }, count_power_up());
        if timer_mode(a) != timer_mode(init(a)) {
            assert(mid =~= stopped.insert(tsc, 0));
            lemma_other(Vp { regs: stopped, ..vp }, tsc, 0);
        } else {
            assert(mid =~= stopped);
        }
    }
}

} // verus!
