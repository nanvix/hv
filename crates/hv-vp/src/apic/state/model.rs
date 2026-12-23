// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's `APIC` state in hv-spec's terms. A VP whose registers hold its APIC side as
//! hv-spec's model reads them (`regs::spec::reads_side`), and whose pending events are the side's,
//! has the side's vLAPIC as its APIC (`lemma_apic_of`, hv-spec's `abi::apic::apic_of`), so the
//! state that the side reports (`spec::reported`) is the one that hv-spec's GetVpState writes
//! (`lemma_state_of`, `abi::apic::state::state_of`): hv-spec's dwords (`state::words`) are a state
//! that hv-vlapic's registers report (`lemma_words`), which report only one, and both take the
//! timer's from its count and its clock. SetVpState's state does to the side what hv-spec's
//! SetVpState does to the VP (`lemma_state_set`): the side takes it exactly when hv-spec does
//! (`state::state_valid`), and the VP that hv-spec's write of its registers leaves
//! (`state::state_regs`, hv-partition's `apic_written`) holds the side that it leaves, with its
//! events. In setup the VP need not store every APIC register: the same write leaves registers that
//! read as the new side, without changing unrelated registers (`lemma_setup_state_set`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::apic::logical_id;
use hv_hwspec::bits::bits;
use hv_hwspec::lapic::access::{Apic, LVT_MASK, vector_word};
use hv_hwspec::lapic::mode::apic_wf;
use hv_hwspec::lapic::timer::{deadline_after, timer_mode};
use hv_hwspec::msr::apic_mode;
use hv_partition::ports::spec::apic_written;
use hv_spec::abi::apic::proofs::lemma_word;
use hv_spec::abi::apic::state::{
    restored, state_of, state_regs, state_valid as spec_valid, state_value, timer_of, timer_words,
    with_timer, words,
};
use hv_spec::abi::apic::{
    APIC_COUNT_END, APIC_DFR, APIC_DIVIDE, APIC_ERRORS, APIC_ESR, APIC_ICR, APIC_INIT_COUNT,
    APIC_IRR0, APIC_ISR0, APIC_LDR, APIC_LVT_TIMER, APIC_SVR, APIC_TMR0, APIC_TPR, VERSION,
    apic_names, apic_of, base, bit, count, count_name, enabled, flag, irr, irr_word, kept,
    lvt_entry, nmi_pending, set_irr, stored, timer_clock, value_of, with_count, word,
    written_vector, x2apic,
};
use hv_spec::abi::{latched, reg};
use hv_spec::prim::{RegId, Regs};
use hv_spec::state::{Event, IrqSource, Vp};
use hv_vlapic::registers::proofs::{lemma_logical_id, lemma_reads};
use hv_vlapic::registers::state::proofs::{lemma_state_unique, lemma_word_unique};
use hv_vlapic::registers::state::spec::{loaded, state_allows, vector_set};

use super::spec::{nmi_of, reported, set, state_events, untimed};
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::apic::regs::fold::lemma_side_regs;
use crate::apic::regs::setup::{lemma_alike, lemma_alike_union};
use crate::apic::regs::spec::{holds_side, reads_side, side_name, side_regs, unlatched};
use crate::apic::timer::spec::clock_of;

verus! {

/// What hv-vlapic's view of a vLAPIC's registers always is: one flag per vector and seven LVT
/// entries, the vLAPIC's version, an xAPIC ID that is the x2APIC ID's bits 7:0, and a masked CMCI
/// entry (hv-vlapic's `Vlapic::lemma_wf` and `Vlapic::lemma_ids`).
pub open spec fn vlapic_wf(a: Apic) -> bool {
    &&& apic_wf(a)
    &&& a.version == VERSION
    &&& a.xapic_id == a.x2apic_id as u8
    &&& a.lvt[0] == LVT_MASK
}

/// Registers that hold side `l` (`holds_side`), as a view that the port refreshed from the side
/// does, hold it as the model reads them (`reads_side`).
pub proof fn lemma_holds_reads(regs: hv_spec::prim::Regs, l: LocalView)
    requires
        holds_side(regs, l),
    ensures
        reads_side(regs, l),
{
    assert(count_name(APIC_INIT_COUNT) && count_name(APIC_DIVIDE) && count_name(APIC_COUNT_END));
}

/// Bit `j` of 32-bit word `x`, as hv-spec's model reads it (`abi::apic::bit`), is the bit that
/// hv-hwspec reads of the word widened to 64 bits.
proof fn lemma_bit_wide(x: u32, j: u64)
    requires
        j < 32,
    ensures
        hv_hwspec::bits::bit(x as u64, j) == bit(x, j as nat),
{
    assert(((x as u64) & (1u64 << j) != 0) == (x & (1u32 << (j as u32)) != 0)) by (bit_vector)
        requires
            j < 32,
    ;
}

/// Word `k` of flags `s`, as hv-spec's model writes it (`abi::apic::word`), is the word that
/// hv-hwspec's register reads allow (`vector_word`).
proof fn lemma_vector_word(s: Seq<bool>, k: u8)
    requires
        k < 8,
    ensures
        vector_word(s, k, word(s, k as nat, 32) as u64),
{
    let w = word(s, k as nat, 32);
    lemma_word(s, k as nat, 32);
    assert((w as u64) >> 32u64 == 0) by (bit_vector);
    assert forall|j: u64| j < 32 implies #[trigger] hv_hwspec::bits::bit(w as u64, j) == s[32 * k
        + j] by {
        assert(bit(w, j as nat) == s[(32 * k + j) as int]);
        lemma_bit_wide(w, j);
    }
}

/// hv-spec's `APIC` state of registers `a` (`abi::apic::state::words`), in x2APIC mode (if
/// `x2apic`) or in xAPIC mode, with a pending NMI if `nmi`, is one that hv-vlapic's registers `a`
/// report (`state_allows`).
pub proof fn lemma_words(a: Apic, x2apic: bool, nmi: bool)
    ensures
        state_allows(a, x2apic, nmi, words(a, x2apic, nmi)),
{
    let s = words(a, x2apic, nmi);
    lemma_reads(a.xapic_id, a.icr);
    lemma_logical_id(a.x2apic_id);
    assert forall|j: int| 5 <= j < 13 implies hv_hwspec::lapic::access::read_allows(
        a,
        hv_hwspec::lapic::regs::Reg::Isr((j - 5) as u8),
        x2apic,
        (#[trigger] s[j]) as u64,
    ) by {
        lemma_vector_word(a.ints.isr, (j - 5) as u8);
    }
    assert forall|j: int| 13 <= j < 21 implies hv_hwspec::lapic::access::read_allows(
        a,
        hv_hwspec::lapic::regs::Reg::Tmr((j - 13) as u8),
        x2apic,
        (#[trigger] s[j]) as u64,
    ) by {
        lemma_vector_word(a.ints.tmr, (j - 13) as u8);
    }
    assert forall|j: int| 22 <= j < 29 implies hv_hwspec::lapic::access::read_allows(
        a,
        hv_hwspec::lapic::regs::Reg::Irr((j - 21) as u8),
        x2apic,
        (#[trigger] s[j]) as u64,
    ) by {
        lemma_vector_word(a.ints.irr, (j - 21) as u8);
    }
    let w = word(a.ints.irr, 0, 32);
    lemma_vector_word(a.ints.irr, 0);
    assert(w | 0u32 == w) by (bit_vector);
    assert(hv_hwspec::lapic::access::read_allows(
        a,
        hv_hwspec::lapic::regs::Reg::Irr(0),
        x2apic,
        w as u64,
    ));
    assert forall|j: int| 32 <= j < 38 implies #[trigger] s[j] == a.lvt[j - 31] by {}
}

/// A VP `v` whose registers hold APIC side `l` as hv-spec's model reads them (`reads_side`), and
/// whose vLAPIC holds the IRR that `v`'s events give, as a side's that is tied to its events does,
/// has `l`'s vLAPIC as its APIC (hv-spec's `abi::apic::apic_of`), and `l`'s mode.
pub proof fn lemma_apic_of(v: Vp, l: LocalView)
    requires
        reads_side(v.regs, l),
        irr(v.events) == l.apic.ints.irr,
        vlapic_wf(l.apic),
    ensures
        apic_of(v) == l.apic,
        x2apic(v.regs) == apic_mode(l.base) is X2Apic,
{
    let (x, a) = (apic_of(v), l.apic);
    assert(stored(APIC_TPR) && stored(APIC_LDR) && stored(APIC_SVR) && stored(APIC_ESR) && stored(
        APIC_ICR,
    ) && stored(APIC_DFR) && stored(APIC_ERRORS));
    assert forall|u: int|
        #![trigger x.ints.isr[u]]
        #![trigger x.ints.tmr[u]]
        0 <= u < 256 implies x.ints.isr[u] == a.ints.isr[u] && x.ints.tmr[u] == a.ints.tmr[u] by {
        let n = (u / 32) as nat;
        assert(stored(APIC_ISR0 + n) && stored(APIC_TMR0 + n));
        lemma_word(a.ints.isr, n, 32);
        lemma_word(a.ints.tmr, n, 32);
        assert(32 * n + u % 32 == u);
    }
    assert forall|i: int| 1 <= i < 7 implies #[trigger] x.lvt[i] == a.lvt[i] by {
        assert(stored(APIC_LVT_TIMER + (i - 1) as nat));
    }
    assert(x.ints.isr =~= a.ints.isr);
    assert(x.ints.tmr =~= a.ints.tmr);
    assert(x.lvt =~= a.lvt);
    assert(x.ints == a.ints);
}

/// GetVpState's `APIC` state of a stage B VP `v` whose registers hold APIC side `l` as hv-spec's
/// model reads them (`reads_side`), and whose pending events are `l`'s, tied to its vLAPIC
/// (`tied_view`), is the one that the side reports at the same TSC `tsc` (`spec::reported`):
/// hv-spec's `abi::apic::state::state_of`.
pub proof fn lemma_state_of(v: Vp, l: LocalView, s: Seq<u32>, tsc: u64)
    requires
        reads_side(v.regs, l),
        v.events == l.events,
        tied_view(l),
        vlapic_wf(l.apic),
        reported(l, s, tsc),
    ensures
        s == state_of(v, tsc),
{
    lemma_apic_of(v, l);
    let (x2, nmi) = (apic_mode(l.base) is X2Apic, nmi_pending(l.events));
    lemma_words(l.apic, x2, nmi);
    let w = choose|w: Seq<u32>| #[trigger]
        state_allows(l.apic, x2, nmi, w) && s == with_timer(
            w,
            timer_words(l.apic, l.count, clock_of(l.rate, tsc)),
        );
    lemma_state_unique(l.apic, x2, nmi, w, words(l.apic, x2, nmi));
    assert(timer_clock(v.regs, tsc as nat) == clock_of(l.rate, tsc));
}

/// The flags that hv-vlapic loads from the eight words of `APIC` state `s` from `at` on
/// (`vector_set`) give word `k` back, as hv-spec's model writes it (`abi::apic::word`).
proof fn lemma_vector_set_word(s: Seq<u32>, at: int, k: u8)
    requires
        k < 8,
        0 <= at,
        at + 8 <= s.len(),
    ensures
        word(vector_set(s, at), k as nat, 32) == s[at + k],
{
    let (flags, x) = (vector_set(s, at), s[at + k]);
    lemma_vector_word(flags, k);
    assert((x as u64) >> 32u64 == 0) by (bit_vector);
    assert forall|j: u64| j < 32 implies #[trigger] hv_hwspec::bits::bit(x as u64, j) == flags[32
        * k + j] by {
        assert((32 * k + j) / 32 == k && (32 * k + j) % 32 == j);
    }
    lemma_word_unique(flags, k, word(flags, k as nat, 32) as u64, x as u64);
}

/// The ICR that hv-vlapic loads from an `APIC` state's words 30 and 31 (`loaded`) is the value
/// that hv-spec's `state_regs` writes for it.
proof fn lemma_icr(high: u32, low: u32)
    ensures
        (((high as u64) << 32u64) | low as u64) as int == high as int * 0x1_0000_0000 + low as int,
{
    let (h, l) = (high as u64, low as u64);
    assert(((h << 32u64) | l) == add(mul(h, 0x1_0000_0000), l)) by (bit_vector)
        requires
            h < 0x1_0000_0000,
            l < 0x1_0000_0000,
    ;
    assert(add(mul(h, 0x1_0000_0000), l) == h * 0x1_0000_0000 + l);
}

/// A VP `v` whose APIC is side `l`'s vLAPIC, in `l`'s mode, with its count and its timer's clock,
/// takes `APIC` state `s` in hv-spec's SetVpState (`abi::apic::state::state_valid`) exactly when
/// the side does (`spec::set`), both at TSC `tsc`: with the APIC enabled, hv-spec's checks are
/// hv-vlapic's clause for clause, and with it disabled, both take only the state that the VP
/// reports, with IRR bit 2 either way.
proof fn lemma_valid(v: Vp, l: LocalView, s: Seq<u32>, tsc: u64)
    requires
        apic_of(v) == l.apic,
        base(v.regs) == l.base,
        count(v.regs) == l.count,
        timer_clock(v.regs, tsc as nat) == clock_of(l.rate, tsc),
    ensures
        (set(l, s, tsc) is Some) == spec_valid(v, s, tsc),
{
    let u = untimed(s);
    if !enabled(v.regs) {
        let nmi = nmi_of(s);
        let x = s[21];
        assert((x & (1u32 << 2u32) != 0) == (x & 4u32 != 0)) by (bit_vector);
        assert(bit(s[21], 2) == nmi);
        lemma_words(l.apic, false, nmi);
        let w = words(l.apic, false, nmi);
        let t = timer_words(l.apic, l.count, clock_of(l.rate, tsc));
        if state_allows(l.apic, false, nmi, u) {
            lemma_state_unique(l.apic, false, nmi, u, w);
            assert(s =~= with_timer(w, timer_of(s)));
        }
        if s == with_timer(w, t) {
            assert(u =~= w);
            assert(timer_of(s) == t);
        }
    }
}

/// Stored APIC register `id` is one that an `APIC` state leaves as it is, in x2APIC mode (if `x2`)
/// or in xAPIC mode: the TPR, which the state leaves out, since it's CR8, and in x2APIC mode the
/// LDR and the DFR, which that mode doesn't read. hv-vlapic's load of the state keeps them
/// (`loaded`), and hv-spec's SetVpState writes the others (`abi::apic::state::state_regs`).
spec fn unloaded(id: RegId, x2: bool) -> bool {
    id == APIC_TPR || (x2 && (id == APIC_LDR || id == APIC_DFR))
}

/// Name `id` of the registers that hv-spec's SetVpState writes for `APIC` state `s` on a VP `v`
/// whose APIC is enabled (`abi::apic::state::state_regs`), as `abi::apic::kept` keeps them: they
/// hold each stored APIC register that the state doesn't leave (`unloaded`), as the state gives it
/// (`abi::apic::state::state_value`), the timer's count, which goes on with what the state's had
/// left (`abi::apic::state::restored`), IA32_TSC_DEADLINE, as 0, if the state changes the LVT timer
/// entry's mode, bits 18:17, and no other name.
proof fn lemma_kept_at(v: Vp, s: Seq<u32>, tsc: u64, id: RegId)
    requires
        enabled(v.regs),
    ensures
        ({
            let w = kept(state_regs(v, s, tsc));
            &&& w.contains_key(id) == if stored(id) {
                !unloaded(id, x2apic(v.regs))
            } else {
                count_name(id) || id == reg(name::TSC_DEADLINE) && bits(
                    lvt_entry(v.regs, 1) as u64,
                    18,
                    17,
                ) != bits(s[32] as u64, 18, 17)
            }
            &&& w.contains_key(id) ==> w[id] == if stored(id) {
                state_value(s, id)
            } else if count_name(id) {
                with_count(w, restored(timer_of(s), timer_clock(v.regs, tsc as nat)))[id]
            } else {
                0
            }
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

}

/// The value that hv-vlapic's load of `APIC` state `s` into registers `a` (`loaded`), in x2APIC
/// mode (if `x2`) or in xAPIC mode, gives stored APIC register `id`: `a`'s if the state leaves it
/// (`unloaded`), and otherwise the state's, as hv-spec's SetVpState writes it
/// (`abi::apic::state::state_value`).
proof fn lemma_loaded_value(a: Apic, x2: bool, s: Seq<u32>, id: RegId)
    requires
        stored(id),
        s.len() == 44,
    ensures
        value_of(loaded(a, x2, s), false, id) == if unloaded(id, x2) {
            value_of(a, false, id)
        } else {
            state_value(s, id)
        },
{
    if APIC_ISR0 <= id < APIC_ISR0 + 8 {
        lemma_vector_set_word(s, 5, (id - APIC_ISR0) as u8);
    } else if APIC_TMR0 <= id < APIC_TMR0 + 8 {
        lemma_vector_set_word(s, 13, (id - APIC_TMR0) as u8);
    } else if id == APIC_ICR {
        lemma_icr(s[30], s[31]);
    } else if APIC_LVT_TIMER <= id < APIC_LVT_TIMER + 6 {
        assert(loaded(a, x2, s).lvt[(id - APIC_LVT_TIMER + 1) as int] == s[32 + id
            - APIC_LVT_TIMER]);
    }
}

/// Registers `regs` with APIC side `l`'s in place of the APIC's names (`spec::side_regs`) hold the
/// names that they hold with side `m`'s, for sides with one IA32_APIC_BASE, one x2APIC ID and one
/// rate of the timer's clock, with the same value for each but the stored APIC registers,
/// IA32_TSC_DEADLINE, and the timer's count.
proof fn lemma_side_frame(regs: Regs, l: LocalView, m: LocalView, id: RegId)
    requires
        m.base == l.base,
        m.apic.x2apic_id == l.apic.x2apic_id,
        m.rate == l.rate,
    ensures
        side_regs(regs, l).contains_key(id) == side_regs(regs, m).contains_key(id),
        side_regs(regs, l).contains_key(id) && !stored(id) && !count_name(id) && id != reg(
            name::TSC_DEADLINE,
        ) ==> side_regs(regs, l)[id] == side_regs(regs, m)[id],
{
    broadcast use vstd::set_lib::range_set_properties;

    assert(apic_names().contains(id) ==> stored(id) || irr_word(id));
}

/// `lemma_state_regs` with the APIC enabled, at name `id`: side `m` loads `s` (`loaded`), and
/// SetVpState's registers over `side_regs(regs, l)` hold `id` as `side_regs(regs, m)` does. A
/// stored APIC register is the state's where SetVpState writes it (`lemma_kept_at`), as the load
/// takes it, and `l`'s elsewhere, as the load keeps it (`lemma_loaded_value`); IA32_TSC_DEADLINE
/// is 0 if the state changes the timer's mode, as `m`'s deadline then is, and `l`'s otherwise; the
/// timer's count goes on with what the state's had left, as `m`'s does, by one clock; and any other
/// name is as `side_regs(regs, l)` holds it (`lemma_side_frame`).
proof fn lemma_enabled_at(
    v: Vp,
    regs: Regs,
    l: LocalView,
    s: Seq<u32>,
    tsc: u64,
    m: LocalView,
    id: RegId,
)
    requires
        v.regs == side_regs(regs, l),
        enabled(v.regs),
        lvt_entry(v.regs, 1) == l.apic.lvt[1],
        s.len() == 44,
        m.apic == loaded(l.apic, x2apic(v.regs), s),
        m.base == l.base,
        m.deadline == deadline_after(l.apic, m.apic, l.deadline),
        m.count == restored(timer_of(s), clock_of(l.rate, tsc)),
        m.rate == l.rate,
    ensures
        ({
            let got = v.regs.union_prefer_right(kept(state_regs(v, s, tsc)));
            let want = side_regs(regs, m);
            &&& got.contains_key(id) == want.contains_key(id)
            &&& got.contains_key(id) ==> got[id] == want[id]
        }),
{
    lemma_side_regs(regs, l);
    lemma_side_regs(regs, m);
    assert(timer_clock(v.regs, tsc as nat) == clock_of(l.rate, tsc));
    lemma_kept_at(v, s, tsc, id);
    lemma_side_frame(regs, l, m, id);
    if stored(id) {
        lemma_loaded_value(l.apic, x2apic(v.regs), s, id);
    } else if id == reg(name::TSC_DEADLINE) {
        assert(m.apic.lvt[1] == s[32]);
    }
}

/// `lemma_state_regs` with the APIC enabled, name by name (`lemma_enabled_at`).
proof fn lemma_enabled_regs(v: Vp, regs: Regs, l: LocalView, s: Seq<u32>, tsc: u64, m: LocalView)
    requires
        v.regs == side_regs(regs, l),
        enabled(v.regs),
        lvt_entry(v.regs, 1) == l.apic.lvt[1],
        s.len() == 44,
        m.apic == loaded(l.apic, x2apic(v.regs), s),
        m.base == l.base,
        m.deadline == deadline_after(l.apic, m.apic, l.deadline),
        m.count == restored(timer_of(s), clock_of(l.rate, tsc)),
        m.rate == l.rate,
    ensures
        v.regs.union_prefer_right(kept(state_regs(v, s, tsc))) == side_regs(regs, m),
{
    let (got, want) = (v.regs.union_prefer_right(kept(state_regs(v, s, tsc))), side_regs(regs, m));
    assert forall|id: RegId| #[trigger]
        got.contains_key(id) == want.contains_key(id) && (got.contains_key(id) ==> got[id]
            == want[id]) by {
        lemma_enabled_at(v, regs, l, s, tsc, m, id);
    }
    assert(got =~= want);
}

/// `lemma_state_regs` with the APIC disabled: SetVpState writes no register that the VP stores,
/// and the side keeps its registers and its deadline.
proof fn lemma_disabled_regs(v: Vp, regs: Regs, l: LocalView, s: Seq<u32>, tsc: u64, m: LocalView)
    requires
        v.regs == side_regs(regs, l),
        !enabled(v.regs),
        m.apic == l.apic,
        m.base == l.base,
        m.deadline == l.deadline,
        m.count == l.count,
        m.rate == l.rate,
    ensures
        v.regs.union_prefer_right(kept(state_regs(v, s, tsc))) == side_regs(regs, m),
{
    assert(kept(state_regs(v, s, tsc)) =~= Map::empty());
    assert(v.regs.union_prefer_right(kept(state_regs(v, s, tsc))) =~= v.regs);
}

/// The registers that hv-spec's SetVpState leaves once it writes `APIC` state `s`'s registers
/// (`abi::apic::state::state_regs`, as `abi::apic::kept` keeps them) over a VP's `side_regs(regs,
/// l)`, when the side takes `s`, are `side_regs` of the side that it leaves.
proof fn lemma_state_regs(v: Vp, regs: Regs, l: LocalView, s: Seq<u32>, tsc: u64)
    requires
        v.regs == side_regs(regs, l),
        apic_of(v) == l.apic,
        base(v.regs) == l.base,
        set(l, s, tsc) is Some,
    ensures
        v.regs.union_prefer_right(kept(state_regs(v, s, tsc))) == side_regs(
            regs,
            set(l, s, tsc)->Some_0,
        ),
{
    let m = set(l, s, tsc)->Some_0;
    if enabled(v.regs) {
        assert(lvt_entry(v.regs, 1) == l.apic.lvt[1]);
        lemma_enabled_regs(v, regs, l, s, tsc, m);
    } else {
        lemma_disabled_regs(v, regs, l, s, tsc, m);
    }
}

/// The pending events that hv-spec's SetVpState leaves once it writes `APIC` state `s`'s registers
/// (`abi::apic::set_irr`, after `abi::latched::write`) are the side's once it takes `s`
/// (`spec::state_events`), for a VP whose events are side `l`'s, tied to its vLAPIC, with no PIC's
/// event: the state's IRR words replace the events of their vectors with the VMM's, and IRR bit 2
/// is the pending NMI, in both.
proof fn lemma_state_irr(v: Vp, l: LocalView, s: Seq<u32>, tsc: u64)
    requires
        v.events == l.events,
        apic_of(v) == l.apic,
        base(v.regs) == l.base,
        count(v.regs) == l.count,
        timer_clock(v.regs, tsc as nat) == clock_of(l.rate, tsc),
        tied_view(l),
        set(l, s, tsc) is Some,
    ensures
        set_irr(latched::write(v.events, state_regs(v, s, tsc)), state_regs(v, s, tsc)) == set(
            l,
            s,
            tsc,
        )->Some_0.events,
{
    broadcast use vstd::set::Set::lemma_map_by_contains;
    broadcast use vstd::set_lib::range_set_properties;

    reveal(latched::write);
    let (m, w) = (set(l, s, tsc)->Some_0, state_regs(v, s, tsc));
    lemma_valid(v, l, s, tsc);
    assert(w.contains_key(reg(name::LATCHED_INIT_SIPI)) && w[reg(name::LATCHED_INIT_SIPI)] == 0);
    assert(latched::write(v.events, w) =~= unlatched(l.events));
    // Every IRR word is written, so the vectors that the words hold are the written ones.
    assert forall|u: nat| #[trigger] written_vector(w, u) == (u == 2 || 16 <= u < 256) by {
        if u < 256 {
            assert(irr_word(APIC_IRR0 + u / 32));
        }
    }
    // The IRR that the side leaves is the state's, from vector 16 on, and IRR bit 2 its NMI.
    assert forall|u: nat| 16 <= u < 256 implies #[trigger] m.apic.ints.irr[u as int] == flag(
        w,
        APIC_IRR0,
        u,
    ) by {
        let k = u / 32;
        let x = s[(21 + k) as int];
        assert(irr_word(APIC_IRR0 + k));
        assert(w.contains_key(APIC_IRR0 + k) && w[APIC_IRR0 + k] == x as int);
        assert(flag(w, APIC_IRR0, u) == bit(x, u % 32));
        if enabled(v.regs) {
            assert(m.apic.ints.irr[u as int] == vector_set(s, 21)[u as int]);
            assert(vector_set(s, 21)[u as int] == hv_hwspec::bits::bit(x as u64, (u % 32) as u64));
            lemma_bit_wide(x, (u % 32) as u64);
            assert(bit(x, ((u % 32) as u64) as nat) == bit(x, u % 32));
        } else {
            let a = l.apic;
            assert(m.apic == a);
            lemma_word(a.ints.irr, k, 32);
            assert(32 * k + u % 32 == u);
            assert(bit(word(a.ints.irr, k, 32), u % 32) == a.ints.irr[u as int]);
            if k == 0 {
                // The first word's bit 2, the NMI's, isn't a vector's from 16 on.
                let (y, j) = (word(a.ints.irr, 0, 32), u as u32);
                assert(x == y | 4u32 || x == y | 0u32);
                assert(((y | 4u32) & (1u32 << j) != 0) == (y & (1u32 << j) != 0) && y | 0u32 == y)
                    by (bit_vector)
                    requires
                        16 <= j < 32,
                ;
            } else {
                assert(x == word(a.ints.irr, k, 32));
            }
        }
    }
    assert(flag(w, APIC_IRR0, 2) == nmi_of(s)) by {
        let x = s[21];
        assert(irr_word(APIC_IRR0));
        assert((x & (1u32 << 2u32) != 0) == (x & 4u32 != 0)) by (bit_vector);
    }
    let after = set_irr(latched::write(v.events, w), w);
    assert forall|e: Event| #[trigger] after.contains(e) == m.events.contains(e) by {
        let u = e.vector;
        assert(written_vector(w, u) == (u == 2 || 16 <= u < 256));
        if u < 256 {
            assert(Set::<nat>::range(0, 256).contains(u));
        }
        if 16 <= u < 256 {
            assert(Set::<nat>::range(16, 256).contains(u));
            assert(m.apic.ints.irr[u as int] == flag(w, APIC_IRR0, u));
        }
        if l.events.contains(e) {
            assert(!(e.source is Pic));
        }
    }
    assert(after =~= m.events);
}

/// SetVpState's `APIC` state `s` on a stage B VP `v` whose registers are `regs` with APIC side
/// `l`'s in place of the APIC's names (`regs::spec::side_regs`), and whose pending events are
/// `l`'s, tied to its vLAPIC (`tied_view`), both at TSC `tsc`: the side takes `s` exactly when
/// hv-spec's SetVpState does (`abi::apic::state::state_valid`), and then leaves the VP as hv-spec's
/// SetVpState of the state's registers does (`abi::apic::state::state_regs`, hv-partition's
/// `apic_written`): `regs` with the new side's in place of the APIC's names, the new side's events,
/// and its own activity.
pub proof fn lemma_state_set(v: Vp, regs: Regs, l: LocalView, s: Seq<u32>, tsc: u64)
    requires
        v.regs == side_regs(regs, l),
        v.events == l.events,
        tied_view(l),
        vlapic_wf(l.apic),
    ensures
        (set(l, s, tsc) is Some) == spec_valid(v, s, tsc),
        set(l, s, tsc) matches Some(m) ==> apic_written(v, state_regs(v, s, tsc), v.activity) == (
        Vp { regs: side_regs(regs, m), events: m.events, ..v }),
{
    lemma_side_regs(regs, l);
    lemma_holds_reads(v.regs, l);
    lemma_apic_of(v, l);
    assert(base(v.regs) == l.base);
    assert(timer_clock(v.regs, tsc as nat) == clock_of(l.rate, tsc));
    lemma_valid(v, l, s, tsc);
    if set(l, s, tsc) is Some {
        lemma_state_regs(v, regs, l, s, tsc);
        lemma_state_irr(v, l, s, tsc);
    }
}

/// SetVpState on a setup VP whose registers read as its APIC side, even where an absent register
/// reads at its power-up value. With the VP's events tied to the side's, they accept the same
/// state, and a successful write preserves that tie, the activity, and all non-APIC registers.
pub proof fn lemma_setup_state_set(v: Vp, l: LocalView, s: Seq<u32>, tsc: u64)
    requires
        reads_side(v.regs, l),
        v.events == l.events,
        v.activity == l.activity,
        tied_view(l),
        vlapic_wf(l.apic),
    ensures
        (set(l, s, tsc) is Some) == spec_valid(v, s, tsc),
        set(l, s, tsc) matches Some(m) ==> {
            let after = apic_written(v, state_regs(v, s, tsc), v.activity);
            &&& reads_side(after.regs, m)
            &&& after.events == m.events
            &&& after.activity == m.activity
            &&& forall|id: RegId| #[trigger]
                after.regs.contains_key(id) && !side_name(id) ==> v.regs.contains_key(id)
                    && after.regs[id] == v.regs[id]
            &&& forall|id: RegId| #[trigger]
                v.regs.contains_key(id) && !side_name(id) ==> after.regs.contains_key(id)
        },
{
    let full = Vp { regs: side_regs(v.regs, l), ..v };
    lemma_side_regs(v.regs, l);
    lemma_holds_reads(full.regs, l);
    lemma_alike(v.regs, full.regs, l);
    lemma_apic_of(v, l);
    lemma_apic_of(full, l);
    assert(stored(APIC_LVT_TIMER));
    let w = state_regs(v, s, tsc);
    assert(w == state_regs(full, s, tsc));
    lemma_state_set(full, v.regs, l, s, tsc);
    if let Some(m) = set(l, s, tsc) {
        let after = apic_written(v, w, v.activity);
        lemma_side_regs(v.regs, m);
        lemma_holds_reads(side_regs(v.regs, m), m);
        lemma_alike_union(v.regs, full.regs, kept(w));
        lemma_alike(side_regs(v.regs, m), after.regs, m);
        assert forall|id: RegId| #[trigger] kept(w).contains_key(id) implies side_name(id) by {
            broadcast use vstd::set_lib::range_set_properties;

        }
    }
}

} // verus!
