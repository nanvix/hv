// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's `APIC` state in hv-spec's terms. A VP whose registers hold its APIC side as
//! hv-spec's model reads them (`regs::spec::reads_side`), and whose pending events are the side's,
//! has the side's vLAPIC as its APIC (`lemma_apic_of`, hv-spec's `abi::apic::apic_of`), so the
//! state that the side reports (`spec::reported`) is the one that hv-spec's GetVpState writes
//! (`lemma_state_of`, `abi::apic::state::state_of`): hv-spec's dwords (`state::words`) are a state
//! that hv-vlapic's registers report (`lemma_words`), which report only one.

use vstd::prelude::*;

use hv_hwspec::apic::logical_id;
use hv_hwspec::lapic::access::{Apic, LVT_MASK, vector_word};
use hv_hwspec::lapic::mode::apic_wf;
use hv_hwspec::msr::apic_mode;
use hv_spec::abi::apic::proofs::lemma_word;
use hv_spec::abi::apic::state::{state_of, words};
use hv_spec::abi::apic::{
    APIC_DFR, APIC_ERRORS, APIC_ESR, APIC_ICR, APIC_ISR0, APIC_LDR, APIC_LVT_TIMER, APIC_SVR,
    APIC_TMR0, APIC_TPR, VERSION, apic_of, bit, irr, nmi_pending, stored, word, x2apic,
};
use hv_spec::prim::RegId;
use hv_spec::state::Vp;
use hv_vlapic::registers::proofs::{lemma_logical_id, lemma_reads};
use hv_vlapic::registers::state::proofs::lemma_state_unique;
use hv_vlapic::registers::state::spec::state_allows;

use super::spec::reported;
use crate::apic::history::LocalView;
use crate::apic::plan::spec::tied_view;
use crate::apic::regs::spec::{holds_side, reads_side};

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
        assert(((w as u64) & (1u64 << j) != 0) == (w & (1u32 << (j as u32)) != 0)) by (bit_vector)
            requires
                j < 32,
        ;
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
/// (`tied_view`), is the one that the side reports (`spec::reported`): hv-spec's
/// `abi::apic::state::state_of`.
pub proof fn lemma_state_of(v: Vp, l: LocalView, s: Seq<u32>)
    requires
        reads_side(v.regs, l),
        v.events == l.events,
        tied_view(l),
        vlapic_wf(l.apic),
        reported(l, s),
    ensures
        s == state_of(v),
{
    lemma_apic_of(v, l);
    let (x2, nmi) = (apic_mode(l.base) is X2Apic, nmi_pending(l.events));
    lemma_words(l.apic, x2, nmi);
    lemma_state_unique(l.apic, x2, nmi, s, state_of(v));
}

} // verus!
