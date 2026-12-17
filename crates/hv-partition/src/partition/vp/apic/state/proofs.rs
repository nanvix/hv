// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::state::{state_ids, state_regs};
use hv_spec::abi::apic::{checked, folded_name, kept, set_irr};
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::encode::{dwords, le_bytes};
use hv_spec::hypercall::vp::{
    idle_child_vp, own_regs, page_registers, read_regs, set_page, tsc_register, unlatched,
    values_valid,
};
use hv_spec::hypercall::{Call, Output, output, valid};
use hv_spec::prim::{Regs, VpRef};
use hv_spec::state::{HypercallPage, State, Vp};
use vstd::prelude::*;

use super::super::super::page::dirty_name;
use super::super::super::spec::{dirty_list, lists, page_taken};
use crate::ports::Vps;
use crate::ports::fold::{lemma_set_state, lemma_state_folded};
use crate::ports::spec::apic_written;
use crate::ports::vps::{GUEST_OS_ID, HYPERCALL, INTERRUPT_STATE, REFERENCE_TSC, TSC};

verus! {

/// The bytes of `w`, lowest first, are hv-spec's 4 little-endian bytes of `w`.
proof fn lemma_le_u32_bytes(w: u32)
    ensures
        seq![w as u8, (w >> 8u32) as u8, (w >> 16u32) as u8, (w >> 24u32) as u8] == le_bytes(
            w as nat,
            4,
        ),
{
    reveal_with_fuel(le_bytes, 5);
    assert(w as u8 == (w % 256) as u8) by (bit_vector);
    assert((w >> 8u32) as u8 == (w / 256 % 256) as u8) by (bit_vector);
    assert((w >> 16u32) as u8 == (w / 256 / 256 % 256) as u8) by (bit_vector);
    assert((w >> 24u32) as u8 == (w / 256 / 256 / 256 % 256) as u8) by (bit_vector);
    assert(seq![w as u8, (w >> 8u32) as u8, (w >> 16u32) as u8, (w >> 24u32) as u8] =~= le_bytes(
        w as nat,
        4,
    ));
}

/// Bytes `before`, which start with the bytes of the first `k` dwords of `words` (hv-spec's
/// `abi::encode::dwords`), once dword `k`'s bytes, lowest first, are written after them, start
/// with the bytes of the first `k + 1`.
pub(super) proof fn lemma_dwords_step(words: Seq<u32>, k: int, before: Seq<u8>, after: Seq<u8>)
    requires
        0 <= k < words.len(),
        4 * k + 4 <= before.len(),
        before.take(4 * k) == dwords(words.take(k)),
        after == before.update(4 * k, words[k] as u8).update(
            4 * k + 1,
            (words[k] >> 8u32) as u8,
        ).update(4 * k + 2, (words[k] >> 16u32) as u8).update(4 * k + 3, (words[k] >> 24u32) as u8),
    ensures
        after.len() == before.len(),
        after.take(4 * k + 4) == dwords(words.take(k + 1)),
{
    let w = words[k];
    lemma_le_u32_bytes(w);
    assert(words.take(k + 1).drop_last() =~= words.take(k));
    assert(after.take(4 * k) =~= before.take(4 * k));
    assert(after.take(4 * k + 4) =~= after.take(4 * k) + seq![
        w as u8,
        (w >> 8u32) as u8,
        (w >> 16u32) as u8,
        (w >> 24u32) as u8,
    ]);
}

/// GetVpState of the `APIC` state's registers (hv-spec's `abi::apic::state::state_ids`) of VP `v`
/// in `s`, with the register page's dirty fields `dirty`, has hv-spec's reads of them as its
/// output: they hold no TSC.
pub(super) proof fn lemma_state_out(s: State, v: VpRef, dirty: Regs)
    ensures
        output(
            s,
            Call::GetVpState { vp: v, ids: state_ids(), dirty },
            Output::State { regs: read_regs(s, v, state_ids(), dirty) },
        ),
{
    reveal(tsc_register);
    assert(!state_ids().contains(tsc_register()));
}

/// The register page's dirty fields `changed`, which name distinct fields of the page, are a list
/// that the register writes take (`spec::lists`), with no input pairs.
pub(super) proof fn lemma_state_lists<V: Vps>(changed: Seq<(u32, u128)>)
    requires
        forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
        dirty_list(changed),
    ensures
        V::known(INTERRUPT_STATE as nat),
        INTERRUPT_STATE != TSC,
        lists::<V>(Seq::empty(), changed),
{
    assert(known_register(INTERRUPT_STATE as nat));
    assert forall|k: int| #![trigger changed[k]] 0 <= k < changed.len() implies V::known(
        changed[k].0 as nat,
    ) && changed[k].0 != TSC && changed[k].0 != INTERRUPT_STATE && changed[k].0
        != name::PENDING_INTERRUPTION.0 by {
        assert(dirty_name(changed[k].0 as nat));
        assert(known_register(changed[k].0 as nat));
    }
}

/// A stage B SetVpState, on idle VP `v` in `lin`, of `APIC` state `s`'s registers over the
/// registers `t` that it takes from the register page (`spec::page_taken`), which the VP may hold:
/// the call is valid, with no output, since its validity checks `t` alone, the state's registers
/// being names that the decoding folds (`abi::apic::checked`). Its registers hold no TSC, and none
/// of the hypercall page's, which it keeps.
pub(super) proof fn lemma_state_set(lin: State, v: VpRef, s: Seq<u32>, t: Regs)
    requires
        idle_child_vp(lin, v),
        lin.partitions[v.partition].apic,
        page_taken(t),
        values_valid(lin.vp(v), t),
    ensures
        ({
            let (vp, w) = (lin.vp(v), state_regs(lin.vp(v), s));
            let regs = t.union_prefer_right(w);
            let call = Call::SetVpState { vp: v, regs, activity: vp.activity };
            &&& valid(lin, call)
            &&& output(lin, call, Output::None)
            &&& !regs.contains_key(TSC as nat)
            &&& forall|page: HypercallPage| #[trigger] set_page(page, regs) == page
        }),
{
    reveal(tsc_register);
    let (vp, w) = (lin.vp(v), state_regs(lin.vp(v), s));
    let regs = t.union_prefer_right(w);
    lemma_state_folded(vp, s);
    assert(checked(true, regs) =~= t);
    // Neither the TSC nor the synthetic MSRs' registers are names that the decoding folds.
    assert(!folded_name(TSC as nat));
    assert(!folded_name(HYPERCALL as nat) && page_registers().contains(HYPERCALL as nat));
    assert(!folded_name(GUEST_OS_ID as nat) && page_registers().contains(GUEST_OS_ID as nat));
    assert(!folded_name(REFERENCE_TSC as nat) && page_registers().contains(REFERENCE_TSC as nat));
}

/// The VP that the APIC side's write of `APIC` state `s`'s registers on VP `vp`
/// (`ports::spec::apic_written`) and then the record's write of the registers `t` that the call
/// takes from the register page (`spec::page_taken`) leave is hv-spec's SetVpState of them
/// (`ports::fold::lemma_set_state`).
pub(super) proof fn lemma_state_written(vp: Vp, s: Seq<u32>, t: Regs)
    requires
        page_taken(t),
    ensures
        ({
            let w = state_regs(vp, s);
            let regs = t.union_prefer_right(w);
            let y = apic_written(vp, w, vp.activity);
            Vp {
                regs: y.regs.union_prefer_right(t.remove(TSC as nat).remove_keys(page_registers())),
                ..y
            } == Vp {
                regs: vp.regs.union_prefer_right(own_regs(kept(regs)).remove(tsc_register())),
                activity: vp.activity,
                events: set_irr(unlatched(vp.events, regs), regs),
                ..vp
            }
        }),
{
    reveal(tsc_register);
    let w = state_regs(vp, s);
    lemma_state_folded(vp, s);
    lemma_set_state(vp, w, vp.activity, t, Map::empty());
    assert(w.union_prefer_right(Map::empty()) =~= w);
    assert(t.union_prefer_right(Map::empty()) =~= t);
}

} // verus!
