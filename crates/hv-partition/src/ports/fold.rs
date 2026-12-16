// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-spec's fold of a stage B SetVpRegisters (`decode::vp::folded`) split into the APIC side's
//! fold (`spec::apic_fold`) and the record's entries (`spec::record_valid`, `spec::record_regs`)
//! (`lemma_folded`): an entry for the APIC side reads only the APIC's registers of the VP that the
//! earlier entries left, and its CPUID, an entry for the record reads only the CPUID
//! (`abi::value_valid`), and the record's names aren't among those that the side's entries write
//! (`abi::apic::folded_name`).
//!
//! hv-spec's stage B SetVpState splits the same way (`lemma_set_state`): the APIC side's write
//! (`spec::apic_written`), then the record's registers over it. Only the side's writes name the
//! IRR's words or drop the latched INIT and SIPI (`lemma_unlatched`), and the `APIC` state's
//! registers are all names that the side folds (`lemma_state_folded`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::state::state_regs;
use hv_spec::abi::apic::{
    APIC_BLOB, APIC_IRR0, APIC_ISR0, APIC_TMR0, apic_names, apic_of, base_effect, folded_name,
    irr_word, kept, set_irr, stored,
};
use hv_spec::abi::decode::le_u32;
use hv_spec::abi::decode::le_u128;
use hv_spec::abi::decode::vp::{apic_entry, folded, origin_takes};
use hv_spec::abi::registers::pending_external;
use hv_spec::abi::registers::proofs::lemma_origin_valid;
use hv_spec::abi::{reg, reg_value};
use hv_spec::hypercall::vp::{own_regs, page_registers, tsc_register, unlatched};
use hv_spec::prim::{RegId, Regs};
use hv_spec::state::{Activity, Event, Vp};

use super::spec::{
    apic_fold, apic_held, apic_written, origin_after, origins_valid, record_regs, record_valid,
    stage_b_name,
};

verus! {

/// The names that `abi::apic::regs_of` writes are the APIC's stored ones and the IRR's words, all
/// of them names that the fold writes.
proof fn lemma_apic_names(id: RegId)
    ensures
        apic_names().contains(id) == (stored(id) || irr_word(id)),
{
    broadcast use vstd::set_lib::range_set_properties;

}

/// A record's register, one of a stage B VP's that the APIC side doesn't hold, isn't one that the
/// side's entries write.
proof fn lemma_record_name(n: nat)
    requires
        stage_b_name(n),
        !apic_held(n),
    ensures
        !folded_name(n),
{
}

/// The APIC side's fold writes only names that it folds (`abi::apic::folded_name`), never
/// `APIC_BLOB`.
pub proof fn lemma_apic_fold_names(v: Vp, entries: Seq<(u32, u128)>, k: nat)
    requires
        k <= entries.len(),
    ensures
        apic_fold(v, entries, k) matches Some((w, _)) ==> forall|id: RegId| #[trigger]
            w.contains_key(id) ==> folded_name(id) && id != APIC_BLOB,
    decreases k,
{
    if k > 0 {
        lemma_apic_fold_names(v, entries, (k - 1) as nat);
        if let Some((w, act)) = apic_fold(v, entries, (k - 1) as nat) {
            let (n, value) = entries[k - 1];
            let cur = Vp { regs: v.regs.union_prefer_right(w), ..v };
            if apic_held(n as nat) && n == name::APIC_BASE.0 && 0 <= value
                < 0x1_0000_0000_0000_0000 {
                let effect = base_effect(cur, value as u64);
                assert forall|id: RegId| #[trigger] effect.contains_key(id) implies folded_name(id)
                    && id != APIC_BLOB by {
                    lemma_apic_names(id);
                }
            }
        }
    }
}

/// The record's registers that the entries write are none that the APIC side's entries write.
pub proof fn lemma_record_regs(entries: Seq<(u32, u128)>, k: nat)
    requires
        k <= entries.len(),
        forall|j: int| 0 <= j < k ==> stage_b_name(#[trigger] entries[j].0 as nat),
    ensures
        forall|id: RegId| #[trigger] record_regs(entries, k).contains_key(id) ==> !folded_name(id),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        lemma_record_regs(entries, j);
        let (n, value) = entries[j as int];
        if apic_held(n as nat) {
            assert(record_regs(entries, k) == record_regs(entries, j));
        } else if n == name::PENDING_INTERRUPTION.0 {
            lemma_record_name(n as nat);
            assert(record_regs(entries, k) == record_regs(entries, j).insert(
                n as nat,
                value as int,
            ).insert(reg(name::PENDING_INTERRUPTION_ORIGIN), 0));
        } else {
            lemma_record_name(n as nat);
            assert(record_regs(entries, k) == record_regs(entries, j).insert(
                n as nat,
                value as int,
            ));
        }
    }
}

/// VPs whose registers agree on the APIC's stored names and `InitialApicId`, with the same
/// events, have the same APIC (`abi::apic::apic_of`).
proof fn lemma_apic_of(x: Vp, y: Vp)
    requires
        x.events == y.events,
        forall|id: RegId|
            #![trigger x.regs.contains_key(id)]
            #![trigger y.regs.contains_key(id)]
            stored(id) || id == reg(name::INITIAL_APIC_ID) ==> x.regs.contains_key(id)
                == y.regs.contains_key(id) && (x.regs.contains_key(id) ==> x.regs[id]
                == y.regs[id]),
    ensures
        apic_of(x) == apic_of(y),
{
    let (a, b) = (apic_of(x), apic_of(y));
    assert(stored(hv_spec::abi::apic::APIC_TPR) && stored(hv_spec::abi::apic::APIC_LDR) && stored(
        hv_spec::abi::apic::APIC_SVR,
    ) && stored(hv_spec::abi::apic::APIC_ESR) && stored(hv_spec::abi::apic::APIC_ICR) && stored(
        hv_spec::abi::apic::APIC_DFR,
    ) && stored(hv_spec::abi::apic::APIC_ERRORS));
    assert forall|v: int|
        #![trigger a.ints.isr[v]]
        #![trigger a.ints.tmr[v]]
        0 <= v < 256 implies a.ints.isr[v] == b.ints.isr[v] && a.ints.tmr[v] == b.ints.tmr[v] by {
        assert(stored(APIC_ISR0 + (v as nat) / 32) && stored(APIC_TMR0 + (v as nat) / 32));
    }
    assert forall|i: int| 1 <= i < 7 implies #[trigger] a.lvt[i] == b.lvt[i] by {
        assert(stored(hv_spec::abi::apic::APIC_LVT_TIMER + (i - 1) as nat));
    }
    assert(a.ints.isr =~= b.ints.isr);
    assert(a.ints.tmr =~= b.ints.tmr);
    assert(a.lvt =~= b.lvt);
    assert(a.ints == b.ints);
}

/// An entry for the APIC side (`apic_held`) writes, over the record's writes `r` too, what it
/// writes without them, and keeps `r`: it reads only the APIC's registers of the VP that the
/// earlier entries left, which `r` doesn't name, and writes only names that `r` doesn't name.
proof fn lemma_entry(v: Vp, w: Regs, r: Regs, act: Activity, id: RegId, value: int)
    requires
        apic_held(id),
        forall|n: RegId| #[trigger] w.contains_key(n) ==> folded_name(n) && n != APIC_BLOB,
        forall|n: RegId| #[trigger] r.contains_key(n) ==> !folded_name(n),
    ensures
        apic_entry(
            Vp { regs: v.regs.union_prefer_right(w.union_prefer_right(r)), ..v },
            w.union_prefer_right(r),
            act,
            id,
            value,
        ) == match apic_entry(Vp { regs: v.regs.union_prefer_right(w), ..v }, w, act, id, value) {
            Some((w2, a2)) => Some((w2.union_prefer_right(r), a2)),
            None => None,
        },
{
    let (all, apic) = (
        Vp { regs: v.regs.union_prefer_right(w.union_prefer_right(r)), ..v },
        Vp { regs: v.regs.union_prefer_right(w), ..v },
    );
    let wr = w.union_prefer_right(r);
    // The APIC's registers of the two VPs agree: the record's writes name none of them.
    assert(folded_name(reg(name::APIC_BASE)) && folded_name(reg(name::INITIAL_APIC_ID)));
    assert forall|n: RegId|
        #![trigger all.regs.contains_key(n)]
        #![trigger apic.regs.contains_key(n)]
        stored(n) || n == reg(name::APIC_BASE) || n == reg(
            name::INITIAL_APIC_ID,
        ) implies all.regs.contains_key(n) == apic.regs.contains_key(n) && (apic.regs.contains_key(
        n,
    ) ==> all.regs[n] == apic.regs[n]) by {
        assert(!r.contains_key(n));
    }
    lemma_apic_of(all, apic);
    if id == reg(name::APIC_BASE) && 0 <= value < 0x1_0000_0000_0000_0000 {
        let effect = base_effect(apic, value as u64);
        assert(base_effect(all, value as u64) == effect);
        assert forall|n: RegId| #[trigger] effect.contains_key(n) implies !r.contains_key(n) by {
            lemma_apic_names(n);
        }
        assert(wr.union_prefer_right(effect).insert(id, value) =~= w.union_prefer_right(
            effect,
        ).insert(id, value).union_prefer_right(r));
    } else if id == reg(name::CR8) {
        assert(stored(hv_spec::abi::apic::APIC_TPR));
        assert(wr.insert(hv_spec::abi::apic::APIC_TPR, value * 16) =~= w.insert(
            hv_spec::abi::apic::APIC_TPR,
            value * 16,
        ).union_prefer_right(r));
    } else if id == reg(name::TSC_DEADLINE) {
        assert(stored(hv_spec::abi::apic::APIC_LVT_TIMER));
        assert(wr.insert(id, value) =~= w.insert(id, value).union_prefer_right(r));
    } else {
        assert(folded_name(id));
        assert(wr.insert(id, value) =~= w.insert(id, value).union_prefer_right(r));
    }
}

/// hv-spec's stage B fold of SetVpRegisters' first `n` entries, which page `p` holds after its
/// 16-byte header as `entries`, by name and value, each naming one of the VP's registers, splits
/// into the APIC side's fold (`spec::apic_fold`) and the record's entries: it fails exactly when
/// one of them does, and otherwise writes the APIC side's writes and the record's
/// (`spec::record_regs`), and leaves the activity that the side's fold leaves.
pub proof fn lemma_folded(v: Vp, p: Seq<u8>, entries: Seq<(u32, u128)>, n: nat)
    requires
        n <= entries.len(),
        forall|k: int|
            0 <= k < n ==> #[trigger] entries[k] == (
                le_u32(p, 16 + 32 * k),
                le_u128(p, 16 + 32 * k + 16),
            ),
        forall|k: int| 0 <= k < n ==> stage_b_name(#[trigger] entries[k].0 as nat),
    ensures
        folded(v, p, n) == if record_valid(v, entries, n) {
            match apic_fold(v, entries, n) {
                Some((w, act)) => Some((w.union_prefer_right(record_regs(entries, n)), act)),
                None => None,
            }
        } else {
            None
        },
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_folded(v, p, entries, k);
        lemma_apic_fold_names(v, entries, k);
        lemma_record_regs(entries, k);
        let (id, value) = entries[k as int];
        assert(entries[k as int] == (
            le_u32(p, 16 + 32 * (k as int)),
            le_u128(p, 16 + 32 * (k as int) + 16),
        ));
        assert(record_valid(v, entries, n) == (record_valid(v, entries, k) && (apic_held(id as nat)
            || id == name::PENDING_INTERRUPTION_ORIGIN.0 || hv_spec::abi::value_valid(
            v,
            id as nat,
            value as int,
        )) && (id == name::PENDING_INTERRUPTION_ORIGIN.0 ==> value == 0 || value == 1
            && pending_external(
            reg_value(
                v.regs.union_prefer_right(record_regs(entries, k)),
                reg(name::PENDING_INTERRUPTION),
            ),
        )))) by {
            reveal(origins_valid);
            if record_valid(v, entries, n) {
                assert(entries[k as int].0 == id);
            }
        }
        if record_valid(v, entries, k) {
            if let Some((w, act)) = apic_fold(v, entries, k) {
                let r = record_regs(entries, k);
                if apic_held(id as nat) {
                    lemma_entry(v, w, r, act, id as nat, value as int);
                } else if id == name::PENDING_INTERRUPTION.0 {
                    let o = reg(name::PENDING_INTERRUPTION_ORIGIN);
                    assert(r.insert(id as nat, value as int).insert(o, 0) == record_regs(
                        entries,
                        n,
                    ));
                    assert(w.union_prefer_right(r).insert(id as nat, value as int).insert(o, 0)
                        =~= w.union_prefer_right(r.insert(id as nat, value as int).insert(o, 0)));
                } else {
                    if id == name::PENDING_INTERRUPTION_ORIGIN.0 {
                        // The origin reads the pending interruption as the record's entries left
                        // it: the side's writes don't name it.
                        let pi = reg(name::PENDING_INTERRUPTION);
                        let cur = Vp {
                            regs: v.regs.union_prefer_right(w.union_prefer_right(r)),
                            ..v
                        };
                        assert(!folded_name(pi) && !w.contains_key(pi));
                        assert(reg_value(cur.regs, pi) == reg_value(
                            v.regs.union_prefer_right(r),
                            pi,
                        ));
                        lemma_origin_valid(v.cpuid, value as int);
                        assert(origin_takes(cur, value as int) == (value == 0 || value == 1
                            && pending_external(reg_value(cur.regs, pi)))) by {
                            reveal(origin_takes);
                        }
                    }
                    assert(r.insert(id as nat, value as int) == record_regs(entries, n));
                    assert(w.union_prefer_right(r).insert(id as nat, value as int)
                        =~= w.union_prefer_right(r.insert(id as nat, value as int)));
                }
            }
        }
    } else {
        reveal(origins_valid);
    }
}

/// The PIC origin that SetVpRegisters' first `k` entries leave (`spec::origin_after`), once VP
/// `v`'s checks of them pass (`spec::origins_valid`), is 0, or 1 over an external interrupt from
/// vector 16 in the pending interruption that the record's entries leave (`spec::record_regs`): no
/// entry for the pending interruption follows the origin's.
pub proof fn lemma_origin_after(v: Vp, entries: Seq<(u32, u128)>, k: nat)
    requires
        k <= entries.len(),
        origins_valid(v, entries, k),
    ensures
        origin_after(entries, k) matches Some(value) ==> value == 0 || value == 1
            && pending_external(
            reg_value(
                v.regs.union_prefer_right(record_regs(entries, k)),
                reg(name::PENDING_INTERRUPTION),
            ),
        ),
    decreases k,
{
    if k > 0 {
        let j = (k - 1) as nat;
        let pi = reg(name::PENDING_INTERRUPTION);
        let (n, value) = entries[j as int];
        assert(origins_valid(v, entries, j)) by {
            reveal(origins_valid);
        }
        lemma_origin_after(v, entries, j);
        if n != name::PENDING_INTERRUPTION.0 {
            // An entry for another register keeps the pending interruption.
            assert(reg_value(v.regs.union_prefer_right(record_regs(entries, k)), pi) == reg_value(
                v.regs.union_prefer_right(record_regs(entries, j)),
                pi,
            ));
            if n == name::PENDING_INTERRUPTION_ORIGIN.0 {
                reveal(origins_valid);
                assert(entries[j as int].0 == n);
            }
        }
    }
}

/// hv-spec's `unlatched` drops the latched INIT and SIPI of `events` for registers `regs` as it
/// does for `w`, when both or neither name the internal activity state, and likewise the `APIC`
/// state (`abi::apic::APIC_BLOB`): only those writes drop them (`hypercall::vp::clears_latches`).
/// A stage B write's record registers name neither, so it drops them with or without them.
pub proof fn lemma_unlatched(events: Set<Event>, regs: Regs, w: Regs)
    requires
        regs.contains_key(reg(name::INTERNAL_ACTIVITY_STATE)) == w.contains_key(
            reg(name::INTERNAL_ACTIVITY_STATE),
        ),
        regs.contains_key(APIC_BLOB) == w.contains_key(APIC_BLOB),
    ensures
        unlatched(events, regs) == unlatched(events, w),
{
    reveal(unlatched);
}

/// The registers that SetVpState writes for `APIC` state `s` of VP `vp` (hv-spec's
/// `abi::apic::state::state_regs`) are names that stage B's decoding folds
/// (`abi::apic::folded_name`): it checks them itself, against the VP's APIC.
pub proof fn lemma_state_folded(vp: Vp, s: Seq<u32>)
    ensures
        forall|n: RegId| #[trigger] state_regs(vp, s).contains_key(n) ==> folded_name(n),
{
    assert forall|n: RegId| #[trigger] state_regs(vp, s).contains_key(n) implies folded_name(n) by {
        if APIC_IRR0 <= n < APIC_IRR0 + 8 {
            assert(irr_word(n));
        }
    }
}

/// A stage B SetVpState (hv-spec's `hypercall::vp::set_state`) on VP `x` of the register page's
/// fields `low`, below the APIC side's writes `w`, which leave activity `act`, and the record's
/// registers `r`, leaves the VP as the side's write does (`spec::apic_written`), with `low` and
/// `r` over it but the TSC, which sets the partition's TSC offset, and the hypercall page's
/// registers, which the partition keeps. The side writes only the names that it folds
/// (`abi::apic::folded_name`), and `low` and `r` name none of them, so the IRR's words and the
/// latches see the side's writes alone.
pub proof fn lemma_set_state(x: Vp, w: Regs, act: Activity, low: Regs, r: Regs)
    requires
        forall|n: RegId| #[trigger] w.contains_key(n) ==> folded_name(n),
        forall|n: RegId| #[trigger] low.contains_key(n) ==> !folded_name(n),
        forall|n: RegId| #[trigger] r.contains_key(n) ==> !folded_name(n),
    ensures
        ({
            let regs = low.union_prefer_right(w.union_prefer_right(r));
            let y = apic_written(x, w, act);
            Vp {
                regs: x.regs.union_prefer_right(own_regs(kept(regs)).remove(tsc_register())),
                activity: act,
                events: set_irr(unlatched(x.events, regs), regs),
                ..x
            } == Vp {
                regs: y.regs.union_prefer_right(
                    low.union_prefer_right(r).remove(tsc_register()).remove_keys(page_registers()),
                ),
                ..y
            }
        }),
{
    broadcast use vstd::set::Set::lemma_map_by_contains;
    broadcast use vstd::set_lib::range_set_properties;

    reveal(tsc_register);
    let regs = low.union_prefer_right(w.union_prefer_right(r));
    let y = apic_written(x, w, act);
    // Neither the TSC nor the hypercall page's registers are names that the side folds.
    assert(!folded_name(tsc_register()));
    assert(!folded_name(reg(name::HYPERCALL)) && !folded_name(reg(name::GUEST_OS_ID)));
    assert(own_regs(kept(regs)) =~= kept(regs).remove_keys(page_registers()));
    assert(x.regs.union_prefer_right(own_regs(kept(regs)).remove(tsc_register()))
        =~= y.regs.union_prefer_right(
        low.union_prefer_right(r).remove(tsc_register()).remove_keys(page_registers()),
    ));
    // The internal activity state, the `APIC` state, and the IRR's words are folded names, which
    // only `w` holds.
    assert(folded_name(reg(name::INTERNAL_ACTIVITY_STATE)) && folded_name(APIC_BLOB));
    lemma_unlatched(x.events, regs, w);
    assert forall|k: RegId| irr_word(k) implies #[trigger] regs.contains_key(k) == w.contains_key(k)
        && (w.contains_key(k) ==> regs[k] == w[k]) by {}
    assert(set_irr(unlatched(x.events, w), regs) =~= set_irr(unlatched(x.events, w), w));
}

} // verus!
