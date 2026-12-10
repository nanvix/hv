// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{apic_id, checked, derived, folded_name, ids_unique, kept, set_irr};
use hv_spec::abi::reg;
use hv_spec::hypercall::vp::{
    idle_child_vp, own_regs, page_registers, page_regs_valid, tsc_register, unlatched, values_valid,
};
use hv_spec::hypercall::{Output, output, valid};
use hv_spec::prim::{RegId, Regs, VpRef};
use hv_spec::state::{Partition, State, Vp};
use vstd::prelude::*;

use super::super::page::dirty_name;
use super::super::proofs::{lemma_regs_of_present, lemma_regs_of_take};
use super::super::spec::{
    apic_checks, apic_lists, apic_registers, dirty_list, lists, page_taken, pairs_valid,
    record_entries, records_regs, regs_of, taken, valid_all, written,
};
use super::*;
use crate::ports::fold::{lemma_apic_fold_names, lemma_record_regs, lemma_set_state};
use crate::ports::spec::{
    apic_fold, apic_held, apic_read, apic_written, record_regs, record_valid, stage_b, stage_b_name,
};
use crate::ports::vps::ApicRegs;

verus! {

/// The `InitialApicId` that `Vps::get_apic` read of stage B VP `vp`, which holds one, is the VP's
/// APIC ID (hv-spec's `abi::apic::apic_id`): no derived register of a stage B VP is the ID.
pub(super) proof fn lemma_id_read(vp: Vp, r: ApicRegs)
    requires
        stage_b(vp),
        forall|n: nat| #[trigger] apic_held(n) ==> r.value(n) == apic_read(vp, n),
    ensures
        r.initial_apic_id as u32 == apic_id(vp.regs),
{
    assert(apic_held(name::INITIAL_APIC_ID.0 as nat));
    assert(!derived(vp).contains_key(reg(name::INITIAL_APIC_ID)));
}

/// IDs `ids` of the slots that `present` marks, which are partition `part`'s VPs and their APIC
/// IDs, differ pairwise exactly when the VPs' IDs do (hv-spec's `abi::apic::ids_unique`), for a
/// stage B partition, whose VPs' indices are below `MAX_VPS`.
pub(super) proof fn lemma_ids(part: Partition, ids: Seq<u32>, present: Seq<bool>)
    requires
        part.apic,
        ids.len() == SLOTS,
        present.len() == SLOTS,
        forall|j: int| 0 <= j < SLOTS ==> #[trigger] present[j] == part.vps.contains_key(j as nat),
        forall|j: int|
            0 <= j < SLOTS && #[trigger] present[j] ==> ids[j] == apic_id(part.vps[j as nat].regs),
        forall|i: nat| #[trigger] part.vps.contains_key(i) ==> i < SLOTS,
    ensures
        (forall|i: int, j: int|
            #![trigger ids[i], ids[j]]
            0 <= i < SLOTS && 0 <= j < SLOTS && i != j && present[i] && present[j] ==> ids[i]
                != ids[j]) == ids_unique(part),
{
    if forall|i: int, j: int|
        #![trigger ids[i], ids[j]]
        0 <= i < SLOTS && 0 <= j < SLOTS && i != j && present[i] && present[j] ==> ids[i]
            != ids[j] {
        assert forall|i: nat, j: nat|
            #![trigger part.vps[i], part.vps[j]]
            part.vps.contains_key(i) && part.vps.contains_key(j) && i != j implies apic_id(
            part.vps[i].regs,
        ) != apic_id(part.vps[j].regs) by {
            assert(present[i as int] && present[j as int]);
            assert(ids[i as int] != ids[j as int]);
        }
    }
    if ids_unique(part) {
        assert forall|i: int, j: int|
            #![trigger ids[i], ids[j]]
            0 <= i < SLOTS && 0 <= j < SLOTS && i != j && present[i] && present[j] implies ids[i]
            != ids[j] by {
            assert(part.vps.contains_key(i as nat) && part.vps.contains_key(j as nat));
            assert(apic_id(part.vps[i as nat].regs) != apic_id(part.vps[j as nat].regs));
        }
    }
}

/// The input's pairs that name the record's registers (`spec::record_entries`), the first `k`'s,
/// as a stage B SetVpRegisters' `pairs`, which `apic_lists` names: they're v0's or the hypercall
/// page's, they give the record's registers (`ports::spec::record_regs`), which are the pairs' own
/// for every name that the APIC side doesn't hold, and VP `vp` may hold each of them exactly when
/// the record's checks pass (`ports::spec::record_valid`).
proof fn lemma_record_prefix<V: Vps>(vp: Vp, pairs: Seq<(u32, u128)>, k: nat)
    requires
        k <= pairs.len(),
        apic_lists::<V>(pairs),
    ensures
        ({
            let (rec, rr, pr) = (
                record_entries(pairs, k),
                record_regs(pairs, k),
                regs_of(pairs.take(k as int)),
            );
            &&& regs_of(rec) == rr
            &&& pairs_valid::<V>(vp.cpuid, rec) == record_valid(vp, pairs, k)
            &&& forall|j: int|
                #![trigger rec[j]]
                0 <= j < rec.len() ==> !apic_held(rec[j].0 as nat) && (V::known(rec[j].0 as nat)
                    || page_registers().contains(rec[j].0 as nat))
            &&& forall|n: nat|
                #![trigger rr.contains_key(n)]
                #![trigger pr.contains_key(n)]
                !apic_held(n) ==> rr.contains_key(n) == pr.contains_key(n) && (rr.contains_key(n)
                    ==> rr[n] == pr[n])
        }),
    decreases k,
{
    V::lemma_abi();
    if k == 0 {
        assert(pairs.take(0) =~= Seq::<(u32, u128)>::empty());
    } else {
        let j = (k - 1) as nat;
        lemma_record_prefix::<V>(vp, pairs, j);
        lemma_regs_of_take(pairs, j as int);
        let (rest, x) = (record_entries(pairs, j), pairs[j as int]);
        assert(record_valid(vp, pairs, k) == (record_valid(vp, pairs, j) && (!apic_held(x.0 as nat)
            ==> hv_spec::abi::value_valid(vp, x.0 as nat, x.1 as int)))) by {
            if record_valid(vp, pairs, j) && (!apic_held(x.0 as nat) ==> hv_spec::abi::value_valid(
                vp,
                x.0 as nat,
                x.1 as int,
            )) {
                assert forall|i: int|
                    0 <= i < k && !apic_held(
                        #[trigger] pairs[i].0 as nat,
                    ) implies hv_spec::abi::value_valid(
                    vp,
                    pairs[i].0 as nat,
                    pairs[i].1 as int,
                ) by {
                    if i < j {
                        assert(!apic_held(pairs[i].0 as nat));
                    }
                }
            }
        }
        if !apic_held(x.0 as nat) {
            let rec = rest.push(x);
            assert(rec.drop_last() =~= rest);
            assert(rec.last() == x);
            assert(V::known(x.0 as nat) || page_registers().contains(x.0 as nat) || x.0
                == name::APIC_BASE.0 || x.0 == name::INITIAL_APIC_ID.0);
            assert forall|i: int| #![trigger rec[i]] 0 <= i < rec.len() implies !apic_held(
                rec[i].0 as nat,
            ) && (V::known(rec[i].0 as nat) || page_registers().contains(rec[i].0 as nat)) by {
                if i < rest.len() {
                    assert(rec[i] == rest[i]);
                }
            }
            assert(pairs_valid::<V>(vp.cpuid, rec) == (pairs_valid::<V>(vp.cpuid, rest)
                && V::value_valid(vp.cpuid, x.0 as nat, x.1 as int))) by {
                if pairs_valid::<V>(vp.cpuid, rest) && V::value_valid(
                    vp.cpuid,
                    x.0 as nat,
                    x.1 as int,
                ) {
                    assert forall|i: int|
                        #![trigger rec[i]]
                        0 <= i < rec.len() implies V::value_valid(
                        vp.cpuid,
                        rec[i].0 as nat,
                        rec[i].1 as int,
                    ) by {
                        if i < rest.len() {
                            assert(rec[i] == rest[i]);
                        }
                    }
                }
                if pairs_valid::<V>(vp.cpuid, rec) {
                    assert(rec[rest.len() as int] == x);
                    assert forall|i: int|
                        #![trigger rest[i]]
                        0 <= i < rest.len() implies V::value_valid(
                        vp.cpuid,
                        rest[i].0 as nat,
                        rest[i].1 as int,
                    ) by {
                        assert(rec[i] == rest[i]);
                    }
                }
            }
        }
    }
}

/// `lemma_record_prefix` for all of a stage B SetVpRegisters' `pairs`, whose record's registers'
/// names aren't among those that the APIC side folds (`abi::apic::folded_name`).
pub(super) proof fn lemma_record_entries<V: Vps>(vp: Vp, pairs: Seq<(u32, u128)>)
    requires
        apic_lists::<V>(pairs),
    ensures
        records_regs(pairs),
        ({
            let rec = record_entries(pairs, pairs.len());
            &&& pairs_valid::<V>(vp.cpuid, rec) == record_valid(vp, pairs, pairs.len())
            &&& forall|j: int|
                #![trigger rec[j]]
                0 <= j < rec.len() ==> !apic_held(rec[j].0 as nat) && (V::known(rec[j].0 as nat)
                    || page_registers().contains(rec[j].0 as nat))
        }),
{
    lemma_record_prefix::<V>(vp, pairs, pairs.len());
    assert(pairs.take(pairs.len() as int) =~= pairs);
    V::lemma_known_only();
    assert forall|k: int| 0 <= k < pairs.len() implies stage_b_name(
        #[trigger] pairs[k].0 as nat,
    ) by {}
    lemma_record_regs(pairs, pairs.len());
}

/// Input `pairs` whose registers (`spec::regs_of`) give `InitialApicId` have a pair that names it.
pub(super) proof fn lemma_initial_named(pairs: &[(u32, u128)])
    requires
        regs_of(pairs@).contains_key(name::INITIAL_APIC_ID.0 as nat),
    ensures
        exists|k: int| 0 <= k < pairs@.len() && #[trigger] pairs@[k].0 == name::INITIAL_APIC_ID.0,
{
    let k = lemma_regs_of_present(pairs@, name::INITIAL_APIC_ID.0 as nat);
    assert(pairs@[k].0 == name::INITIAL_APIC_ID.0);
}

/// The lists that a stage B SetVpRegisters' checks take: the record's pairs `rec`, which name the
/// input `pairs`' registers that the APIC side doesn't hold (`spec::record_entries`), and the
/// register page's dirty fields `changed`, which name distinct registers. It takes the slices that
/// the call holds, so that its requirements are the call's facts as they are.
pub(super) proof fn lemma_apic_lists<V: Vps>(
    pairs: &[(u32, u128)],
    rec: &[(u32, u128)],
    changed: &[(u32, u128)],
)
    requires
        apic_lists::<V>(pairs@),
        rec@ == record_entries(pairs@, pairs@.len()),
        dirty_list(changed@),
        forall|n: nat| dirty_name(n) ==> #[trigger] V::known(n),
    ensures
        V::known(INTERRUPT_STATE as nat),
        INTERRUPT_STATE != TSC,
        lists::<V>(rec@, changed@),
        lists::<V>(Seq::empty(), changed@),
        lists::<V>(rec@, Seq::empty()),
{
    lemma_record_entries::<V>(vstd::pervasive::arbitrary(), pairs@);
    assert forall|k: int| 0 <= k < changed@.len() implies V::known(#[trigger] changed@[k].0 as nat)
        && changed@[k].0 != TSC && changed@[k].0 != INTERRUPT_STATE by {
        assert(dirty_name(changed@[k].0 as nat));
    }
}

/// The registers that a stage B SetVpRegisters takes from the register page, the fields `dirty`
/// and the interrupt state `state` that a dirty RIP takes, name none that the APIC side folds
/// (`abi::apic::folded_name`), nor the TSC or the hypercall page's.
pub(super) proof fn lemma_taken_unfolded(dirty: &[(u32, u128)], state: Option<u128>)
    requires
        dirty_list(dirty@),
    ensures
        page_taken(written(regs_of(dirty@), state, Map::empty())),
{
    let dirty = dirty@;
    assert forall|n: RegId| #[trigger]
        written(regs_of(dirty), state, Map::empty()).contains_key(n) implies !folded_name(n)
        && !page_registers().contains(n) && n != TSC as nat by {
        if regs_of(dirty).contains_key(n) {
            let k = lemma_regs_of_present(dirty, n);
            assert(dirty_name(dirty[k].0 as nat));
        }
    }
}

/// A stage B set call's registers, the register page's fields `low` below the APIC side's writes
/// `w` and the record's registers `r`, that its validity checks one by one
/// (`abi::apic::checked`): `low`'s and `r`'s, since `w` holds only folded names.
pub(super) proof fn lemma_checked(low: Regs, w: Regs, r: Regs)
    requires
        forall|n: RegId| #[trigger] w.contains_key(n) ==> folded_name(n),
        forall|n: RegId| #[trigger] low.contains_key(n) ==> !folded_name(n),
        forall|n: RegId| #[trigger] r.contains_key(n) ==> !folded_name(n),
    ensures
        checked(true, low.union_prefer_right(w.union_prefer_right(r))) == low.union_prefer_right(r),
{
    let regs = low.union_prefer_right(w.union_prefer_right(r));
    assert(checked(true, regs) =~= low.union_prefer_right(r));
}

/// Whether the record's checks pass (`ports::spec::record_valid`) depends only on the VP's CPUID
/// table, which a write of its APIC side keeps.
pub(super) proof fn lemma_record_valid<V: Vps>(x: Vp, y: Vp, pairs: Seq<(u32, u128)>, k: nat)
    requires
        x.cpuid == y.cpuid,
    ensures
        record_valid(x, pairs, k) == record_valid(y, pairs, k),
{
    V::lemma_abi();
    assert forall|j: int| 0 <= j < k implies hv_spec::abi::value_valid(
        x,
        #[trigger] pairs[j].0 as nat,
        pairs[j].1 as int,
    ) == hv_spec::abi::value_valid(y, pairs[j].0 as nat, pairs[j].1 as int) by {
        assert(V::value_valid(x.cpuid, pairs[j].0 as nat, pairs[j].1 as int)
            == hv_spec::abi::value_valid(x, pairs[j].0 as nat, pairs[j].1 as int));
        assert(V::value_valid(y.cpuid, pairs[j].0 as nat, pairs[j].1 as int)
            == hv_spec::abi::value_valid(y, pairs[j].0 as nat, pairs[j].1 as int));
    }
}

/// A stage B SetVpRegisters of VP `v` in `s` whose APIC side refused the fold of the input's
/// `pairs` (`ports::spec::apic_fold`) fails its checks (`spec::apic_checks`), whatever the
/// register page's fields `dirty`.
pub(super) proof fn lemma_apic_refused<V: Vps>(
    s: State,
    v: VpRef,
    pairs: &[(u32, u128)],
    dirty: Regs,
)
    requires
        !(apic_fold(s.vp(v), pairs@, pairs@.len()) is Some),
    ensures
        !apic_checks::<V>(s, v, pairs@, dirty),
{
}

/// A stage B SetVpRegisters of VP `v` in `s` whose checks of the record's values failed fails as
/// hv-spec's validity says (`spec::apic_checks`): one of the input's `pairs` that names a record's
/// register, `rec`, or one of the register page's fields `dirty`, with the interrupt state
/// `state` that a dirty RIP takes, holds a value that the VP can't, or the pairs move the
/// hypercall page where the child can't write it (`target`, as the hold found it).
pub(super) proof fn lemma_apic_unchecked<V: Vps>(
    pre: State,
    s: State,
    v: VpRef,
    pairs: &[(u32, u128)],
    dirty: &[(u32, u128)],
    state: Option<u128>,
    rec: &[(u32, u128)],
    target: Result<Option<u64>, ()>,
)
    requires
        s == pre.with_vp(v, s.vp(v)),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        rec@ == record_entries(pairs@, pairs@.len()),
        records_regs(pairs@),
        pairs_valid::<V>(s.vp(v).cpuid, rec@) == record_valid(s.vp(v), pairs@, pairs@.len()),
        page_taken(written(regs_of(dirty@), state, Map::empty())),
        written(regs_of(dirty@), state, Map::empty()) == taken::<V>(regs_of(dirty@), s.vp(v)),
        ({
            let pr = regs_of(pairs@);
            if pr.contains_key(HYPERCALL as nat) && pr[HYPERCALL as nat] <= u64::MAX as int {
                target is Ok == hv_spec::exit::page_mapped(
                    pre.partitions[v.partition],
                    pr[HYPERCALL as nat] as nat,
                )
            } else {
                target matches Ok(None)
            }
        }),
        !(pairs_valid::<V>(s.vp(v).cpuid, rec@) && valid_all::<V>(
            s.vp(v).cpuid,
            written(regs_of(dirty@), state, Map::empty()),
        ) && valid_all::<V>(s.vp(v).cpuid, written(regs_of(dirty@), state, regs_of(rec@)))
            && target is Ok),
    ensures
        ({
            let call = apic_registers::<V>(s, v, pairs@, regs_of(dirty@));
            !(apic_checks::<V>(s, v, pairs@, regs_of(dirty@)) && values_valid(
                s.vp(v),
                checked(true, call->regs),
            ) && page_regs_valid(s.partitions[v.partition], call->regs))
        }),
{
    let (pairs, dirty) = (pairs@, dirty@);
    let (low, rr) = (written(regs_of(dirty), state, Map::empty()), record_regs(pairs, pairs.len()));
    if apic_checks::<V>(s, v, pairs, regs_of(dirty)) {
        let (w, act) = apic_fold(s.vp(v), pairs, pairs.len())->Some_0;
        let call = apic_registers::<V>(s, v, pairs, regs_of(dirty));
        lemma_apic_fold_names(s.vp(v), pairs, pairs.len());
        lemma_checked(low, w, rr);
        assert(written(regs_of(dirty), state, rr) =~= low.union_prefer_right(rr));
        let h = HYPERCALL as nat;
        assert(!folded_name(h) && !apic_held(h) && page_registers().contains(h));
        if values_valid(s.vp(v), checked(true, call->regs)) && page_regs_valid(
            s.partitions[v.partition],
            call->regs,
        ) {
            super::super::proofs::lemma_page_values(s.vp(v), low.union_prefer_right(rr));
            super::super::proofs::lemma_page_regs_valid(pre, v, s.vp(v), call->regs);
            assert(call->regs.contains_key(h) == rr.contains_key(h));
            if rr.contains_key(h) {
                assert(call->regs[h] == rr[h]);
            }
        }
    }
}

/// A stage B SetVpRegisters of VP `v` in `s`, whose checks passed and whose APIC side took the
/// fold of the input's `pairs` (`ports::spec::apic_fold`): its registers, the register page's
/// fields `dirty` with the interrupt state `state` that a dirty RIP takes, below the fold's writes
/// and the record's registers, `rec`'s, give the TSC and the hypercall page's registers as `rec`
/// does, and the call is valid in `s`, with output `out`. The VP that the side's write and then
/// the record's writes leave is hv-spec's SetVpState of them (`ports::fold::lemma_set_state`).
pub(super) proof fn lemma_apic_set<V: Vps>(
    pre: State,
    s: State,
    v: VpRef,
    pairs: &[(u32, u128)],
    dirty: &[(u32, u128)],
    state: Option<u128>,
    rec: &[(u32, u128)],
    out: Output,
)
    requires
        s == pre.with_vp(v, s.vp(v)),
        idle_child_vp(s, v),
        s.partitions[v.partition].apic,
        apic_fold(s.vp(v), pairs@, pairs@.len()) is Some,
        tsc_register() == TSC as nat,
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        rec@ == record_entries(pairs@, pairs@.len()),
        records_regs(pairs@),
        record_valid(s.vp(v), pairs@, pairs@.len()),
        page_taken(written(regs_of(dirty@), state, Map::empty())),
        written(regs_of(dirty@), state, Map::empty()) == taken::<V>(regs_of(dirty@), s.vp(v)),
        valid_all::<V>(s.vp(v).cpuid, written(regs_of(dirty@), state, Map::empty())),
        valid_all::<V>(s.vp(v).cpuid, written(regs_of(dirty@), state, regs_of(rec@))),
        ({
            let pr = regs_of(pairs@);
            let h = HYPERCALL as nat;
            pr.contains_key(h) && pr[h] <= u64::MAX as int ==> hv_spec::exit::page_mapped(
                pre.partitions[v.partition],
                pr[h] as nat,
            )
        }),
        if regs_of(rec@).contains_key(TSC as nat) {
            out is Value
        } else {
            out is None
        },
    ensures
        ({
            let call = apic_registers::<V>(s, v, pairs@, regs_of(dirty@));
            let (w, act) = apic_fold(s.vp(v), pairs@, pairs@.len())->Some_0;
            let y = apic_written(s.vp(v), w, act);
            let rr = regs_of(rec@);
            &&& apic_checks::<V>(s, v, pairs@, regs_of(dirty@))
            &&& valid(s, call)
            &&& output(s, call, out)
            &&& call->activity == act
            &&& call->regs.contains_key(TSC as nat) == rr.contains_key(TSC as nat)
            &&& call->regs.contains_key(HYPERCALL as nat) == rr.contains_key(HYPERCALL as nat)
            &&& rr.contains_key(HYPERCALL as nat) ==> call->regs[HYPERCALL as nat]
                == rr[HYPERCALL as nat] && 0 <= rr[HYPERCALL as nat] <= u64::MAX as int
            &&& call->regs.contains_key(GUEST_OS_ID as nat) == rr.contains_key(GUEST_OS_ID as nat)
            &&& rr.contains_key(GUEST_OS_ID as nat) ==> call->regs[GUEST_OS_ID as nat]
                == rr[GUEST_OS_ID as nat] && 0 <= rr[GUEST_OS_ID as nat] <= u64::MAX as int
            &&& Vp {
                regs: y.regs.union_prefer_right(
                    written(regs_of(dirty@), state, rr).remove(TSC as nat).remove_keys(
                        page_registers(),
                    ),
                ),
                ..y
            } == Vp {
                regs: s.vp(v).regs.union_prefer_right(
                    own_regs(kept(call->regs)).remove(tsc_register()),
                ),
                activity: call->activity,
                events: set_irr(unlatched(s.vp(v).events, call->regs), call->regs),
                ..s.vp(v)
            }
        }),
{
    let (pairs, dirty) = (pairs@, dirty@);
    let (low, rr) = (written(regs_of(dirty), state, Map::empty()), record_regs(pairs, pairs.len()));
    let (w, act) = apic_fold(s.vp(v), pairs, pairs.len())->Some_0;
    let call = apic_registers::<V>(s, v, pairs, regs_of(dirty));
    lemma_apic_fold_names(s.vp(v), pairs, pairs.len());
    lemma_checked(low, w, rr);
    lemma_set_state(s.vp(v), w, act, low, rr);
    assert(written(regs_of(dirty), state, rr) =~= low.union_prefer_right(rr));
    super::super::proofs::lemma_page_values(s.vp(v), low.union_prefer_right(rr));
    super::super::proofs::lemma_page_regs_valid(pre, v, s.vp(v), call->regs);
    assert(!folded_name(TSC as nat) && !apic_held(TSC as nat));
    assert(!folded_name(HYPERCALL as nat) && !apic_held(HYPERCALL as nat)
        && page_registers().contains(HYPERCALL as nat));
    assert(!folded_name(GUEST_OS_ID as nat) && !apic_held(GUEST_OS_ID as nat)
        && page_registers().contains(GUEST_OS_ID as nat));
    let h = HYPERCALL as nat;
    if rr.contains_key(h) {
        assert(regs_of(pairs).contains_key(h) && regs_of(pairs)[h] == rr[h]);
    }
}

} // verus!
