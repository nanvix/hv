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

use super::super::spec::{
    apic_checks, apic_registers, page_taken, pairs_valid, record_entries, records_regs, regs_of,
    taken, valid_all, written,
};
use super::*;
use crate::ports::fold::{lemma_apic_fold_names, lemma_set_state};
use crate::ports::spec::{
    apic_fold, apic_held, apic_read, apic_written, record_regs, record_valid, stage_b,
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
