// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{apic_id, checked, derived, folded_name, ids_unique, kept, set_irr};
use hv_spec::abi::{latched, reg};
use hv_spec::hypercall::partition::tsc_offset_property;
use hv_spec::hypercall::vp::{
    idle_child_vp, own_regs, page_registers, page_regs_valid, set_page, set_state, tsc_register,
    values_valid,
};
use hv_spec::hypercall::{Call, Output, output, valid};
use hv_spec::invariant::inv;
use hv_spec::prim::{PartitionId, ROOT, RegId, Regs, VpRef};
use hv_spec::state::proofs::lemma_vp_update;
use hv_spec::state::{Activity, Event, Partition, State, Vp};
use vstd::prelude::*;

use super::super::super::spec::*;
use super::super::page::dirty_name;
use super::super::proofs::{lemma_regs_of_absent, lemma_regs_of_present, lemma_regs_of_take};
use super::super::spec::{
    apic_checks, apic_lists, apic_registers, dirty_list, lists, page_taken, pages_mapped,
    pairs_valid, record_entries, record_regs_agree, records_regs, refreshed, regs_of, taken,
    targets_mapped, valid_all, written,
};
use super::*;
use crate::ports::fold::{
    lemma_apic_fold_names, lemma_origin_after, lemma_record_regs, lemma_set_state,
};
use crate::ports::spec::{
    apic_fold, apic_held, apic_name, apic_read, apic_written, marked_origin, origin_after,
    origin_kept, origins_valid, pool_of, record_regs, record_valid, record_values, stage_b,
    stage_b_name,
};
use crate::ports::vps::{ApicRegs, from_child};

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
/// for every name that the APIC side doesn't hold, with the PIC origin cleared if they set the
/// pending interruption, then set as the last pair for it that no pair for the pending
/// interruption follows sets it (`ports::spec::origin_after`), and VP `vp` may hold each of them
/// exactly when the record's checks of the pairs but the origin's pass
/// (`ports::spec::record_values`).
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
            let (pi, o) = (reg(name::PENDING_INTERRUPTION), reg(name::PENDING_INTERRUPTION_ORIGIN));
            let kept = if regs_of(rec).contains_key(pi) {
                regs_of(rec).insert(o, 0)
            } else {
                regs_of(rec)
            };
            &&& rr == match origin_after(pairs, k) {
                Some(value) => kept.insert(o, value as int),
                None => kept,
            }
            &&& pairs_valid::<V>(vp.cpuid, rec) == record_values(vp, pairs, k)
            &&& forall|j: int|
                #![trigger rec[j]]
                0 <= j < rec.len() ==> !apic_held(rec[j].0 as nat) && (V::known(rec[j].0 as nat)
                    || page_registers().contains(rec[j].0 as nat))
            &&& forall|n: nat|
                #![trigger rr.contains_key(n)]
                #![trigger pr.contains_key(n)]
                !apic_held(n) && n != o ==> rr.contains_key(n) == pr.contains_key(n) && (
                rr.contains_key(n) ==> rr[n] == pr[n])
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
        let (pi, o) = (reg(name::PENDING_INTERRUPTION), reg(name::PENDING_INTERRUPTION_ORIGIN));
        let skip = apic_held(x.0 as nat) || x.0 == name::PENDING_INTERRUPTION_ORIGIN.0;
        assert(record_values(vp, pairs, k) == (record_values(vp, pairs, j) && (!skip
            ==> hv_spec::abi::value_valid(vp, x.0 as nat, x.1 as int)))) by {
            if record_values(vp, pairs, j) && (!skip ==> hv_spec::abi::value_valid(
                vp,
                x.0 as nat,
                x.1 as int,
            )) {
                assert forall|i: int|
                    0 <= i < k && !apic_held(#[trigger] pairs[i].0 as nat) && pairs[i].0
                        != name::PENDING_INTERRUPTION_ORIGIN.0 implies hv_spec::abi::value_valid(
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
        if x.0 == name::PENDING_INTERRUPTION_ORIGIN.0 {
            // The origin's pair, which `rec` leaves out, sets the origin that the pairs leave.
            let kept = if regs_of(rest).contains_key(pi) {
                regs_of(rest).insert(o, 0)
            } else {
                regs_of(rest)
            };
            assert(!apic_held(x.0 as nat));
            assert(record_regs(pairs, k) == record_regs(pairs, j).insert(o, x.1 as int));
            assert(record_regs(pairs, k) =~= kept.insert(o, x.1 as int));
        } else if !apic_held(x.0 as nat) {
            let rec = rest.push(x);
            assert(rec.drop_last() =~= rest);
            assert(rec.last() == x);
            assert(V::known(x.0 as nat) || page_registers().contains(x.0 as nat) || apic_name(
                x.0 as nat,
            ));
            // The pair names v0's register or the hypercall page's.
            V::lemma_known_only();
            assert(x.0 as nat != o);
            if x.0 as nat == pi {
                assert(origin_after(pairs, k) is None);
                assert(record_regs(pairs, k) =~= regs_of(rec).insert(o, 0)) by {
                    assert(regs_of(rec) == regs_of(rest).insert(pi, x.1 as int));
                }
            } else {
                assert(origin_after(pairs, k) == origin_after(pairs, j));
                assert(record_regs(pairs, k) =~= match origin_after(pairs, k) {
                    Some(value) => (if regs_of(rec).contains_key(pi) {
                        regs_of(rec).insert(o, 0)
                    } else {
                        regs_of(rec)
                    }).insert(o, value as int),
                    None => if regs_of(rec).contains_key(pi) {
                        regs_of(rec).insert(o, 0)
                    } else {
                        regs_of(rec)
                    },
                });
            }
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
            &&& pairs_valid::<V>(vp.cpuid, rec) == record_values(vp, pairs, pairs.len())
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
        && changed@[k].0 != TSC && changed@[k].0 != INTERRUPT_STATE && changed@[k].0
        != name::PENDING_INTERRUPTION.0 by {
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

/// `pre` with VP `v` as a write of its APIC side found it, `found`: the view that the hold found,
/// `mid`, but its registers, activity, and pending events, which come from the sources that
/// hv-spec permits at the VP. A call on the VP takes effect there, and it meets the invariant.
pub(super) proof fn lemma_found(pre: State, v: VpRef, mid: Vp, found: Vp)
    requires
        inv(pre),
        pre.has_vp(v),
        v.partition != ROOT,
        mid == (Vp { regs: mid.regs, activity: mid.activity, events: mid.events, ..pre.vp(v) }),
        found == (Vp { regs: found.regs, activity: found.activity, events: found.events, ..mid }),
        forall|e: Event| #[trigger] found.events.contains(e) ==> from_child(e, v.partition),
    ensures
        refreshed(pre, pre.with_vp(v, found), v),
        inv(pre.with_vp(v, found)),
{
    assert forall|e: Event| #[trigger] found.events.contains(e) implies pre.permitted_source(
        v,
        e.source,
    ) && !(e.source is Pic) by {
        reveal(from_child);
    }
    lemma_vp_update(pre, v, found);
}

/// Whether the record's checks pass (`ports::spec::record_valid`) depends only on the VP's CPUID
/// table and, for the PIC origin, its pending interruption, which a write of its APIC side keeps,
/// as it keeps every register of the record (`Vps::set_apic`).
pub(super) proof fn lemma_record_valid<V: Vps>(x: Vp, y: Vp, pairs: Seq<(u32, u128)>, k: nat)
    requires
        x.cpuid == y.cpuid,
        forall|n: nat|
            #![trigger V::known(n)]
            V::known(n) && n != TSC && !apic_held(n) ==> (if y.regs.contains_key(n) {
                y.regs[n]
            } else {
                V::reset_value(n)
            }) == (if x.regs.contains_key(n) {
                x.regs[n]
            } else {
                V::reset_value(n)
            }),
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
    // The origin's checks read the pending interruption, one of the record's registers.
    let pi = reg(name::PENDING_INTERRUPTION);
    assert(V::known(pi) && pi != TSC && !apic_held(pi));
    assert(origins_valid(x, pairs, k) == origins_valid(y, pairs, k)) by {
        reveal(origins_valid);
        assert forall|j: int| #![trigger pairs[j]] 0 <= j < k implies hv_spec::abi::reg_value(
            x.regs.union_prefer_right(record_regs(pairs, j as nat)),
            pi,
        ) == hv_spec::abi::reg_value(
            y.regs.union_prefer_right(record_regs(pairs, j as nat)),
            pi,
        ) by {}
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
/// `state` that a dirty RIP takes, holds a value that the VP can't, a pair for the PIC origin
/// sets one that the VP can't take (`origins`, `ports::spec::origins_valid`), or the pairs move
/// the hypercall page or the reference TSC page where the child can't write it (`target`,
/// `tsc_target`, as the hold found them).
pub(super) proof fn lemma_apic_unchecked<V: Vps>(
    pre: State,
    s: State,
    v: VpRef,
    pairs: &[(u32, u128)],
    dirty: &[(u32, u128)],
    state: Option<u128>,
    rec: &[(u32, u128)],
    target: Result<Option<u64>, ()>,
    tsc_target: Result<Option<u64>, ()>,
    origins: bool,
)
    requires
        s == pre.with_vp(v, s.vp(v)),
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        rec@ == record_entries(pairs@, pairs@.len()),
        records_regs(pairs@),
        pairs_valid::<V>(s.vp(v).cpuid, rec@) == record_values(s.vp(v), pairs@, pairs@.len()),
        origins == origins_valid(s.vp(v), pairs@, pairs@.len()),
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
        tsc_target_of(pre.partitions[v.partition], regs_of(pairs@), tsc_target),
        lists::<V>(rec@, dirty@),
        !(origins && pairs_valid::<V>(s.vp(v).cpuid, rec@) && valid_all::<V>(
            s.vp(v).cpuid,
            written(regs_of(dirty@), state, Map::empty()),
        ) && valid_all::<V>(s.vp(v).cpuid, written(regs_of(dirty@), state, regs_of(rec@)))
            && target is Ok && tsc_target is Ok),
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
        let (h, t) = (HYPERCALL as nat, REFERENCE_TSC as nat);
        assert(!folded_name(h) && !apic_held(h) && page_registers().contains(h));
        assert(!folded_name(t) && !apic_held(t) && page_registers().contains(t));
        if values_valid(s.vp(v), checked(true, call->regs)) && page_regs_valid(
            s.partitions[v.partition],
            call->regs,
        ) {
            // The record's registers are its pairs', but for the PIC origin that a pending
            // interruption's pair clears, which no pair or field names.
            let (er, o) = (regs_of(rec@), reg(name::PENDING_INTERRUPTION_ORIGIN));
            V::lemma_known_only();
            V::lemma_known_pages();
            assert(!hv_spec::abi::decode::vp::known_register(o) && !page_registers().contains(o));
            lemma_regs_of_absent(rec@, o);
            lemma_regs_of_absent(dirty, o);
            assert forall|n: RegId| #[trigger]
                written(regs_of(dirty), state, er).contains_key(n) implies V::value_valid(
                s.vp(v).cpuid,
                n,
                written(regs_of(dirty), state, er)[n],
            ) by {
                assert(low.union_prefer_right(rr).contains_key(n));
            }
            super::super::proofs::lemma_page_values(s.vp(v), low.union_prefer_right(rr));
            super::super::proofs::lemma_page_regs_valid(pre, v, s.vp(v), call->regs);
            assert(call->regs.contains_key(h) == rr.contains_key(h));
            if rr.contains_key(h) {
                assert(call->regs[h] == rr[h]);
            }
            assert(call->regs.contains_key(t) == rr.contains_key(t));
            if rr.contains_key(t) {
                assert(call->regs[t] == rr[t]);
            }
        }
    }
}

/// A stage B SetVpRegisters of VP `v` in `s`, whose checks passed and whose APIC side took the
/// fold of the input's `pairs` (`ports::spec::apic_fold`): its registers, the register page's
/// fields `dirty` with the interrupt state `state` that a dirty RIP takes, below the fold's writes
/// and the record's registers, `rec`'s, give the TSC and the hypercall page's registers as `rec`
/// does, and the call is valid in `s`, with any output that sets a TSC offset exactly when `rec`
/// sets the TSC. The VP that the side's write and then the record's writes leave is hv-spec's
/// SetVpState of them (`ports::fold::lemma_set_state`). The pages' targets `target` and
/// `tsc_target`, which the pairs place where the child maps them (`targets_mapped`), the call's
/// registers place there too.
pub(super) proof fn lemma_apic_set<V: Vps>(
    pre: State,
    s: State,
    v: VpRef,
    pairs: &[(u32, u128)],
    dirty: &[(u32, u128)],
    state: Option<u128>,
    rec: &[(u32, u128)],
    origin: Option<u128>,
    target: Result<Option<u64>, ()>,
    tsc_target: Result<Option<u64>, ()>,
)
    requires
        s == pre.with_vp(v, s.vp(v)),
        idle_child_vp(s, v),
        s.partitions[v.partition].apic,
        stage_b(s.vp(v)),
        apic_fold(s.vp(v), pairs@, pairs@.len()) is Some,
        tsc_register() == TSC as nat,
        forall|vp: Vp, regs: Regs| #[trigger]
            values_valid(vp, regs) == valid_all::<V>(vp.cpuid, regs),
        rec@ == record_entries(pairs@, pairs@.len()),
        records_regs(pairs@),
        record_valid(s.vp(v), pairs@, pairs@.len()),
        origin == origin_after(pairs@, pairs@.len()),
        dirty_list(dirty@),
        page_taken(written(regs_of(dirty@), state, Map::empty())),
        written(regs_of(dirty@), state, Map::empty()) == taken::<V>(regs_of(dirty@), s.vp(v)),
        valid_all::<V>(s.vp(v).cpuid, written(regs_of(dirty@), state, Map::empty())),
        valid_all::<V>(s.vp(v).cpuid, written(regs_of(dirty@), state, regs_of(rec@))),
        pages_mapped(pre.partitions[v.partition], regs_of(pairs@)),
        targets_mapped(pre.partitions[v.partition], regs_of(pairs@), target, tsc_target),
    ensures
        ({
            let call = apic_registers::<V>(s, v, pairs@, regs_of(dirty@));
            let (w, act) = apic_fold(s.vp(v), pairs@, pairs@.len())->Some_0;
            let y = apic_written(s.vp(v), w, act);
            let rr = regs_of(rec@);
            &&& apic_checks::<V>(s, v, pairs@, regs_of(dirty@))
            &&& valid(s, call)
            &&& forall|out: Output|
                (if rr.contains_key(TSC as nat) {
                    out is Value
                } else {
                    out is None
                }) ==> #[trigger] output(s, call, out)
            &&& call->activity == act
            &&& record_regs_agree(call->regs, rr)
            &&& targets_mapped(pre.partitions[v.partition], call->regs, target, tsc_target)
            &&& origin matches Some(value) ==> value < 2
            &&& stage_b(y)
            &&& Vp {
                regs: marked_origin(
                    origin_kept(
                        y,
                        rr,
                        y.regs.union_prefer_right(
                            written(regs_of(dirty@), state, rr).remove(TSC as nat).remove_keys(
                                page_registers(),
                            ),
                        ),
                    ),
                    origin,
                ),
                ..y
            } == Vp {
                regs: s.vp(v).regs.union_prefer_right(
                    own_regs(kept(call->regs)).remove(tsc_register()),
                ),
                activity: call->activity,
                events: set_irr(latched::write(s.vp(v).events, call->regs), call->regs),
                ..s.vp(v)
            }
        }),
{
    reveal(record_regs_agree);
    reveal(pages_mapped);
    let (pairs, dirty) = (pairs@, dirty@);
    let (low, rr) = (written(regs_of(dirty), state, Map::empty()), record_regs(pairs, pairs.len()));
    let (w, act) = apic_fold(s.vp(v), pairs, pairs.len())->Some_0;
    let call = apic_registers::<V>(s, v, pairs, regs_of(dirty));
    lemma_apic_fold_names(s.vp(v), pairs, pairs.len());
    lemma_checked(low, w, rr);
    lemma_set_state(s.vp(v), w, act, low, rr);
    assert(written(regs_of(dirty), state, rr) =~= low.union_prefer_right(rr));
    // The record's registers are its pairs' (`regs_of(rec@)`), with the PIC origin cleared if they
    // set the pending interruption, then set as the pairs leave it, which the VP may hold, and the
    // VP is a stage B one.
    let (er, o, pi) = (
        regs_of(rec@),
        reg(name::PENDING_INTERRUPTION_ORIGIN),
        reg(name::PENDING_INTERRUPTION),
    );
    let kept_er = if er.contains_key(pi) {
        er.insert(o, 0)
    } else {
        er
    };
    // The register page holds no pending interruption, nor the side's writes.
    if regs_of(dirty).contains_key(pi) {
        let k = lemma_regs_of_present(dirty, pi);
        assert(dirty_name(dirty[k].0 as nat));
    }
    assert(!w.contains_key(pi));
    let y = apic_written(s.vp(v), w, act);
    V::lemma_abi();
    hv_spec::abi::registers::proofs::lemma_origin_valid(s.vp(v).cpuid, 0);
    assert(V::value_valid(s.vp(v).cpuid, o, 0));
    lemma_origin_after(s.vp(v), pairs, pairs.len());
    if let Some(value) = origin {
        hv_spec::abi::registers::proofs::lemma_origin_valid(s.vp(v).cpuid, value as int);
        assert(V::value_valid(s.vp(v).cpuid, o, value as int));
    }
    assert forall|n: RegId| #[trigger]
        low.union_prefer_right(rr).contains_key(n) implies V::value_valid(
        s.vp(v).cpuid,
        n,
        low.union_prefer_right(rr)[n],
    ) by {
        if n != o || (origin is None && !er.contains_key(pi)) {
            assert(written(regs_of(dirty), state, er).contains_key(n));
        }
    }
    assert(stage_b(y));
    let r0 = origin_kept(
        y,
        er,
        y.regs.union_prefer_right(
            written(regs_of(dirty), state, er).remove(TSC as nat).remove_keys(page_registers()),
        ),
    );
    assert(r0 =~= y.regs.union_prefer_right(
        low.union_prefer_right(kept_er).remove(TSC as nat).remove_keys(page_registers()),
    ));
    if let Some(value) = origin {
        // The origin's pair comes after the last pending interruption's, which the record's
        // writes left: the port marks the delivery as the pair does.
        assert(hv_spec::abi::reg_value(r0, pi) == hv_spec::abi::reg_value(
            s.vp(v).regs.union_prefer_right(rr),
            pi,
        ));
        assert(marked_origin(r0, origin) =~= y.regs.union_prefer_right(
            low.union_prefer_right(rr).remove(TSC as nat).remove_keys(page_registers()),
        ));
    } else {
        assert(marked_origin(r0, origin) =~= y.regs.union_prefer_right(
            low.union_prefer_right(rr).remove(TSC as nat).remove_keys(page_registers()),
        ));
    }
    super::super::proofs::lemma_page_values(s.vp(v), low.union_prefer_right(rr));
    super::super::proofs::lemma_page_regs_valid(pre, v, s.vp(v), call->regs);
    assert(!folded_name(TSC as nat) && !apic_held(TSC as nat));
    assert(!folded_name(HYPERCALL as nat) && !apic_held(HYPERCALL as nat)
        && page_registers().contains(HYPERCALL as nat));
    assert(!folded_name(GUEST_OS_ID as nat) && !apic_held(GUEST_OS_ID as nat)
        && page_registers().contains(GUEST_OS_ID as nat));
    assert(!folded_name(REFERENCE_TSC as nat) && !apic_held(REFERENCE_TSC as nat)
        && page_registers().contains(REFERENCE_TSC as nat));
    let (h, t) = (HYPERCALL as nat, REFERENCE_TSC as nat);
    if rr.contains_key(h) {
        assert(regs_of(pairs).contains_key(h) && regs_of(pairs)[h] == rr[h]);
    }
    if rr.contains_key(t) {
        assert(regs_of(pairs).contains_key(t) && regs_of(pairs)[t] == rr[t]);
    }
    assert(targets_mapped(pre.partitions[v.partition], call->regs, target, tsc_target)) by {
        reveal(targets_mapped);
        if regs_of(pairs).contains_key(h) {
            assert(rr.contains_key(h));
        }
        if regs_of(pairs).contains_key(t) {
            assert(rr.contains_key(t));
        }
    }
}

/// A table whose VP directory gave VP `v` of a stage B child, where the call found it as `vp`,
/// what hv-spec's SetVpState of registers `regs` with activity `activity` leaves of it
/// (`hypercall::vp::set_state`): the registers that it stores, but the TSC, the pending events
/// that the IRR's words and the latches leave, and the activity. Its child `v.partition` has TSC
/// offset `offset` if it's set, and the hypercall page that the registers give. It refines the
/// state after SetVpState on `pre` with the VP as found, with output offset `o`.
pub(super) proof fn lemma_apic_written<A: AddressSpace, S: Shootdown, E: RootEpt, I: Iommu, V: Vps>(
    before: Partitions<A, S, E, I, V>,
    after: Partitions<A, S, E, I, V>,
    pre: State,
    v: VpRef,
    vp: Vp,
    regs: Regs,
    activity: Activity,
    offset: Option<u64>,
    o: int,
)
    requires
        before.refines(pre),
        before.live(v.partition),
        before.child(v.partition).apic,
        before.vps.vps(v.partition).contains_key(v.index),
        vp.run == before.vps.vps(v.partition)[v.index].run,
        stage_b(vp),
        tsc_register() == TSC as nat,
        tsc_offset_property() == TSC_OFFSET as nat,
        after == (Partitions { children: after.children, vps: after.vps, ..before }),
        after.children@ == before.children@.update(
            v.partition as int,
            after.children@[v.partition as int],
        ),
        after.live(v.partition),
        after.child(v.partition) == (Child {
            tsc_offset: if offset is Some {
                offset
            } else {
                before.child(v.partition).tsc_offset
            },
            ..before.child(v.partition)
        }),
        after.vps.wf(),
        after.vps.cpus() == before.vps.cpus(),
        after.vps.enterable() == before.vps.enterable(),
        after.vps.held() == before.vps.held(),
        forall|q: nat| #[trigger] after.vps.phase(q) == before.vps.phase(q),
        forall|q: nat| q != v.partition ==> #[trigger] after.vps.vps(q) == before.vps.vps(q),
        forall|q: nat| #[trigger] after.vps.metadata(q) == before.vps.metadata(q),
        forall|q: nat|
            q != v.partition ==> #[trigger] after.vps.tsc_offset(q) == before.vps.tsc_offset(q),
        forall|q: nat| #[trigger] after.vps.msrs(q) == before.vps.msrs(q),
        forall|q: nat|
            q != v.partition ==> #[trigger] after.vps.hypercall_page(q)
                == before.vps.hypercall_page(q),
        after.vps.hypercall_page(v.partition) == set_page(
            before.vps.hypercall_page(v.partition),
            regs,
        ),
        after.vps.tsc_offset(v.partition) == tsc_offset_of(after.child(v.partition).tsc_offset),
        after.vps.vps(v.partition) == before.vps.vps(v.partition).insert(
            v.index,
            Vp {
                regs: vp.regs.union_prefer_right(own_regs(kept(regs)).remove(tsc_register())),
                activity,
                events: set_irr(latched::write(vp.events, regs), regs),
                ..vp
            },
        ),
        regs.contains_key(TSC as nat) == offset is Some,
        offset is Some ==> o == offset->0 as int,
    ensures
        after.refines(set_state(pre.with_vp(v, vp), v, regs, activity, o)),
        crate::partition::o1::call::kept(after, before),
{
    assert forall|q: PartitionId| #[trigger] after.live(q) implies before.live(q) && after.child(
        q,
    ).space == before.child(q).space by {
        assert(after.children@[q as int] == before.children@[q as int] || q == v.partition);
    }
    crate::partition::o1::call::lemma_kept_root(before, after);
    let p = v.partition;
    let lin = pre.with_vp(v, vp);
    let post = set_state(lin, v, regs, activity, o);
    crate::partition::stats::proofs::lemma_counted_slot(before, p);
    crate::partition::stats::proofs::lemma_counted_same(before.child(p), after.child(p));
    crate::partition::stats::proofs::lemma_counted_update(
        before.children@,
        p as int,
        after.children@[p as int],
    );
    assert(pre.partitions[p] == before.child_view(p));
    assert(before.vps.hypercall_page(p) == lin.partitions[p].hypercall_page);
    if regs.dom().disjoint(page_registers()) {
        // A write of none of the synthetic MSRs' registers keeps them.
        assert(page_registers().contains(HYPERCALL as nat));
        assert(page_registers().contains(GUEST_OS_ID as nat));
        assert(page_registers().contains(REFERENCE_TSC as nat));
        assert(set_page(before.vps.hypercall_page(p), regs) == before.vps.hypercall_page(p));
    }
    assert(lin.vp(v) == vp);
    assert(lin.partitions[p].apic);
    assert(post.partitions.dom() =~= pre.partitions.dom());
    assert forall|q: PartitionId| #[trigger] after.live(q) == before.live(q) by {}
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(q).space.wf() by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] pool_of(after.frames@, q) == after.metadata(q) by {
        assert(pool_of(before.frames@, q) == before.metadata(q));
    }
    assert forall|q: PartitionId| #[trigger] after.vps.phase(q) == after.phase(q) by {
        assert(before.vps.phase(q) == before.phase(q));
    }
    assert(after.vps.vps(p).dom() =~= before.vps.vps(p).dom());
    assert forall|q: PartitionId|
        #![trigger after.vps.vps(q)]
        after.vps.vps(q).is_empty() implies after.vps.metadata(q).is_empty() by {
        if q == p {
            assert(after.vps.vps(q).contains_key(v.index));
        }
    }
    assert forall|q: PartitionId| #![trigger after.vps.vps(q)] !after.live(q) implies after.vps.vps(
        q,
    ).is_empty() by {
        assert(!before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies after.child(
        q,
    ).space.tables().disjoint(after.vps.metadata(q)) by {
        assert(before.live(q));
    }
    assert forall|q: PartitionId, i: nat|
        #![trigger after.vps.vps(q)[i]]
        after.vps.vps(q).contains_key(i) implies after.vps.vps(q)[i].run is Idle && i < MAX_VPS
        && stage_b(after.vps.vps(q)[i]) == after.child(q).apic by {
        assert(before.live(q));
        if q != p || i != v.index {
            assert(before.vps.vps(q)[i] == after.vps.vps(q)[i]);
        }
    }
    assert forall|q: PartitionId|
        #![trigger after.vps.tsc_offset(q)]
        after.live(q) implies after.vps.tsc_offset(q) == tsc_offset_of(
        after.child(q).tsc_offset,
    ) by {
        if q != p {
            assert(before.live(q));
            assert(before.vps.tsc_offset(q) == tsc_offset_of(before.child(q).tsc_offset));
        }
    }
    assert forall|q: PartitionId| q != ROOT implies (#[trigger] post.partitions.contains_key(q)
        <==> after.live(q)) by {
        assert(pre.partitions.contains_key(q) <==> before.live(q));
    }
    assert forall|q: PartitionId| #[trigger] after.live(q) implies post.partitions[q]
        == after.child_view(q) by {
        assert(before.live(q));
        if q == p {
            assert(post.partitions[q].vps =~= after.vps.vps(q));
            assert(post.partitions[q].hypercall_page == after.vps.hypercall_page(q));
            if offset is Some {
                assert(post.partitions[q].props =~= props(
                    after.child(q).tsc_offset,
                    after.child(q).apic_frequency,
                ));
            }
        } else {
            assert(after.child(q) == before.child(q));
        }
    }
    crate::partition::coverage::lemma_covers_kept(before, after);
    crate::partition::pool_side::lemma_hidden_kept(before, after);
    crate::partition::o1::table::lemma_discs_kept(before, after);
    crate::partition::o1::release::lemma_unreached_kept(before, after);
    crate::partition::o1::drops::lemma_drops_kept(before, after);
}

} // verus!
