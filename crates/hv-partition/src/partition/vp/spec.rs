// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::exit::time::{tsc_page_gfn, tsc_page_mapped};
use hv_spec::exit::{page_gfn, page_mapped};
use hv_spec::hypercall::Call;
use hv_spec::hypercall::vp::{
    cpuid_allowed_in, kept_register, page_registers, read_regs, tsc_register,
};
use hv_spec::prim::{CpuId, Frame, RegId, Regs, VpRef};
use hv_spec::state::{Activity, CpuidKey, FrameState, Partition, Phase, State, Vp};
use hv_spec::system::lock::{runs_lag, runs_settle};
use vstd::prelude::*;

use super::page::dirty_name;
use crate::partition::Reason;
use crate::partition::spec::mapped_writable;
use crate::ports::Vps;
use crate::ports::spec::{
    apic_fold, apic_held, apic_name, origin_after, record_regs, record_valid, root_page,
};
use crate::ports::vps::{
    CpuidEntry, GUEST_OS_ID, HYPERCALL, INTERNAL_ACTIVITY_STATE, INTERRUPT_STATE, MAX_VPS,
    REFERENCE_TSC, RIP, TSC,
};
use hv_spec::abi::apic::folded_name;
use hv_spec::abi::{held, reg};

verus! {

/// Frame `f` is in use for the VP calls (hv-abi's `OBJECT_IN_USE`): it's shared with a child, or
/// it's in a VP's run page.
pub open spec fn in_use(s: State, f: Frame) -> bool {
    (s.frames.contains_key(f) && s.frames[f] is Shared) || s.in_run_page(f)
}

/// The reason that hv gives for frame `f` that a new VP's run page can't take, if any, in its
/// checks' order: Access unless it's the root's RAM, and InUse if it's shared or in a VP's run
/// page (`run_page`).
pub open spec fn run_page_reason(
    frames: Map<Frame, FrameState>,
    run_page: spec_fn(Frame) -> bool,
    f: Frame,
) -> Option<Reason> {
    if !frames.contains_key(f) {
        Some(Reason::Access)
    } else if frames[f] is Shared {
        Some(Reason::InUse)
    } else if !(frames[f] is Root) {
        Some(Reason::Access)
    } else if run_page(f) {
        Some(Reason::InUse)
    } else {
        None
    }
}

/// The reason that hv gives for a CreateVp of VP `index` with the run page of frames `first` and
/// `second` that isn't valid: the first of its checks that fails, in their order. hv-spec lets hv
/// name any precondition that fails. hv's pick depends only on what this reads (T6): whether the
/// partition is a child in setup, whether it has the VP, the index, the frame table, and which
/// frames are in VPs' run pages (`run_page`), which the root picked.
pub open spec fn create_vp_reason(
    child: bool,
    setup: bool,
    has_vp: bool,
    index: nat,
    frames: Map<Frame, FrameState>,
    run_page: spec_fn(Frame) -> bool,
    first: Frame,
    second: Frame,
) -> Reason {
    if !child {
        Reason::Partition
    } else if !setup {
        Reason::State
    } else if index >= MAX_VPS as nat {
        Reason::VpIndex
    } else if has_vp {
        Reason::InUse
    } else {
        match run_page_reason(frames, run_page, first) {
            Some(r) => r,
            None => match run_page_reason(frames, run_page, second) {
                Some(r) => r,
                None => Reason::Access,
            },
        }
    }
}

/// The reason that hv gives for a SetVpCpuid whose `entries`, from the `k`-th on, hold one that it
/// refuses in a partition of stage `apic` (hv-spec's `cpuid_allowed_in`): CpuidXsave if the first
/// such entry is for leaf 0Dh, and Cpuid otherwise. With none, it's CpuidXsave, for a merged table
/// that wouldn't keep the VP's PKRU (hv-spec's `pkru_saved`). It depends only on the call's
/// entries, in their order, and the partition's stage (T6).
pub open spec fn cpuid_reason(apic: bool, entries: Seq<CpuidEntry>, k: nat) -> Reason
    decreases entries.len() - k,
{
    if k < entries.len() {
        if !cpuid_allowed_in(apic, entries[k as int]@.0, entries[k as int]@.1) {
            if entries[k as int]@.0.leaf == 0xd {
                Reason::CpuidXsave
            } else {
                Reason::Cpuid
            }
        } else {
            cpuid_reason(apic, entries, k + 1)
        }
    } else {
        Reason::CpuidXsave
    }
}

/// A call that needs VP `v` idle found it running on a CPU other than `me`, the caller's: it takes
/// effect in `lin`, `pre` once that CPU's dispatch ran the VP, where `v` is a child's VP that
/// isn't idle. The lock holder's view stays `pre`, since dispatches are invisible from inside the
/// lock, and lags behind `lin` only in the VPs that other CPUs run (`runs_lag`), so other CPUs'
/// runs also reach `pre` from `lin`, as T7's last step has them (hv-spec's
/// `env::proofs::reverse::lemma_runs_lag`).
pub open spec fn hold_failed(pre: State, lin: State, v: VpRef, me: CpuId) -> bool {
    &&& lin.is_child(v.partition)
    &&& lin.has_vp(v)
    &&& !(lin.vp(v).run is Idle)
    &&& runs_settle(pre, lin, me)
    &&& runs_lag(pre, lin, me)
}

/// The register names in `names`.
pub open spec fn names_of(names: Seq<u32>) -> Set<RegId>
    decreases names.len(),
{
    if names.len() == 0 {
        Set::empty()
    } else {
        names_of(names.drop_last()).insert(names.last() as nat)
    }
}

/// Name `n` names a register of the VPs of child `p` in `s` (hv-spec's `decode::vp::vp_register`):
/// one of v0's; for a stage B child, one that only a stage B VP has (`ports::spec::apic_name`), and
/// for any other partition, one of the held events' (hv-spec's `abi::held`); or one of the child's
/// synthetic MSRs' while hv keeps their page (hv-spec's `vp::kept_register`).
pub open spec fn named<V: Vps>(s: State, p: nat, n: nat) -> bool {
    ||| V::known(n)
    ||| apic_name(n) && s.is_child(p) && s.partitions[p].apic
    ||| held::names().contains(n) && !(s.is_child(p) && s.partitions[p].apic)
    ||| s.is_child(p) && kept_register(s.partitions[p], n)
}

/// Name `n` is one of the synthetic MSRs' registers whose page hv keeps, as `kept` says of the
/// hypercall page (`kept.0`) and the reference TSC page (`kept.1`): hv-spec's
/// `vp::kept_register` of a partition whose pages `kept` describes.
pub open spec fn page_named(kept: (bool, bool), n: nat) -> bool {
    &&& page_registers().contains(n)
    &&& if n == REFERENCE_TSC as nat {
        kept.1
    } else {
        kept.0
    }
}

/// `target` says where SetVpRegisters' pairs, whose registers are `pr`, put child `part`'s
/// reference TSC page, as `set_hold` finds it: `Err` when the child doesn't take the reference TSC
/// MSR's value (hv-spec's `exit::time::tsc_page_mapped`), and `Ok(None)` when the pairs don't set
/// the MSR to a 64-bit value.
pub open spec fn tsc_target_of(part: Partition, pr: Regs, target: Result<Option<u64>, ()>) -> bool {
    let t = REFERENCE_TSC as nat;
    if pr.contains_key(t) && pr[t] <= u64::MAX as int {
        target is Ok == tsc_page_mapped(part, pr[t] as nat)
    } else {
        target matches Ok(None)
    }
}

/// Registers `regs`, which a stage B VP's SetVpRegisters sets, hold the TSC and the synthetic MSRs
/// exactly where `rr`, its record's pairs' registers, do, and the MSRs at their values there,
/// which fit in 64 bits. Opaque, so that `write_apic_registers` passes it from `lemma_apic_set` to
/// `write_record` whole, outside its own query.
#[verifier::opaque]
pub open spec fn record_regs_agree(regs: Regs, rr: Regs) -> bool {
    let (h, g, t) = (HYPERCALL as nat, GUEST_OS_ID as nat, REFERENCE_TSC as nat);
    &&& regs.contains_key(TSC as nat) == rr.contains_key(TSC as nat)
    &&& regs.contains_key(h) == rr.contains_key(h)
    &&& rr.contains_key(h) ==> regs[h] == rr[h] && 0 <= rr[h] <= u64::MAX as int
    &&& regs.contains_key(g) == rr.contains_key(g)
    &&& rr.contains_key(g) ==> regs[g] == rr[g] && 0 <= rr[g] <= u64::MAX as int
    &&& regs.contains_key(t) == rr.contains_key(t)
    &&& rr.contains_key(t) ==> regs[t] == rr[t] && 0 <= rr[t] <= u64::MAX as int
}

/// Partition `part` takes the pages that the registers `pr`, which a call's pairs set, name: a
/// hypercall MSR, or a reference TSC MSR, that fits in 64 bits and enables its page, or moves an
/// enabled one, names a guest page that the child maps with write access (`exit::page_mapped`,
/// `exit::time::tsc_page_mapped`). Opaque, so that `write_apic_registers` hands its premise to
/// `lemma_apic_set` as one fact, outside its own query (#2354).
#[verifier::opaque]
pub open spec fn pages_mapped(part: Partition, pr: Regs) -> bool {
    let (h, t) = (HYPERCALL as nat, REFERENCE_TSC as nat);
    &&& pr.contains_key(h) && pr[h] <= u64::MAX as int ==> page_mapped(part, pr[h] as nat)
    &&& pr.contains_key(t) && pr[t] <= u64::MAX as int ==> tsc_page_mapped(part, pr[t] as nat)
}

/// The pages' targets `target` and `tsc_target`, where a call's pairs put the hypercall page and
/// the reference TSC page if they move them (`Ok(Some(_))`), are root pages of `frames`, the root's
/// RAM (`ports::spec::root_page`). Opaque, so that the writers of both stages hand it to
/// `regs::write_page_regs` as one fact, outside their own queries (#2354).
#[verifier::opaque]
pub open spec fn targets_rooted(
    frames: Map<Frame, FrameState>,
    target: Result<Option<u64>, ()>,
    tsc_target: Result<Option<u64>, ()>,
) -> bool {
    &&& target matches Ok(Some(f)) ==> root_page(frames, f as nat)
    &&& tsc_target matches Ok(Some(f)) ==> root_page(frames, f as nat)
}

/// The pages' targets `target` and `tsc_target`, where a call's pairs put the hypercall page and
/// the reference TSC page if they move them (`Ok(Some(_))`), are the frames that child `part` maps
/// with write access at the guest pages that registers `regs` name in the hypercall MSR and the
/// reference TSC MSR (`page_target`, `tsc_target`). Opaque, so that the calls from `set_hold` to
/// `regs::write_page_regs` hand it on as one fact, outside their own queries (#2354).
#[verifier::opaque]
pub open spec fn targets_mapped(
    part: Partition,
    regs: Regs,
    target: Result<Option<u64>, ()>,
    tsc_target: Result<Option<u64>, ()>,
) -> bool {
    let (h, t) = (HYPERCALL as nat, REFERENCE_TSC as nat);
    &&& target matches Ok(Some(f)) ==> regs.contains_key(h) && mapped_writable(
        part,
        page_gfn(regs[h] as nat),
        f as nat,
    )
    &&& tsc_target matches Ok(Some(f)) ==> regs.contains_key(t) && mapped_writable(
        part,
        tsc_page_gfn(regs[t] as nat),
        f as nat,
    )
}

/// What `set_hold` finds of the pages' targets `target` and `tsc_target`, where SetVpRegisters'
/// pairs, whose registers are `pr`, put child `part`'s hypercall page and reference TSC page: each
/// is `Err` exactly when the child doesn't take the pairs' value of the page's MSR (hv-spec's
/// `exit::page_mapped`, `tsc_target_of`), and `Ok(None)` if the pairs don't set the MSR to a 64-bit
/// value; one that moves a page, `Ok(Some(f))`, is the frame that `targets_mapped` gives, a root
/// page of `frames` (`ports::spec::root_page`). Opaque, so that the hold's other callers,
/// SetVpState's, which pass no pairs, don't carry it (#2354): SetVpRegisters' callers reveal it.
#[verifier::opaque]
pub open spec fn targets_found(
    frames: Map<Frame, FrameState>,
    part: Partition,
    pr: Regs,
    target: Result<Option<u64>, ()>,
    tsc_target: Result<Option<u64>, ()>,
) -> bool {
    let h = HYPERCALL as nat;
    &&& if pr.contains_key(h) && pr[h] <= u64::MAX as int {
        target is Ok == page_mapped(part, pr[h] as nat)
    } else {
        target matches Ok(None)
    }
    &&& target matches Ok(Some(f)) ==> root_page(frames, f as nat)
    &&& tsc_target_of(part, pr, tsc_target)
    &&& tsc_target matches Ok(Some(f)) ==> root_page(frames, f as nat)
    &&& targets_mapped(part, pr, target, tsc_target)
}

/// The registers that `pairs` give, by name and value: a later pair for a name replaces an earlier
/// one, as in a list of `RegisterAssoc`s.
pub open spec fn regs_of(pairs: Seq<(u32, u128)>) -> Regs
    decreases pairs.len(),
{
    if pairs.len() == 0 {
        Map::empty()
    } else {
        regs_of(pairs.drop_last()).insert(pairs.last().0 as nat, pairs.last().1 as int)
    }
}

/// What register `name` reads as in `regs`: its value there, or its reset value if `regs` doesn't
/// hold it (hv-abi's `reg_value`).
pub open spec fn reg_value<V: Vps>(regs: Regs, name: RegId) -> int {
    if regs.contains_key(name) {
        regs[name]
    } else {
        V::reset_value(name)
    }
}

/// `lin` is `pre` once the lock holder refreshed VP `v` from its record, as it finds the VP when it
/// holds it: the dispatches since the last call on the VP may have changed its registers, its
/// activity, and its pending events. The call on the VP takes effect in `lin`.
pub open spec fn refreshed(pre: State, lin: State, v: VpRef) -> bool {
    let vp = lin.vp(v);
    &&& pre.has_vp(v)
    &&& lin == pre.with_vp(
        v,
        Vp { regs: vp.regs, activity: vp.activity, events: vp.events, ..pre.vp(v) },
    )
}

/// Only the addressed VP can be refreshed before AssertInterrupt takes effect. Stage A posts an
/// event without reading a side; in setup the table already owns the receiver.
pub open spec fn addressed_at(pre: State, lin: State, v: VpRef) -> bool {
    let part = pre.partitions[v.partition];
    &&& refreshed(pre, lin, v)
    &&& (!part.apic || part.phase is Setup) ==> lin == pre
}

/// GetVpState's output for registers `ids` of VP `v` in `s`, with the register page's dirty fields
/// `dirty`, when the VP's TSC reads as `tsc`: what hv-spec's `read_regs` reads, the hypercall
/// page's registers included, but the TSC.
pub open spec fn state_out(s: State, v: VpRef, ids: Set<RegId>, dirty: Regs, tsc: int) -> Regs {
    let regs = read_regs(s, v, ids, dirty).remove(tsc_register());
    if ids.contains(tsc_register()) {
        regs.insert(tsc_register(), tsc)
    } else {
        regs
    }
}

/// Pair `k` is the last in `pairs` that names its register.
pub open spec fn last(pairs: Seq<(u32, u128)>, k: int) -> bool {
    forall|j: int| #![trigger pairs[j]] k < j < pairs.len() ==> pairs[j].0 != pairs[k].0
}

/// Interrupt state `value` without an STI or MOV SS shadow: with bit 0 clear (hv-spec's
/// `decode::vp::without_shadow`).
pub open spec fn without_shadow(value: int) -> int {
    value - value % 2
}

/// The registers that SetVpRegisters takes from VP `vp`'s register page, whose dirty fields are
/// `dirty`: those fields, and with a dirty RIP the interrupt state without a shadow, since the VMM
/// sets RIP when it completes the instruction that exited (hv-spec's `decode::vp::taken`).
pub open spec fn taken<V: Vps>(dirty: Regs, vp: Vp) -> Regs {
    if dirty.contains_key(RIP as nat) {
        dirty.insert(
            INTERRUPT_STATE as nat,
            without_shadow(reg_value::<V>(vp.regs, INTERRUPT_STATE as nat)),
        )
    } else {
        dirty
    }
}

/// SetVpRegisters on VP `v` in `s`, with the input's registers `pairs` and the register page's
/// dirty fields `dirty`: it sets the fields that it takes from the page, below the input's
/// registers, and makes the VP active if the input writes its internal activity state (hv-spec's
/// `decode::vp::registers_call`).
pub open spec fn set_registers<V: Vps>(s: State, v: VpRef, pairs: Regs, dirty: Regs) -> Call {
    Call::SetVpState {
        vp: v,
        regs: taken::<V>(dirty, s.vp(v)).union_prefer_right(pairs),
        activity: if pairs.contains_key(INTERNAL_ACTIVITY_STATE as nat) {
            Activity::Active
        } else {
            s.vp(v).activity
        },
    }
}

/// SetVpRegisters' input `pairs` for a stage B child name registers that the call sets: v0's, the
/// hypercall page's, and those that only a stage B VP has (`ports::spec::apic_name`) (hv-spec's
/// `decode::vp::vp_register`). The call takes the interrupt state that a dirty RIP clears.
pub open spec fn apic_lists<V: Vps>(pairs: Seq<(u32, u128)>) -> bool {
    &&& V::known(INTERRUPT_STATE as nat)
    &&& forall|k: int|
        #![trigger pairs[k]]
        0 <= k < pairs.len() ==> {
            ||| V::known(pairs[k].0 as nat)
            ||| page_registers().contains(pairs[k].0 as nat)
            ||| apic_name(pairs[k].0 as nat)
        }
}

/// The input's `pairs` that name the record's registers rather than the APIC side's
/// (`ports::spec::apic_held`), the first `k`'s, in their order, but those for the PIC origin,
/// which the call writes after them (`ports::spec::origin_after`): what the record's writes of a
/// stage B SetVpRegisters take.
pub open spec fn record_entries(pairs: Seq<(u32, u128)>, k: nat) -> Seq<(u32, u128)>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        let rest = record_entries(pairs, (k - 1) as nat);
        if apic_held(pairs[k - 1].0 as nat) || pairs[k - 1].0
            == name::PENDING_INTERRUPTION_ORIGIN.0 {
            rest
        } else {
            rest.push(pairs[k - 1])
        }
    }
}

/// The record's registers that a stage B SetVpRegisters' input `pairs` give
/// (`ports::spec::record_regs`), as their record's pairs (`record_entries`) give them: the pairs'
/// own for every name that the APIC side doesn't hold, with the pending interruption's PIC origin
/// cleared if they set the pending interruption (`ports::spec::origin_kept`), then set as the last
/// pair for it sets it if no pair for the pending interruption follows
/// (`ports::spec::origin_after`), and none that the side folds (`abi::apic::folded_name`). The
/// table's calls hand such facts on as one, which a call's own query matches at little cost.
pub open spec fn records_regs(pairs: Seq<(u32, u128)>) -> bool {
    let (rr, pr, er) = (
        record_regs(pairs, pairs.len()),
        regs_of(pairs),
        regs_of(record_entries(pairs, pairs.len())),
    );
    let kept = if er.contains_key(reg(name::PENDING_INTERRUPTION)) {
        er.insert(reg(name::PENDING_INTERRUPTION_ORIGIN), 0)
    } else {
        er
    };
    &&& rr == match origin_after(pairs, pairs.len()) {
        Some(value) => kept.insert(reg(name::PENDING_INTERRUPTION_ORIGIN), value as int),
        None => kept,
    }
    &&& forall|n: nat|
        #![trigger rr.contains_key(n)]
        #![trigger pr.contains_key(n)]
        !apic_held(n) && n != reg(name::PENDING_INTERRUPTION_ORIGIN) ==> rr.contains_key(n)
            == pr.contains_key(n) && (rr.contains_key(n) ==> rr[n] == pr[n])
    &&& forall|n: RegId| #[trigger] rr.contains_key(n) ==> !folded_name(n)
}

/// The register page's dirty fields `fields`, as SetVpRegisters takes them: they name distinct
/// registers that the page holds (`page::dirty_name`).
pub open spec fn dirty_list(fields: Seq<(u32, u128)>) -> bool {
    &&& forall|k: int| 0 <= k < fields.len() ==> dirty_name(#[trigger] fields[k].0 as nat)
    &&& forall|a: int, b: int|
        #![trigger fields[a], fields[b]]
        0 <= a < b < fields.len() ==> fields[a].0 != fields[b].0
}

/// Registers `regs` that a stage B SetVpRegisters takes from the register page name none that the
/// APIC side folds (`abi::apic::folded_name`), nor the hypercall page's or the TSC.
pub open spec fn page_taken(regs: Regs) -> bool {
    forall|n: RegId| #[trigger]
        regs.contains_key(n) ==> !folded_name(n) && !page_registers().contains(n) && n != TSC as nat
}

/// SetVpRegisters on stage B VP `v` in `s`, with the input's `pairs`, in their order, and the
/// register page's dirty fields `dirty`, once the APIC side's fold of the pairs succeeds
/// (`ports::spec::apic_fold`): it sets the fields that it takes from the page, below the side's
/// writes and the record's registers (`ports::spec::record_regs`), and leaves the fold's activity,
/// as hv-spec's stage B decoding does (`decode::vp::registers_call`, through
/// `ports::fold::lemma_folded`). The fold writes the internal activity state, so the call doesn't
/// make the VP active itself.
pub open spec fn apic_registers<V: Vps>(
    s: State,
    v: VpRef,
    pairs: Seq<(u32, u128)>,
    dirty: Regs,
) -> Call {
    let (w, activity) = apic_fold(s.vp(v), pairs, pairs.len())->Some_0;
    Call::SetVpState {
        vp: v,
        regs: taken::<V>(dirty, s.vp(v)).union_prefer_right(
            w.union_prefer_right(record_regs(pairs, pairs.len())),
        ),
        activity,
    }
}

/// A stage B SetVpRegisters' checks of VP `v` in `s`, before it writes any register, with the
/// input's `pairs` and the register page's dirty fields `dirty`: every field that it takes from
/// the page, the pairs that name a register that the APIC side holds, which are its fold's, all
/// or none, each against the VP as the earlier ones left it (`ports::spec::apic_fold`), and the
/// others, which are the record's, even one that a later pair replaces
/// (`ports::spec::record_valid`).
pub open spec fn apic_checks<V: Vps>(
    s: State,
    v: VpRef,
    pairs: Seq<(u32, u128)>,
    dirty: Regs,
) -> bool {
    let vp = s.vp(v);
    &&& record_valid(vp, pairs, pairs.len())
    &&& apic_fold(vp, pairs, pairs.len()) is Some
    &&& valid_all::<V>(vp.cpuid, taken::<V>(dirty, vp))
}

/// The registers that SetVpRegisters writes: the register page's dirty fields `dirty`, with the
/// interrupt state `state` that a dirty RIP takes, below the input's registers `pairs`.
pub open spec fn written(dirty: Regs, state: Option<u128>, pairs: Regs) -> Regs {
    let taken = match state {
        Some(value) => dirty.insert(INTERRUPT_STATE as nat, value as int),
        None => dirty,
    };
    taken.union_prefer_right(pairs)
}

/// A VP with CPUID table `cpuid` may hold each register of `regs` with its value there.
pub open spec fn valid_all<V: Vps>(cpuid: Map<CpuidKey, (nat, nat, nat, nat)>, regs: Regs) -> bool {
    forall|n: RegId| #[trigger] regs.contains_key(n) ==> V::value_valid(cpuid, n, regs[n])
}

/// A VP with CPUID table `cpuid` may hold each of the input's `pairs`, later ones for a name
/// included: SetVpRegisters checks every pair before it writes any (hv-spec's
/// `decode::vp::written`).
pub open spec fn pairs_valid<V: Vps>(
    cpuid: Map<CpuidKey, (nat, nat, nat, nat)>,
    pairs: Seq<(u32, u128)>,
) -> bool {
    forall|k: int|
        #![trigger pairs[k]]
        0 <= k < pairs.len() ==> V::value_valid(cpuid, pairs[k].0 as nat, pairs[k].1 as int)
}

/// SetVpRegisters' lists: the input's `pairs` name registers that v0 knows, or the hypercall
/// page's, and the register page's dirty fields `dirty` name distinct ones that v0 knows, but
/// neither the TSC, the interrupt state, nor the pending interruption, which the page doesn't hold.
pub open spec fn lists<V: Vps>(pairs: Seq<(u32, u128)>, dirty: Seq<(u32, u128)>) -> bool {
    &&& V::known(INTERRUPT_STATE as nat)
    &&& forall|k: int|
        0 <= k < pairs.len() ==> V::known(#[trigger] pairs[k].0 as nat)
            || page_registers().contains(pairs[k].0 as nat)
    &&& forall|k: int|
        #![trigger dirty[k]]
        0 <= k < dirty.len() ==> V::known(dirty[k].0 as nat) && dirty[k].0 != TSC && dirty[k].0
            != INTERRUPT_STATE && dirty[k].0 != name::PENDING_INTERRUPTION.0
    &&& forall|j: int, k: int|
        #![trigger dirty[j], dirty[k]]
        0 <= j < k < dirty.len() ==> dirty[j].0 != dirty[k].0
}

/// What `lists` says, but the input's `pairs` may name the held events' registers too (hv-spec's
/// `abi::held`), as SetVpRegisters of a stage A VP has them: the VP's slot keeps those events, not
/// its record.
pub open spec fn settable<V: Vps>(pairs: Seq<(u32, u128)>, dirty: Seq<(u32, u128)>) -> bool {
    &&& V::known(INTERRUPT_STATE as nat)
    &&& forall|k: int|
        0 <= k < pairs.len() ==> V::known(#[trigger] pairs[k].0 as nat)
            || page_registers().contains(pairs[k].0 as nat) || held::names().contains(
            pairs[k].0 as nat,
        )
    &&& forall|k: int|
        #![trigger dirty[k]]
        0 <= k < dirty.len() ==> V::known(dirty[k].0 as nat) && dirty[k].0 != TSC && dirty[k].0
            != INTERRUPT_STATE && dirty[k].0 != name::PENDING_INTERRUPTION.0
    &&& forall|j: int, k: int|
        #![trigger dirty[j], dirty[k]]
        0 <= j < k < dirty.len() ==> dirty[j].0 != dirty[k].0
}

/// The registers of `regs` that a set call writes in a VP's record: all but the TSC, which sets the
/// child's TSC offset, the hypercall page's, which the partition keeps, and, in stage A, the held
/// events' (hv-spec's `abi::held`), which the VP's slot keeps.
pub open spec fn recorded(regs: Regs) -> Regs {
    regs.remove(TSC as nat).remove_keys(page_registers()).remove_keys(held::names())
}

/// VP `i` of child `p` is still: its child is in setup, or the lock holder holds it.
pub open spec fn still<V: Vps>(vps: V, p: nat, i: nat) -> bool {
    vps.phase(p) == Some(Phase::Setup) || vps.held() == Some(VpRef { partition: p, index: i })
}

/// `after` is the VP directory `before` with at most child `p`'s VPs changed.
pub open spec fn only_vps<V: Vps>(before: V, after: V, p: nat) -> bool {
    &&& after.wf()
    &&& forall|q: nat| q != p ==> #[trigger] after.vps(q) == before.vps(q)
    &&& forall|q: nat| #[trigger] after.phase(q) == before.phase(q)
    &&& forall|q: nat| #[trigger] after.metadata(q) == before.metadata(q)
    &&& forall|q: nat| #[trigger] after.tsc_offset(q) == before.tsc_offset(q)
    &&& forall|q: nat| #[trigger] after.msrs(q) == before.msrs(q)
    &&& forall|q: nat| #[trigger] after.hypercall_page(q) == before.hypercall_page(q)
    &&& after.held() == before.held()
    &&& after.cpus() == before.cpus()
    &&& after.enterable() == before.enterable()
}

} // verus!
