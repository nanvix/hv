// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_spec::env::runs_settle;
use hv_spec::hypercall::Call;
use hv_spec::hypercall::vp::tsc_register;
use hv_spec::prim::{CpuId, Frame, RegId, Regs, VpRef};
use hv_spec::state::{Activity, CpuidKey, Phase, State, Vp};
use vstd::prelude::*;

use crate::ports::Vps;
use crate::ports::vps::{INTERNAL_ACTIVITY_STATE, INTERRUPT_STATE, RIP, TSC};

verus! {

/// Frame `f` is in use for the VP calls (hv-abi's `OBJECT_IN_USE`): it's shared with a child, or
/// it's in a VP's run page.
pub open spec fn in_use(s: State, f: Frame) -> bool {
    (s.frames.contains_key(f) && s.frames[f] is Shared) || s.in_run_page(f)
}

/// A call that needs VP `v` idle found it running on a CPU other than `me`, the caller's: it takes
/// effect in `lin`, `pre` once that CPU's dispatch ran the VP, where `v` is a child's VP that
/// isn't idle. The lock holder's view stays `pre`, since dispatches are invisible from inside the
/// lock.
pub open spec fn hold_failed(pre: State, lin: State, v: VpRef, me: CpuId) -> bool {
    &&& lin.is_child(v.partition)
    &&& lin.has_vp(v)
    &&& !(lin.vp(v).run is Idle)
    &&& runs_settle(pre, lin, me)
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

/// GetVpState's output for registers `ids` of VP `v` in `s`, with the register page's dirty fields
/// `dirty`, when the VP's TSC reads as `tsc`.
pub open spec fn state_out(s: State, v: VpRef, ids: Set<RegId>, dirty: Regs, tsc: int) -> Regs {
    let regs = s.vp(v).regs.union_prefer_right(dirty).restrict(ids).remove(tsc_register());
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

/// SetVpRegisters' lists: the input's `pairs` name registers that v0 knows, and the register
/// page's dirty fields `dirty` name distinct ones that v0 knows, but neither the TSC nor the
/// interrupt state.
pub open spec fn lists<V: Vps>(pairs: Seq<(u32, u128)>, dirty: Seq<(u32, u128)>) -> bool {
    &&& V::known(INTERRUPT_STATE as nat)
    &&& forall|k: int| 0 <= k < pairs.len() ==> V::known(#[trigger] pairs[k].0 as nat)
    &&& forall|k: int|
        #![trigger dirty[k]]
        0 <= k < dirty.len() ==> V::known(dirty[k].0 as nat) && dirty[k].0 != TSC && dirty[k].0
            != INTERRUPT_STATE
    &&& forall|j: int, k: int|
        #![trigger dirty[j], dirty[k]]
        0 <= j < k < dirty.len() ==> dirty[j].0 != dirty[k].0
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
    &&& after.held() == before.held()
    &&& after.cpus() == before.cpus()
}

} // verus!
