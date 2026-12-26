// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SetVpRegisters' register lists: the input's `RegisterAssoc`s, where a later pair for a name
//! replaces an earlier one, over the fields that the VMM changed in the VP's register page and the
//! interrupt state that a dirty RIP takes. The call checks every pair's value, and each value that
//! it would leave in a register, before it writes any, all or none, and then writes only the values
//! that stay, so that a register never holds a value that it can't.

use vstd::prelude::*;

use super::lookup;
#[cfg(verus_only)]
use super::spec::{
    last, lists, only_vps, pairs_valid, recorded, regs_of, settable, still, targets_mapped,
    targets_rooted, valid_all, written,
};
#[cfg(verus_only)]
use crate::ports::spec::{
    held_regs, hypercall_frame, hypercall_stored, lemma_hypercall_frame, lemma_tsc_frame,
    origin_kept, set_regs, stage_b, tsc_frame, tsc_stored,
};
use crate::ports::vps::{
    GUEST_OS_ID, HELD_EVENTS0, HELD_EVENTS1, HYPERCALL, INTERRUPT_STATE, REFERENCE_TSC, TSC,
};
use crate::ports::{Stores, Vps};
#[cfg(verus_only)]
use hv_abi_verus::register::register_name as name;
use hv_mm::frames::Frames;
#[cfg(verus_only)]
use hv_spec::abi::decode::vp::known_register;
#[cfg(verus_only)]
use hv_spec::abi::{held, reg};
#[cfg(verus_only)]
use hv_spec::hypercall::vp::{page_registers, set_page};
#[cfg(verus_only)]
use hv_spec::prim::RegId;
use hv_spec::prim::Regs;
use hv_spec::state::Partition;
#[cfg(verus_only)]
use hv_spec::state::Vp;

#[cfg(test)]
mod tests;

verus! {

/// Whether pair `k` is the last in `pairs` that names its register.
pub fn is_last(pairs: &[(u32, u128)], k: usize) -> (r: bool)
    requires
        k < pairs@.len(),
    ensures
        r == last(pairs@, k as int),
{
    let name = pairs[k].0;
    let mut j = k + 1;
    while j < pairs.len()
        invariant
            k < j <= pairs@.len(),
            name == pairs@[k as int].0,
            forall|m: int| #![trigger pairs@[m]] k < m < j ==> pairs@[m].0 != name,
        decreases pairs@.len() - j,
    {
        if pairs[j].0 == name {
            return false;
        }
        j += 1;
    }
    true
}

/// Whether VP `i` of child `p` may hold each of the input's `pairs`, those that a later pair
/// replaces included.
pub fn pairs_ok<V: Vps>(vps: &V, p: u16, i: u32, pairs: &[(u32, u128)]) -> (ok: bool)
    requires
        vps.wf(),
        vps.vps(p as nat).contains_key(i as nat),
        settable::<V>(pairs@, Seq::empty()),
    ensures
        ok == pairs_valid::<V>(vps.vps(p as nat)[i as nat].cpuid, pairs@),
{
    let ghost cpuid = vps.vps(p as nat)[i as nat].cpuid;
    let mut k: usize = 0;
    while k < pairs.len()
        invariant
            k <= pairs@.len(),
            vps.wf(),
            vps.vps(p as nat).contains_key(i as nat),
            cpuid == vps.vps(p as nat)[i as nat].cpuid,
            settable::<V>(pairs@, Seq::empty()),
            forall|m: int|
                #![trigger pairs@[m]]
                0 <= m < k ==> V::value_valid(cpuid, pairs@[m].0 as nat, pairs@[m].1 as int),
        decreases pairs@.len() - k,
    {
        if !vps.check(p, i, pairs[k].0, pairs[k].1) {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether VP `i` of child `p` may hold each register that a call that sets its state takes from
/// its register page, whatever the call sets over them: the dirty fields `dirty`, and the
/// interrupt state `state` that a dirty RIP takes (hv-spec's `decode::vp::merged`).
pub fn taken_ok<V: Vps>(vps: &V, p: u16, i: u32, dirty: &[(u32, u128)], state: Option<u128>) -> (ok:
    bool)
    requires
        vps.wf(),
        vps.vps(p as nat).contains_key(i as nat),
        lists::<V>(Seq::empty(), dirty@),
    ensures
        ok == valid_all::<V>(
            vps.vps(p as nat)[i as nat].cpuid,
            written(regs_of(dirty@), state, Map::empty()),
        ),
{
    let ghost cpuid = vps.vps(p as nat)[i as nat].cpuid;
    let ghost d = regs_of(dirty@);
    let ghost w = written(d, state, Map::empty());
    let mut k: usize = 0;
    while k < dirty.len()
        invariant
            k <= dirty@.len(),
            vps.wf(),
            vps.vps(p as nat).contains_key(i as nat),
            cpuid == vps.vps(p as nat)[i as nat].cpuid,
            lists::<V>(Seq::empty(), dirty@),
            d == regs_of(dirty@),
            w == written(d, state, Map::empty()),
            forall|m: int|
                #![trigger dirty@[m]]
                0 <= m < k ==> V::value_valid(cpuid, dirty@[m].0 as nat, dirty@[m].1 as int),
        decreases dirty@.len() - k,
    {
        let (name, value) = dirty[k];
        if !vps.check(p, i, name, value) {
            proof {
                super::proofs::lemma_regs_of_last(dirty@, k as int, name as nat);
                assert(w.contains_key(name as nat) && w[name as nat] == value as int);
            }
            return false;
        }
        k += 1;
    }
    let state_ok = match state {
        Some(value) => vps.check(p, i, INTERRUPT_STATE, value),
        None => true,
    };
    if !state_ok {
        proof {
            assert(w.contains_key(INTERRUPT_STATE as nat));
        }
        return false;
    }
    proof {
        assert forall|n: RegId| #[trigger] w.contains_key(n) implies V::value_valid(
            cpuid,
            n,
            w[n],
        ) by {
            if !(n == INTERRUPT_STATE as nat && state is Some) {
                let m = super::proofs::lemma_regs_of_present(dirty@, n);
            }
        }
    }
    true
}

/// Whether VP `i` of child `p` may hold each register that SetVpRegisters writes, with its value:
/// the input's `pairs`, over the register page's dirty fields `dirty` and the interrupt state
/// `state` that a dirty RIP takes.
pub fn values_ok<V: Vps>(
    vps: &V,
    p: u16,
    i: u32,
    pairs: &[(u32, u128)],
    dirty: &[(u32, u128)],
    state: Option<u128>,
) -> (ok: bool)
    requires
        vps.wf(),
        vps.vps(p as nat).contains_key(i as nat),
        settable::<V>(pairs@, dirty@),
    ensures
        ok == valid_all::<V>(
            vps.vps(p as nat)[i as nat].cpuid,
            written(regs_of(dirty@), state, regs_of(pairs@)),
        ),
{
    let ghost cpuid = vps.vps(p as nat)[i as nat].cpuid;
    let ghost (d, pr) = (regs_of(dirty@), regs_of(pairs@));
    let ghost w = written(d, state, pr);
    let mut k: usize = 0;
    while k < pairs.len()
        invariant
            k <= pairs@.len(),
            vps.wf(),
            vps.vps(p as nat).contains_key(i as nat),
            cpuid == vps.vps(p as nat)[i as nat].cpuid,
            settable::<V>(pairs@, dirty@),
            d == regs_of(dirty@),
            pr == regs_of(pairs@),
            w == written(d, state, pr),
            forall|m: int|
                #![trigger pairs@[m]]
                0 <= m < k && last(pairs@, m) ==> V::value_valid(
                    cpuid,
                    pairs@[m].0 as nat,
                    pairs@[m].1 as int,
                ),
        decreases pairs@.len() - k,
    {
        if is_last(pairs, k) && !vps.check(p, i, pairs[k].0, pairs[k].1) {
            proof {
                super::proofs::lemma_regs_of_last(pairs@, k as int, pairs@[k as int].0 as nat);
                assert(w.contains_key(pairs@[k as int].0 as nat));
            }
            return false;
        }
        k += 1;
    }
    proof {
        assert forall|n: RegId| #[trigger] pr.contains_key(n) implies V::value_valid(
            cpuid,
            n,
            pr[n],
        ) by {
            let m = super::proofs::lemma_regs_of_present(pairs@, n);
        }
    }
    let mut k: usize = 0;
    while k < dirty.len()
        invariant
            k <= dirty@.len(),
            vps.wf(),
            vps.vps(p as nat).contains_key(i as nat),
            cpuid == vps.vps(p as nat)[i as nat].cpuid,
            settable::<V>(pairs@, dirty@),
            d == regs_of(dirty@),
            pr == regs_of(pairs@),
            w == written(d, state, pr),
            forall|m: int|
                #![trigger dirty@[m]]
                0 <= m < k && !pr.contains_key(dirty@[m].0 as nat) ==> V::value_valid(
                    cpuid,
                    dirty@[m].0 as nat,
                    dirty@[m].1 as int,
                ),
        decreases dirty@.len() - k,
    {
        let (name, value) = dirty[k];
        if lookup(pairs, name).is_none() && !vps.check(p, i, name, value) {
            proof {
                super::proofs::lemma_regs_of_last(dirty@, k as int, name as nat);
                assert(w.contains_key(name as nat));
            }
            return false;
        }
        k += 1;
    }
    let takes = state.is_some() && lookup(pairs, INTERRUPT_STATE).is_none();
    if takes {
        let value = state.unwrap();
        if !vps.check(p, i, INTERRUPT_STATE, value) {
            proof {
                assert(w.contains_key(INTERRUPT_STATE as nat));
            }
            return false;
        }
    }
    proof {
        assert forall|n: RegId| #[trigger] w.contains_key(n) implies V::value_valid(
            cpuid,
            n,
            w[n],
        ) by {
            if !pr.contains_key(n) && !(n == INTERRUPT_STATE as nat && state is Some) {
                let m = super::proofs::lemma_regs_of_present(dirty@, n);
            }
        }
    }
    true
}

/// Writes the registers that SetVpRegisters sets, but the TSC, the hypercall page's, and the held
/// events' (`spec::recorded`), which the call handles, into VP `i` of child `p`, which is still,
/// and which may hold each of them: the input's `pairs`, over the register page's dirty fields
/// `dirty` and the interrupt state `state` that a dirty RIP takes. Only the values that stay are
/// written. A pair that sets a stage B VP's pending interruption clears its PIC origin
/// (`ports::spec::origin_kept`). A list that can't name the held events' registers (`spec::lists`)
/// leaves none of them out.
pub fn write<V: Vps>(
    vps: &mut V,
    p: u16,
    i: u32,
    pairs: &[(u32, u128)],
    dirty: &[(u32, u128)],
    state: Option<u128>,
)
    requires
        old(vps).wf(),
        old(vps).vps(p as nat).contains_key(i as nat),
        still(*old(vps), p as nat, i as nat),
        settable::<V>(pairs@, dirty@),
        valid_all::<V>(
            old(vps).vps(p as nat)[i as nat].cpuid,
            written(regs_of(dirty@), state, regs_of(pairs@)),
        ),
    ensures
        only_vps(*old(vps), *final(vps), p as nat),
        ({
            let vp = old(vps).vps(p as nat)[i as nat];
            let w = written(regs_of(dirty@), state, regs_of(pairs@));
            final(vps).vps(p as nat) == old(vps).vps(p as nat).insert(
                i as nat,
                Vp {
                    regs: origin_kept(
                        vp,
                        regs_of(pairs@),
                        vp.regs.union_prefer_right(
                            if lists::<V>(pairs@, dirty@) {
                                w.remove(TSC as nat).remove_keys(page_registers())
                            } else {
                                recorded(w)
                            },
                        ),
                    ),
                    ..vp
                },
            )
        }),
{
    let ghost vp = vps.vps(p as nat)[i as nat];
    let ghost (d, pr) = (regs_of(dirty@), regs_of(pairs@));
    let ghost w = written(d, state, pr);
    let ghost mut regs = vp.regs;
    proof {
        let none = Seq::<(u32, u128)>::empty();
        assert(dirty@.take(0) =~= none);
        assert(regs_of(none) == Map::<RegId, int>::empty());
        assert(regs =~= vp.regs.union_prefer_right(regs_of(none).remove_keys(pr.dom())));
        assert(old(vps).vps(p as nat).insert(i as nat, Vp { regs, ..vp }) =~= old(vps).vps(
            p as nat,
        ));
    }
    let mut k: usize = 0;
    while k < dirty.len()
        invariant
            k <= dirty@.len(),
            only_vps(*old(vps), *vps, p as nat),
            still(*vps, p as nat, i as nat),
            vps.vps(p as nat) == old(vps).vps(p as nat).insert(i as nat, Vp { regs, ..vp }),
            regs == vp.regs.union_prefer_right(
                regs_of(dirty@.take(k as int)).remove_keys(pr.dom()),
            ),
            vp == old(vps).vps(p as nat)[i as nat],
            settable::<V>(pairs@, dirty@),
            d == regs_of(dirty@),
            pr == regs_of(pairs@),
            w == written(d, state, pr),
            valid_all::<V>(vp.cpuid, w),
        decreases dirty@.len() - k,
    {
        let (name, value) = dirty[k];
        proof {
            super::proofs::lemma_regs_of_take(dirty@, k as int);
        }
        if lookup(pairs, name).is_none() {
            proof {
                super::proofs::lemma_regs_of_last(dirty@, k as int, name as nat);
                assert(w.contains_key(name as nat));
            }
            vps.set(p, i, name, value);
            proof {
                regs = regs.insert(name as nat, value as int);
            }
        }
        proof {
            assert(regs =~= vp.regs.union_prefer_right(
                regs_of(dirty@.take(k + 1)).remove_keys(pr.dom()),
            ));
            assert(vps.vps(p as nat) =~= old(vps).vps(p as nat).insert(
                i as nat,
                Vp { regs, ..vp },
            ));
        }
        k += 1;
    }
    proof {
        assert(dirty@.take(dirty@.len() as int) =~= dirty@);
    }
    let takes = state.is_some() && lookup(pairs, INTERRUPT_STATE).is_none();
    if takes {
        let value = state.unwrap();
        proof {
            assert(w.contains_key(INTERRUPT_STATE as nat));
        }
        vps.set(p, i, INTERRUPT_STATE, value);
        proof {
            regs = regs.insert(INTERRUPT_STATE as nat, value as int);
            assert(vps.vps(p as nat) =~= old(vps).vps(p as nat).insert(
                i as nat,
                Vp { regs, ..vp },
            ));
        }
    }
    let ghost base = regs;
    let ghost (pi, o) = (reg(name::PENDING_INTERRUPTION), reg(name::PENDING_INTERRUPTION_ORIGIN));
    let ghost x = base.union_prefer_right(recorded(pr));
    proof {
        assert(pairs@.skip(0) =~= pairs@);
        // The pairs name v0's registers, the hypercall page's, or the held events': none marks a
        // stage B VP, and none is the PIC origin. Nor does a dirty field mark one.
        V::lemma_known_only();
        V::lemma_known_pages();
        assert(!known_register(reg(name::APIC_BASE)) && !known_register(reg(name::INITIAL_APIC_ID))
            && !known_register(o));
        assert(!page_registers().contains(o) && !held::names().contains(o));
        super::proofs::lemma_regs_of_absent(pairs@, o);
        super::proofs::lemma_regs_of_absent(dirty@, reg(name::APIC_BASE));
        super::proofs::lemma_regs_of_absent(dirty@, reg(name::INITIAL_APIC_ID));
        assert(stage_b(Vp { regs, ..vp }) == stage_b(vp));
    }
    let mut k: usize = 0;
    while k < pairs.len()
        invariant
            k <= pairs@.len(),
            only_vps(*old(vps), *vps, p as nat),
            still(*vps, p as nat, i as nat),
            vps.vps(p as nat) == old(vps).vps(p as nat).insert(i as nat, Vp { regs, ..vp }),
            regs.union_prefer_right(recorded(regs_of(pairs@.skip(k as int)))) == if stage_b(vp)
                && pr.contains_key(pi) && !regs_of(pairs@.skip(k as int)).contains_key(pi) {
                x.insert(o, 0)
            } else {
                x
            },
            !regs_of(pairs@.skip(k as int)).contains_key(o),
            stage_b(Vp { regs, ..vp }) == stage_b(vp),
            x == base.union_prefer_right(recorded(pr)),
            pi == reg(name::PENDING_INTERRUPTION) && o == reg(name::PENDING_INTERRUPTION_ORIGIN),
            forall|n: nat| #[trigger] V::known(n) ==> known_register(n),
            !known_register(reg(name::APIC_BASE)) && !known_register(reg(name::INITIAL_APIC_ID)),
            vp == old(vps).vps(p as nat)[i as nat],
            settable::<V>(pairs@, dirty@),
            pr == regs_of(pairs@),
            w == written(d, state, pr),
            valid_all::<V>(vp.cpuid, w),
        decreases pairs@.len() - k,
    {
        let (name, value) = pairs[k];
        let ghost rest = regs_of(pairs@.skip(k + 1));
        let ghost now = regs;
        proof {
            super::proofs::lemma_regs_of_skip(pairs@, k as int);
        }
        if is_last(pairs, k) {
            proof {
                super::proofs::lemma_regs_of_absent(pairs@.skip(k + 1), name as nat);
            }
            if name != TSC && name != HYPERCALL && name != GUEST_OS_ID && name != REFERENCE_TSC
                && name != HELD_EVENTS0 && name != HELD_EVENTS1 {
                proof {
                    super::proofs::lemma_regs_of_last(pairs@, k as int, name as nat);
                    assert(w.contains_key(name as nat));
                }
                vps.set(p, i, name, value);
                proof {
                    regs = set_regs(Vp { regs, ..vp }, name as nat, value as int);
                    assert(vps.vps(p as nat) =~= old(vps).vps(p as nat).insert(
                        i as nat,
                        Vp { regs, ..vp },
                    ));
                }
            }
        } else {
            proof {
                let j = choose|j: int|
                    #![trigger pairs@[j]]
                    k < j < pairs@.len() && pairs@[j].0 == name;
                assert(pairs@.skip(k + 1)[j - k - 1] == pairs@[j]);
                super::proofs::lemma_regs_of_named(pairs@.skip(k + 1), j - k - 1);
            }
        }
        proof {
            let r = recorded(rest);
            if last(pairs@, k as int) && name != TSC && name != HYPERCALL && name != GUEST_OS_ID
                && name != REFERENCE_TSC && name as nat == pi && stage_b(vp) {
                // The pair sets a stage B VP's pending interruption, and so clears its PIC origin.
                assert(regs.union_prefer_right(r) =~= x.insert(o, 0));
            } else {
                assert(regs.union_prefer_right(r) =~= now.union_prefer_right(
                    recorded(regs_of(pairs@.skip(k as int))),
                ));
            }
        }
        k += 1;
    }
    proof {
        let none = Seq::<(u32, u128)>::empty();
        assert(pairs@.skip(pairs@.len() as int) =~= none);
        assert(regs_of(none) == Map::<RegId, int>::empty());
        assert(regs.union_prefer_right(recorded(regs_of(none))) =~= regs);
        super::proofs::lemma_regs_of_absent(dirty@, TSC as nat);
        super::proofs::lemma_regs_of_absent(dirty@, INTERRUPT_STATE as nat);
        V::lemma_known_pages();
        super::proofs::lemma_regs_of_absent(dirty@, HYPERCALL as nat);
        super::proofs::lemma_regs_of_absent(dirty@, GUEST_OS_ID as nat);
        super::proofs::lemma_regs_of_absent(dirty@, REFERENCE_TSC as nat);
        super::proofs::lemma_held_written::<V>(pairs@, dirty@, state);
        let y = vp.regs.union_prefer_right(recorded(w));
        assert(x =~= y);
        assert(regs == origin_kept(vp, pr, y));
    }
}

/// Writes the held events' registers that SetVpRegisters' `pairs` set, if any, for stage A VP `i`
/// of child `p`, which is still: each replaces the VP's pending events with its vectors (hv-spec's
/// `abi::held::write`). `w` has the call's registers, with the pairs' for these two.
// Only ghost code reads `w`, and plain builds erase ghost code.
#[allow(unused_variables)]
pub fn write_held<V: Vps>(vps: &mut V, p: u16, i: u32, pairs: &[(u32, u128)], w: Ghost<Regs>)
    requires
        old(vps).wf(),
        old(vps).vps(p as nat).contains_key(i as nat),
        still(*old(vps), p as nat, i as nat),
        !stage_b(old(vps).vps(p as nat)[i as nat]),
        forall|n: RegId| #[trigger]
            held::names().contains(n) ==> w@.contains_key(n) == regs_of(pairs@).contains_key(n) && (
            w@.contains_key(n) ==> w@[n] == regs_of(pairs@)[n] && held::valid(n, w@[n])),
    ensures
        only_vps(*old(vps), *final(vps), p as nat),
        final(vps).vps(p as nat) == old(vps).vps(p as nat).insert(
            i as nat,
            Vp {
                events: held::write(old(vps).vps(p as nat)[i as nat].events, w@),
                ..old(vps).vps(p as nat)[i as nat]
            },
        ),
{
    let ghost vp = vps.vps(p as nat)[i as nat];
    let (low, high) = (lookup(pairs, HELD_EVENTS0), lookup(pairs, HELD_EVENTS1));
    proof {
        let (a, b) = (HELD_EVENTS0 as nat, HELD_EVENTS1 as nat);
        assert(a == reg(name::HELD_EVENTS0) && b == reg(name::HELD_EVENTS1));
        assert(held::names().contains(a) && held::names().contains(b));
        held::proofs::lemma_same_write(vp.events, held_regs(low, high), w@);
        assert(vps.vps(p as nat).insert(i as nat, vp) =~= vps.vps(p as nat));
    }
    if low.is_some() || high.is_some() {
        vps.set_held_events(p, i, low, high);
    }
}

/// Sets the synthetic MSRs of child `p` that SetVpRegisters' pairs set, `set`, the hypercall MSR,
/// the guest OS ID and the reference TSC MSR, to the values that `regs`, the call's registers,
/// gives them, and keeps the others: hv-spec's `set_page`. The hypercall page goes over root page
/// `target`, and the reference TSC page over root page `tsc_target`, if the pairs move them
/// (`Ok(Some(_))`), first: each the frame that the child, `part`, maps with write access at the
/// guest page that `regs` names in the page's MSR (`targets_mapped`), which this hands to the
/// port's writer unchanged, as the writer requires (`ports::spec::hypercall_frame`,
/// `ports::spec::tsc_frame`). It returns the evidence of each page's stores, which it makes exactly
/// where its target is `Ok(Some(_))`: the hypercall page's code, and a reference TSC page with the
/// scale for a TSC of `tsc_hz` Hz, the platform's. The TSC offset goes to `offset`, if the call
/// sets the TSC, in the same write as the MSRs, which the child's dispatches see whole. A call that
/// sets none of them keeps them. Both stages' writers call it, so that the pages' cases are a query
/// of their own (#2354).
#[allow(clippy::too_many_arguments, reason = "the pairs' MSRs, both pages' targets and the child that maps them, the TSC's frequency, and the TSC offset")]
pub fn write_page_regs<V: Vps>(
    vps: &mut V,
    frames: &Frames,
    p: u16,
    set: (Option<u128>, Option<u128>, Option<u128>),
    target: Result<Option<u64>, ()>,
    tsc_target: Result<Option<u64>, ()>,
    offset: Option<u64>,
    tsc_hz: u64,
    Ghost(regs): Ghost<Regs>,
    Ghost(part): Ghost<Partition>,
) -> (r: (Option<Stores>, Option<Stores>))
    requires
        old(vps).wf(),
        old(vps).phase(p as nat) is Some,
        regs.contains_key(HYPERCALL as nat) == set.0 is Some,
        regs.contains_key(GUEST_OS_ID as nat) == set.1 is Some,
        regs.contains_key(REFERENCE_TSC as nat) == set.2 is Some,
        set.0 matches Some(value) ==> regs[HYPERCALL as nat] == value as int && value
            <= u64::MAX as u128,
        set.1 matches Some(value) ==> regs[GUEST_OS_ID as nat] == value as int && value
            <= u64::MAX as u128,
        set.2 matches Some(value) ==> regs[REFERENCE_TSC as nat] == value as int && value
            <= u64::MAX as u128,
        targets_rooted(frames@, target, tsc_target),
        targets_mapped(part, regs, target, tsc_target),
    ensures
        r.0 is Some == target matches Ok(Some(_)),
        r.0 matches Some(s) ==> target == Ok::<Option<u64>, ()>(Some(s.page())) && hypercall_stored(
            s,
            V::backend(),
        ),
        r.1 is Some == tsc_target matches Ok(Some(_)),
        r.1 matches Some(s) ==> tsc_target == Ok::<Option<u64>, ()>(Some(s.page())) && tsc_stored(
            s,
            tsc_hz as nat,
        ),
        final(vps).wf(),
        final(vps).cpus() == old(vps).cpus(),
        final(vps).enterable() == old(vps).enterable(),
        final(vps).held() == old(vps).held(),
        final(vps).hypercall_page(p as nat) == set_page(old(vps).hypercall_page(p as nat), regs),
        forall|q: nat|
            q != p ==> #[trigger] final(vps).hypercall_page(q) == old(vps).hypercall_page(q),
        offset is None ==> forall|q: nat| #[trigger]
            final(vps).tsc_offset(q) == old(vps).tsc_offset(q),
        offset matches Some(o) ==> final(vps).tsc_offset(p as nat) == o,
        forall|q: nat| q != p ==> #[trigger] final(vps).tsc_offset(q) == old(vps).tsc_offset(q),
        forall|q: nat| #[trigger] final(vps).msrs(q) == old(vps).msrs(q),
        forall|q: nat| #[trigger] final(vps).phase(q) == old(vps).phase(q),
        forall|q: nat| #[trigger] final(vps).vps(q) == old(vps).vps(q),
        forall|q: nat| #[trigger] final(vps).metadata(q) == old(vps).metadata(q),
        forall|q: nat, j: nat| #[trigger]
            final(vps).parked_shut(q, j) == old(vps).parked_shut(q, j),
{
    proof {
        reveal(targets_rooted);
    }
    let mut hypercall = None;
    if let Ok(Some(frame)) = target {
        let ghost msr = regs[HYPERCALL as nat] as nat;
        assert(hypercall_frame(part.aspace, msr, frame as nat)) by {
            reveal(targets_mapped);
            lemma_hypercall_frame(part.aspace, msr, frame as nat);
        }
        hypercall = Some(vps.write_hypercall_page(frames, frame, Ghost(part.aspace), Ghost(msr)));
    }
    let tsc_page = match tsc_target {
        Ok(Some(page)) => Some(page),
        _ => None,
    };
    if set.0.is_none() && set.1.is_none() && set.2.is_none() {
        assert(tsc_page is None) by {
            reveal(targets_mapped);
        }
        if let Some(o) = offset {
            vps.set_tsc_offset(p, o);
        }
        return (hypercall, None);
    }
    let (id, msr) = vps.page_msrs(p);
    let id = match set.1 {
        Some(value) => value as u64,
        None => id,
    };
    let msr = match set.0 {
        Some(value) => value as u64,
        None => msr,
    };
    let reference_tsc = match set.2 {
        Some(value) => value as u64,
        None => vps.tsc_page_msr(p),
    };
    assert(tsc_frame(part.aspace, reference_tsc as nat, tsc_page)) by {
        reveal(targets_mapped);
        lemma_tsc_frame(part.aspace, reference_tsc as nat, tsc_page);
    }
    let tsc = vps.set_page_msrs(
        frames,
        p,
        (id, msr),
        reference_tsc,
        tsc_page,
        offset,
        tsc_hz,
        Ghost(part.aspace),
    );
    (hypercall, tsc)
}

} // verus!
