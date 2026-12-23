// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::register::register_name as name;
use hv_spec::abi::apic::{
    APIC_BLOB, APIC_IRR0, checked, derived, folded_name, irr_word, kept, set_irr, written_vector,
};
use hv_spec::abi::decode::vp::{known_register, xmm, xsave_ids, xsave_regs, xsave_size};
use hv_spec::abi::decode::{le_u64, le_u128};
use hv_spec::abi::encode::xsave_state;
use hv_spec::abi::{held, reg, reg_value, xsave};
use hv_spec::hypercall::vp::{
    clears_latches, idle_child_vp, own_regs, page_registers, page_regs_valid, set_state,
    tsc_register, unlatched, values_valid,
};
use hv_spec::hypercall::{Call, Output, output, valid};
use hv_spec::prim::{RegId, Regs, VpRef};
use hv_spec::state::{Activity, CpuidKey, State, Vp};
use vstd::prelude::*;

use super::super::page::dirty_name;
use super::super::spec::{lists, regs_of, taken, valid_all};
use crate::ports::Vps;
use crate::ports::vps::{INTERRUPT_STATE, TSC};

verus! {

/// The XMM registers of XSAVE state `state` up to XMM`k`, from those below it and its value.
pub(super) proof fn lemma_xmms_step(state: Seq<u8>, k: nat, below: Regs, value: u128)
    requires
        k < 16,
        below == xsave::xmms(state).restrict(Set::<nat>::range(xmm(0), xmm(k))),
        value as int == if le_u64(state, 512) & 2 != 0 {
            le_u128(state, 160 + 16 * k as int) as int
        } else {
            0
        },
    ensures
        below.insert(xmm(k), value as int) == xsave::xmms(state).restrict(
            Set::<nat>::range(xmm(0), xmm(k + 1)),
        ),
{
    let m = xsave::xmms(state);
    assert(m.contains_key(xmm(k)));
    assert(m[xmm(k)] == value as int);
    assert(below.insert(xmm(k), value as int) =~= m.restrict(
        Set::<nat>::range(xmm(0), xmm(k + 1)),
    ));
}

/// The XMM registers of XSAVE state `state` are XMM0 to XMM15.
pub(super) proof fn lemma_xmms_all(state: Seq<u8>)
    ensures
        xsave::xmms(state).restrict(Set::<nat>::range(xmm(0), xmm(16))) == xsave::xmms(state),
{
    assert(xsave::xmms(state).restrict(Set::<nat>::range(xmm(0), xmm(16))) =~= xsave::xmms(state));
}

/// A compacted area of components `e` whose components below `c` end at `end` ends there or
/// after.
proof fn lemma_area_end(e: u64, c: nat, end: nat)
    ensures
        xsave::area_end(e, c, end) >= end,
    decreases xsave::MAX_COMPONENT + 1 - c,
{
    if c <= xsave::MAX_COMPONENT {
        if xsave::has(e, c) {
            let (size, _, flags, _) = xsave::layout(c);
            let start = if flags as u64 & 2 != 0 {
                xsave::align64(end)
            } else {
                end
            };
            lemma_area_end(e, c + 1, start + size);
        } else {
            lemma_area_end(e, c + 1, end);
        }
    }
}

/// A VP's XSAVE state holds the legacy area and the XSAVE header at least.
pub(super) proof fn lemma_state_size(vp: Vp)
    ensures
        xsave_size(vp) >= xsave::HEADER_END,
{
    reveal(xsave_size);
    lemma_area_end(xsave::features(vp.cpuid), 2, xsave::HEADER_END);
}

/// GetVpState's output, registers `regs` of VP `vp` restricted to its XSAVE state's, gives the
/// state that `regs` give, and holds no TSC and none of the hypercall page's registers. A stage B
/// VP's reads derive none of them (`abi::apic::derived`), nor do a stage A VP's
/// (`abi::held::read`), so the output is the same in either stage.
pub(super) proof fn lemma_state_out(vp: Vp, d: Regs)
    ensures
        ({
            let regs = vp.regs.union_prefer_right(d);
            &&& xsave_state(vp, regs.restrict(xsave_ids(vp))) == xsave_state(vp, regs)
            &&& regs.union_prefer_right(derived(vp)).restrict(xsave_ids(vp)) == regs.restrict(
                xsave_ids(vp),
            )
        }),
        !xsave_ids(vp).contains(tsc_register()),
        xsave_ids(vp).disjoint(page_registers()),
        xsave_ids(vp).disjoint(held::names()),
{
    reveal(xsave_state);
    reveal(xsave_ids);
    reveal(tsc_register);
    lemma_xsave_ids_no_page(vp);
    let regs = vp.regs.union_prefer_right(d);
    let ids = xsave_ids(vp);
    let out = regs.restrict(ids);
    let e = xsave::features(vp.cpuid);
    assert forall|n: nat| n < 16 implies reg_value(out, #[trigger] xmm(n)) == reg_value(
        regs,
        xmm(n),
    ) by {
        assert(ids.contains(xmm(n)));
    }
    assert(ids.contains(xsave::XSAVE_REST));
    assert(reg_value(out, xsave::XSAVE_REST) == reg_value(regs, xsave::XSAVE_REST));
    assert(xsave::area(e, out) =~= xsave::area(e, regs));
    assert(regs.union_prefer_right(derived(vp)).restrict(ids) =~= out);
    assert forall|n: RegId| #[trigger] ids.contains(n) implies !held::names().contains(n) by {
        assert(xmm(0) <= n < xmm(16) || n == xsave::XSAVE_REST);
    }
}

/// The registers that XSAVE state `state` gives VP `vp`, which can take it: its XMM registers,
/// XMM0 to XMM15, and `XSAVE_REST`, none of them the TSC, one of the hypercall page's registers or
/// of the held events' (`abi::held::names`), or a name that stage B's decoding folds
/// (`abi::apic::folded_name`).
pub(super) proof fn lemma_xsave_regs(vp: Vp, state: Seq<u8>)
    requires
        xsave_regs(vp, state) is Some,
    ensures
        xsave_regs(vp, state)->Some_0 == xsave::xmms(state).insert(
            xsave::XSAVE_REST,
            xsave::rest(xsave::features(vp.cpuid), state) as int,
        ),
        forall|n: nat| #[trigger] xsave::xmms(state).contains_key(n) <==> xmm(0) <= n < xmm(16),
        !xsave::xmms(state).contains_key(xsave::XSAVE_REST),
        !xsave::xmms(state).contains_key(TSC as nat),
        !xsave_regs(vp, state)->Some_0.contains_key(TSC as nat),
        xsave_regs(vp, state)->Some_0.dom().disjoint(page_registers()),
        forall|n: RegId| #[trigger]
            xsave_regs(vp, state)->Some_0.contains_key(n) ==> !folded_name(n)
                && !held::names().contains(n),
{
    reveal(xsave_regs);
    let x = xsave_regs(vp, state)->Some_0;
    assert forall|n: RegId| #[trigger] x.contains_key(n) implies !page_registers().contains(n)
        && !folded_name(n) && !held::names().contains(n) by {
        assert(xmm(0) <= n < xmm(16) || n == xsave::XSAVE_REST);
    }
}

/// Whether a VP can take XSAVE state `state`, and the registers that it gives, depend on the VP's
/// CPUID table alone.
pub(super) proof fn lemma_xsave_regs_cpuid(a: Vp, b: Vp, state: Seq<u8>)
    requires
        a.cpuid == b.cpuid,
    ensures
        xsave_regs(a, state) == xsave_regs(b, state),
{
    reveal(xsave_regs);
}

/// Decoded XMM pairs and distinct dirty page fields are valid inputs to the register write loops.
/// The XMM pairs don't set the pending interruption, so they keep a stage B VP's PIC origin
/// (`ports::spec::origin_kept`).
pub(super) proof fn lemma_xsave_lists<V: Vps>(pairs: Seq<(u32, u128)>, dirty: Seq<(u32, u128)>)
    requires
        forall|n: nat| known_register(n) ==> #[trigger] V::known(n),
        pairs.len() == 16,
        forall|k: int| 0 <= k < 16 ==> #[trigger] pairs[k].0 as nat == xmm(k as nat),
        forall|k: int| 0 <= k < dirty.len() ==> dirty_name(#[trigger] dirty[k].0 as nat),
        forall|a: int, b: int|
            #![trigger dirty[a], dirty[b]]
            0 <= a < b < dirty.len() ==> dirty[a].0 != dirty[b].0,
    ensures
        lists::<V>(pairs, dirty),
        lists::<V>(Seq::empty(), dirty),
        !regs_of(pairs).contains_key(reg(name::PENDING_INTERRUPTION)),
{
    assert(known_register(INTERRUPT_STATE as nat));
    assert forall|k: int| #![trigger dirty[k]] 0 <= k < dirty.len() implies V::known(
        dirty[k].0 as nat,
    ) && dirty[k].0 != TSC && dirty[k].0 != INTERRUPT_STATE && dirty[k].0
        != name::PENDING_INTERRUPTION.0 by {
        assert(dirty_name(dirty[k].0 as nat));
        assert(known_register(dirty[k].0 as nat));
    }
    assert forall|k: int| 0 <= k < pairs.len() implies V::known(#[trigger] pairs[k].0 as nat) by {
        assert(known_register(pairs[k].0 as nat));
    }
    assert forall|j: int| #![trigger pairs[j]] 0 <= j < pairs.len() implies pairs[j].0 as nat
        != reg(name::PENDING_INTERRUPTION) by {
        assert(pairs[j].0 as nat == xmm(j as nat));
    }
    super::super::proofs::lemma_regs_of_absent(pairs, reg(name::PENDING_INTERRUPTION));
}

/// The registers that a call takes from a register page whose dirty fields are `dirty`, which
/// name the page's fields (`page::dirty_name`), have 32-bit names, none of them the TSC, one of the
/// hypercall page's registers or of the held events' (`abi::held::names`), or a name that stage B's
/// decoding folds (`abi::apic::folded_name`), IA32_APIC_BASE and `InitialApicId` among them.
pub(super) proof fn lemma_taken_names<V: Vps>(dirty: Seq<(u32, u128)>, vp: Vp)
    requires
        forall|k: int|
            #![trigger dirty[k]]
            0 <= k < dirty.len() ==> dirty[k].0 != TSC && V::known(dirty[k].0 as nat) && dirty_name(
                dirty[k].0 as nat,
            ),
    ensures
        forall|n: RegId| #[trigger]
            taken::<V>(regs_of(dirty), vp).contains_key(n) ==> n < 0x1_0000_0000 && n != TSC as nat
                && !page_registers().contains(n) && n != reg(name::APIC_BASE) && n != reg(
                name::INITIAL_APIC_ID,
            ) && !folded_name(n) && !held::names().contains(n),
{
    V::lemma_known_pages();
    V::lemma_known_only();
    held::proofs::lemma_apart();
    assert(!known_register(reg(name::APIC_BASE)) && !known_register(reg(name::INITIAL_APIC_ID)));
    assert forall|n: RegId| #[trigger] taken::<V>(regs_of(dirty), vp).contains_key(n) implies n
        < 0x1_0000_0000 && n != TSC as nat && !page_registers().contains(n) && n != reg(
        name::APIC_BASE,
    ) && n != reg(name::INITIAL_APIC_ID) && !folded_name(n) && !held::names().contains(n) by {
        assert(known_register(INTERRUPT_STATE as nat));
        if n != INTERRUPT_STATE as nat {
            let k = super::super::proofs::lemma_regs_of_present(dirty, n);
            assert(dirty[k].0 != TSC && V::known(dirty[k].0 as nat) && dirty_name(
                dirty[k].0 as nat,
            ));
        }
    }
}

/// A VP may hold registers `t` below `xregs`, which hold registers `x` with their values, as
/// SetVpState writes them, if and only if it may hold `t` below `x`, and `xregs`, when `x` holds
/// each register of `t` that `xregs` holds.
pub(super) proof fn lemma_valid_union<V: Vps>(
    cpuid: Map<CpuidKey, (nat, nat, nat, nat)>,
    t: Regs,
    x: Regs,
    xregs: Regs,
)
    requires
        forall|n: RegId| #[trigger] x.contains_key(n) ==> xregs.contains_key(n) && xregs[n] == x[n],
        forall|n: RegId|
            t.contains_key(n) && #[trigger] xregs.contains_key(n) ==> x.contains_key(n),
    ensures
        valid_all::<V>(cpuid, t.union_prefer_right(xregs)) == (valid_all::<V>(
            cpuid,
            t.union_prefer_right(x),
        ) && valid_all::<V>(cpuid, xregs)),
{
    let (a, b) = (t.union_prefer_right(xregs), t.union_prefer_right(x));
    if valid_all::<V>(cpuid, a) {
        assert forall|n: RegId| #[trigger] b.contains_key(n) implies V::value_valid(
            cpuid,
            n,
            b[n],
        ) by {
            assert(a.contains_key(n) && a[n] == b[n]);
        }
        assert forall|n: RegId| #[trigger] xregs.contains_key(n) implies V::value_valid(
            cpuid,
            n,
            xregs[n],
        ) by {
            assert(a.contains_key(n) && a[n] == xregs[n]);
        }
    }
    if valid_all::<V>(cpuid, b) && valid_all::<V>(cpuid, xregs) {
        assert forall|n: RegId| #[trigger] a.contains_key(n) implies V::value_valid(
            cpuid,
            n,
            a[n],
        ) by {
            if !xregs.contains_key(n) {
                assert(b.contains_key(n) && b[n] == a[n]);
            }
        }
    }
}

/// SetVpState's two writes produce `t` below `xregs`. Neither the TSC nor a hypercall page
/// register is among the first write's values, so removing those keys changes nothing.
pub(super) proof fn lemma_state_written(regs: Regs, t: Regs, x: Regs, xregs: Regs)
    requires
        forall|n: RegId| #[trigger] x.contains_key(n) ==> xregs.contains_key(n) && xregs[n] == x[n],
        !t.contains_key(TSC as nat),
        !x.contains_key(TSC as nat),
        t.dom().disjoint(page_registers()),
        xregs.dom().disjoint(page_registers()),
    ensures
        t.union_prefer_right(xregs).dom().disjoint(page_registers()),
        regs.union_prefer_right(
            t.union_prefer_right(x).remove(TSC as nat).remove_keys(page_registers()),
        ).union_prefer_right(xregs) == regs.union_prefer_right(t.union_prefer_right(xregs)),
{
    let w = t.union_prefer_right(x);
    assert(w.remove(TSC as nat).remove_keys(page_registers()) =~= w);
    assert(regs.union_prefer_right(w).union_prefer_right(xregs) =~= regs.union_prefer_right(
        t.union_prefer_right(xregs),
    ));
}

/// SetVpState of registers `regs`, which hold no TSC, none of the hypercall page's registers or of
/// the held events' (`abi::held::names`), and no name that stage B's decoding folds
/// (`abi::apic::folded_name`), on VP `v`, which is `vp` in
/// `pre` but for its registers, activity, and pending events, keeps the VP's activity, its pending
/// events, and its partition's page, in either stage: a stage B VP stores all of `regs`
/// (`abi::apic::kept`), which neither write its IRR's words nor drop its latches.
pub(super) proof fn lemma_set_state(pre: State, v: VpRef, vp: Vp, regs: Regs)
    requires
        !regs.contains_key(tsc_register()),
        regs.dom().disjoint(page_registers()),
        forall|n: RegId| #[trigger]
            regs.contains_key(n) ==> !folded_name(n) && !held::names().contains(n),
    ensures
        set_state(pre.with_vp(v, vp), v, regs, vp.activity, 0) == pre.with_vp(
            v,
            Vp { regs: vp.regs.union_prefer_right(regs), ..vp },
        ),
{
    let lin = pre.with_vp(v, vp);
    let after = Vp { regs: vp.regs.union_prefer_right(regs), ..vp };
    assert(lin.vp(v) == vp);
    if pre.partitions[v.partition].apic {
        broadcast use vstd::set::Set::lemma_map_by_contains;

        reveal(unlatched);
        assert(folded_name(reg(name::INTERNAL_ACTIVITY_STATE)) && folded_name(APIC_BLOB));
        assert(!clears_latches(regs));
        assert forall|w: nat| !#[trigger] written_vector(regs, w) by {
            if w == 2 || 16 <= w < 256 {
                assert(irr_word(APIC_IRR0 + w / 32));
            }
        }
        assert(set_irr(vp.events, regs) =~= vp.events);
        assert(kept(regs) =~= regs);
    } else {
        assert(regs.dom().disjoint(held::names()));
    }
    assert(own_regs(regs) == regs);
    assert(regs.remove(tsc_register()) =~= regs);
    assert(lin.with_vp(v, after).partitions[v.partition].vps =~= pre.with_vp(
        v,
        after,
    ).partitions[v.partition].vps);
    assert(lin.with_vp(v, after).partitions =~= pre.with_vp(v, after).partitions);
}

/// SetVpState of registers `regs` that hold no TSC and no name that stage B's decoding folds
/// (`abi::apic::folded_name`), on idle VP `v` of a child in either stage: validating the VP's
/// values and the partition's page validates it, since a stage B call's validity then checks all
/// of `regs` one by one (`abi::apic::checked`), and it has no output.
pub(super) proof fn lemma_set_xsave_call(s: State, v: VpRef, regs: Regs, activity: Activity)
    requires
        idle_child_vp(s, v),
        !regs.contains_key(tsc_register()),
        forall|n: RegId| #[trigger] regs.contains_key(n) ==> !folded_name(n),
        values_valid(s.vp(v), regs),
        page_regs_valid(s.partitions[v.partition], regs),
    ensures
        valid(s, Call::SetVpState { vp: v, regs, activity }),
        output(s, Call::SetVpState { vp: v, regs, activity }, Output::None),
{
    assert(checked(s.partitions[v.partition].apic, regs) =~= regs);
}

/// A VP's XSAVE state names none of the hypercall page's registers: XMM0 to XMM15 and
/// `XSAVE_REST` lie below and above them.
pub(super) proof fn lemma_xsave_ids_no_page(vp: Vp)
    ensures
        xsave_ids(vp).disjoint(page_registers()),
{
    reveal(xsave_ids);
    assert forall|n: RegId| #[trigger] xsave_ids(vp).contains(n) implies !page_registers().contains(
        n,
    ) by {
        assert(n < xmm(16) || n == xsave::XSAVE_REST);
    }
}

} // verus!
