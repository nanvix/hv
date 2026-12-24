// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! DispatchVp's checks of a stage B VP don't depend on its vLAPIC (#2050's carry-forward from
//! S10). hv-spec's `Platform::enterable`, which hv-vp's refinement gives as
//! `record::spec::enterable`, reads none of the vLAPIC's registers (`abi::apic::vlapic_names`):
//! two register maps that differ only there are both enterable, or neither is, in any activity
//! (`lemma_enterable_apart`). So hv's checks of a stage B VP's record, which read the record's view
//! (`record::proofs::lemma_refused`), decide the same for the VP's model in the same activity
//! (`Record::view_b`, `lemma_view_b_enterable`), and hv checks in the activity that hv-spec's
//! DispatchVp checks in (`lemma_refused_b`, #2231). And hv-spec's timer expiry
//! (`Step::Expire`), which changes only the vLAPIC's registers and the VP's pending events, can't
//! change DispatchVp's checks (`lemma_expire_valid`): hv checks the VP's state before the
//! dispatch's hold expires the timer (`dispatch::latch::latch_hold`), and hv-spec checks it after
//! the expiry, a step of its own.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::timer::Count;
use hv_spec::abi::apic::{APIC_TPR, vlapic_names};
use hv_spec::abi::{reg, reg_value};
use hv_spec::exit::{expire, expired};
use hv_spec::hypercall::vp::{entry_activity, state_valid, values_valid};
use hv_spec::prim::{Regs, VpRef};
use hv_spec::state::{Activity, Event, Partition, State, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::guest::{Fixed, Reg};
use hv_virt::processor::Processor;

use crate::apic::history::LocalView;
use crate::child::{both_pending, spec_delivery_ok};
use crate::dispatch::spec_pae_paging;
use crate::exits::{MsrRules, msr_values_ok};
use crate::record::Record;
use crate::record::proofs::lemma_refused;
use crate::record::spec::{checkable, deliverable, enterable, msrs_ok, reg_of, state_of};
use crate::switch::alike::redo_wf;
use crate::vps::regs::Loc;
use crate::vps::regs::spec::{name_of, plain, segment_index};

verus! {

/// Register maps `r1` and `r2` differ only in the vLAPIC's names.
pub open spec fn apart(r1: Regs, r2: Regs) -> bool {
    r1.remove_keys(vlapic_names()) == r2.remove_keys(vlapic_names())
}

/// Register `n` reads alike in two register maps that differ only in the vLAPIC's names, if it's
/// below the TPR's name and none of the three names below it that the vLAPIC owns: IA32_APIC_BASE,
/// `InitialApicId` and IA32_TSC_DEADLINE. Every register that DispatchVp's checks read is.
pub(crate) proof fn lemma_same(r1: Regs, r2: Regs, n: nat)
    requires
        apart(r1, r2),
        n < APIC_TPR,
        n != reg(name::APIC_BASE),
        n != reg(name::INITIAL_APIC_ID),
        n != reg(name::TSC_DEADLINE),
    ensures
        reg_value(r1, n) == reg_value(r2, n),
{
    broadcast use vstd::set_lib::range_set_properties;

    let names = vlapic_names();
    assert(!names.contains(n));
    assert(r1.remove_keys(names).contains_key(n) == r1.contains_key(n));
    assert(r2.remove_keys(names).contains_key(n) == r2.contains_key(n));
    if r1.contains_key(n) {
        assert(r1.remove_keys(names)[n] == r1[n]);
        assert(r2.remove_keys(names)[n] == r2[n]);
    }
}

/// The guest state that a child's VP enters with (`record::spec::state_of`) reads none of the
/// vLAPIC's registers: two register maps that differ only there give the same state, in any
/// activity.
proof fn lemma_state_apart(r1: Regs, r2: Regs, a: Activity, fixed: Fixed)
    requires
        apart(r1, r2),
    ensures
        state_of(r1, a, fixed) == state_of(r2, a, fixed),
{
    assert forall|r: Reg| #[trigger] reg_of(r1, r, fixed) == reg_of(r2, r, fixed) by {
        match r {
            Reg::Cr0 => lemma_same(r1, r2, name::CR0.0 as nat),
            Reg::Cr4 => lemma_same(r1, r2, name::CR4.0 as nat),
            Reg::Base(s) => lemma_same(r1, r2, (name::ES.0 + segment_index(s)) as nat),
            Reg::Limit(s) => lemma_same(r1, r2, (name::ES.0 + segment_index(s)) as nat),
            Reg::Selector(s) => lemma_same(r1, r2, (name::ES.0 + segment_index(s)) as nat),
            Reg::Attributes(s) => lemma_same(r1, r2, (name::ES.0 + segment_index(s)) as nat),
            Reg::GdtrBase | Reg::GdtrLimit => lemma_same(r1, r2, name::GDTR.0 as nat),
            Reg::IdtrBase | Reg::IdtrLimit => lemma_same(r1, r2, name::IDTR.0 as nat),
            Reg::Gpr(k) => if k < 16 {
                lemma_same(r1, r2, name_of(Loc::Block(r)));
            },
            Reg::Dr(k) => if k < 4 {
                lemma_same(r1, r2, name_of(Loc::Block(r)));
            },
            _ => if plain(r) {
                lemma_same(r1, r2, name_of(Loc::Block(r)));
            },
        }
    }
    assert(state_of(r1, a, fixed).reg =~= state_of(r2, a, fixed).reg);
    lemma_same(r1, r2, name::INTERRUPT_STATE.0 as nat);
}

/// DispatchVp's checks don't depend on the vLAPIC (#2050's carry-forward from S10): the states that
/// CPUs with entry capabilities `caps` and rules `rules` for the switched MSRs can enter
/// (`record::spec::enterable`) hold equally of two register maps that differ only in the vLAPIC's
/// names, in any activity. The entry checks, the deliveries and the switched MSRs read none of
/// them.
pub proof fn lemma_enterable_apart<P: Processor>(
    caps: P::EntryCaps,
    rules: MsrRules,
    r1: Regs,
    r2: Regs,
    a: Activity,
)
    requires
        apart(r1, r2),
    ensures
        enterable::<P>(caps, rules).contains((r1, a)) == enterable::<P>(caps, rules).contains(
            (r2, a),
        ),
{
    lemma_state_apart(r1, r2, a, <P::Block as ControlBlock>::spec_fixed());
    lemma_same(r1, r2, name::CR0.0 as nat);
    lemma_same(r1, r2, name::PENDING_INTERRUPTION.0 as nat);
    lemma_same(r1, r2, name::PENDING_EVENT0.0 as nat);
    lemma_same(r1, r2, name::STAR.0 as nat);
    lemma_same(r1, r2, name::LSTAR.0 as nat);
    lemma_same(r1, r2, name::CSTAR.0 as nat);
    lemma_same(r1, r2, name::SFMASK.0 as nat);
    lemma_same(r1, r2, name::KERNEL_GS_BASE.0 as nat);
    lemma_same(r1, r2, name::TSC_AUX.0 as nat);
    lemma_same(r1, r2, name::XSS.0 as nat);
    assert(deliverable(r1) == deliverable(r2));
    assert(msrs_ok(r1, rules) == msrs_ok(r2, rules));
}

/// The VMM's register-page fields `dirty` over two register maps that differ only in the vLAPIC's
/// names leave maps that differ only there.
pub(crate) proof fn lemma_dirty_apart(r1: Regs, r2: Regs, dirty: Regs)
    requires
        apart(r1, r2),
    ensures
        apart(r1.union_prefer_right(dirty), r2.union_prefer_right(dirty)),
{
    let names = vlapic_names();
    assert forall|n: nat| !names.contains(n) implies #[trigger] r1.contains_key(n)
        == r2.contains_key(n) && (r1.contains_key(n) ==> r1[n] == r2[n]) by {
        assert(r1.remove_keys(names).contains_key(n) == r1.contains_key(n));
        assert(r2.remove_keys(names).contains_key(n) == r2.contains_key(n));
        if r1.contains_key(n) {
            assert(r1.remove_keys(names)[n] == r1[n]);
            assert(r2.remove_keys(names)[n] == r2[n]);
        }
    }
    assert(r1.union_prefer_right(dirty).remove_keys(names) =~= r2.union_prefer_right(
        dirty,
    ).remove_keys(names));
}

/// hv-spec's expiry of a stage B VP's timer (`exit::expired`) changes only the vLAPIC's names of
/// the VP's registers, which it writes as a write of the vLAPIC leaves them
/// (`abi::apic::written_regs`), and keeps the VP's activity and its CPUID table.
pub proof fn lemma_expired_apart(x: Vp, v: VpRef, apic: Apic, after: u64, left: Count)
    ensures
        apart(expired(x, v, apic, after, left).regs, x.regs),
        expired(x, v, apic, after, left).activity == x.activity,
        expired(x, v, apic, after, left).cpuid == x.cpuid,
{
    assert(expired(x, v, apic, after, left).regs.remove_keys(vlapic_names()) =~= x.regs.remove_keys(
        vlapic_names(),
    ));
}

/// So hv-spec's timer expiry can't change DispatchVp's checks of a stage B VP (#2050's
/// carry-forward from S10). hv checks the VP's state, with the VMM's register-page fields `dirty`
/// taken, before the dispatch's hold expires the timer (`dispatch::latch::latch_hold`), and
/// hv-spec's DispatchVp checks it after the expiry, a step of its own (`Step::Expire`). On a
/// platform whose enterable states are hv-vp's (`record::spec::enterable`), as the partition
/// table's refinement gives them (`Vps::enterable`), an expiry of VP `v`'s timer from `s` to `t`
/// leaves that state valid exactly when it was (`hypercall::vp::state_valid`, in the activity that
/// DispatchVp checks), and the fields' values too (`values_valid`), which read only the VP's CPUID
/// table. DispatchVp's check of the state that the VP's latches give (`latched_valid`) comes after
/// the expiry in hv as well, in the same hold. The expiry leaves DispatchVp's other conditions on
/// the VP as they were, since it writes only the VP's registers and pending events
/// (`exit::expired`): the VP's run state and activity, and the rest of its partition.
pub proof fn lemma_expire_valid<P: Processor>(
    s: State,
    t: State,
    v: VpRef,
    apic: Apic,
    after: u64,
    left: Count,
    dirty: Regs,
    caps: P::EntryCaps,
    rules: MsrRules,
)
    requires
        expire(s, t, v, apic, after, left),
        s.platform.enterable == enterable::<P>(caps, rules),
    ensures
        state_valid(
            t.platform,
            t.vp(v).regs.union_prefer_right(dirty),
            entry_activity(t.partitions[v.partition], t.vp(v)),
        ) == state_valid(
            s.platform,
            s.vp(v).regs.union_prefer_right(dirty),
            entry_activity(s.partitions[v.partition], s.vp(v)),
        ),
        values_valid(t.vp(v), dirty) == values_valid(s.vp(v), dirty),
{
    let (x, y) = (s.vp(v), t.vp(v));
    lemma_expired_apart(x, v, apic, after, left);
    assert(y == expired(x, v, apic, after, left));
    lemma_dirty_apart(y.regs, x.regs, dirty);
    lemma_enterable_apart::<P>(
        caps,
        rules,
        y.regs.union_prefer_right(dirty),
        x.regs.union_prefer_right(dirty),
        entry_activity(s.partitions[v.partition], x),
    );
    reveal(values_valid);
}

/// A stage B VP's model (`Record::view_b`) is enterable exactly when its record's view is
/// (`Record::view`), in any activity: the model differs from the view only in the vLAPIC's names,
/// which it takes from the VP's APIC side. So hv's checks of a stage B VP's record, which read the
/// view (`record::proofs::lemma_refused`), decide hv-spec's `state_valid` of the VP's model too,
/// in the same activity, which is the one that hv-spec's DispatchVp checks in (`entry_activity`,
/// `lemma_refused_b`).
pub proof fn lemma_view_b_enterable<P: Processor>(
    rec: Record<P::Block>,
    l: LocalView,
    pic: Option<u8>,
    events: Set<Event>,
    a: Activity,
    caps: P::EntryCaps,
    rules: MsrRules,
)
    ensures
        enterable::<P>(caps, rules).contains((rec.view_b(l, pic).regs, a)) == enterable::<P>(
            caps,
            rules,
        ).contains((rec.view(events).regs, a)),
{
    let (m, v) = (rec.view_b(l, pic), rec.view(events));
    assert(m.regs.remove_keys(vlapic_names()) =~= v.regs.remove_keys(vlapic_names()));
    lemma_enterable_apart::<P>(caps, rules, m.regs, v.regs, a);
}

/// hv refuses a stage B VP's record exactly when hv-spec's DispatchVp refuses the VP's model
/// (#2231): hv's checks (`record::proofs::lemma_refused`) fail exactly when the model's registers
/// (`Record::view_b`) aren't enterable in the activity that DispatchVp checks in, which is active
/// in a stage B partition (`hypercall::vp::entry_activity`), on a platform whose enterable set is
/// `record::spec::enterable` of the CPU's entry capabilities and rules `rules`. hv checks the
/// record's view, in its control block's activity, once the dispatch has refused a VP that shut
/// down (`dispatch::dispatch`), as DispatchVp refuses one first: a stage B VP's control block never
/// waits for a SIPI (`Record::wf`), so it's active or halted, which is active in the view.
pub proof fn lemma_refused_b<P: Processor>(
    cpu: &P,
    rec: Record<P::Block>,
    l: LocalView,
    pic: Option<u8>,
    part: Partition,
    rules: MsrRules,
)
    requires
        checkable(rec, cpu.caps()),
        redo_wf(rec.redo),
        rec.wf(),
        rec.apic,
        part.apic,
        !(rec.block.guest().activity is Shutdown),
    ensures
        (both_pending(rec) || !spec_delivery_ok(
            rec.block.guest().reg(Reg::Cr0),
            rec.redo,
            rec.event0,
        ) || spec_pae_paging(rec.block.guest()) || !cpu.valid(&rec.block) || !msr_values_ok(
            rec.msrs[0],
            rec.msrs[1],
            rec.msrs[2],
            rec.msrs[3],
            rec.msrs[4],
            rec.msrs[5],
            rec.msrs[6],
            rules,
        )) == !enterable::<P>(cpu.entry_caps(), rules).contains(
            (rec.view_b(l, pic).regs, entry_activity(part, rec.view_b(l, pic))),
        ),
{
    let events = l.events;
    lemma_refused(cpu, rec, events, rules);
    assert(rec.view(events).activity == Activity::Active);
    lemma_view_b_enterable::<P>(rec, l, pic, events, Activity::Active, cpu.entry_caps(), rules);
}

} // verus!
