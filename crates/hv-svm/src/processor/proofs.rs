// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv-virt's `Processor` asks of the entry checks on every processor: they split into the
//! checks on a block's controls and those on its view's guest state, and the controls that hv
//! keeps well formed for what the backend offers pass. And what the run keeps at its entries, over a
//! VMRUN.

use hv_hwspec::svm::exit::{VMEXIT_INVALID, save_defined};
use hv_intrinsics::svm::Switch;
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::controls_wf;
use hv_virt::caps::Caps;
use hv_virt::exit::Exit;
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Activity, Reg};
use vstd::prelude::*;

use super::chain::{Chain, last_route, lemma_stops, lemma_went_in};
use super::spec::{
    carries, child_kept, ends, exited_from, goes_in, holding, holds_exit, logged, looping,
    reads_last, usable,
};
use super::{Ran, Runner};
use crate::block::Block;
use crate::block::entry::proofs as entry;
use crate::block::entry::spec::accepts;
use crate::block::events::spec::{debug_taken, injected_rip};
use crate::block::exit::spec::page_fault;
use crate::block::exit::{End, Routed};
use crate::block::run::proofs::lemma_same;
use crate::block::run::regs::proofs::{
    lemma_adjusted, lemma_adjusts_trans, lemma_after, lemma_carried, lemma_ran, lemma_ran_once,
    lemma_same_regs, lemma_taken,
};
use crate::block::run::regs::{
    adjusts, fault_of, keeps_debugctl, ran_debugctl, ran_last, ran_on_own, ran_once, run_of,
    settles,
};
use crate::block::run::spec::{adjusted_kept, beside_kept, formed, owned_kept, same};
use crate::block::run_msrs::spec::debugctl_taken;
use crate::cpu::Vmrun;
use crate::step::Armed;
use crate::step::spec::disarmed;

verus! {

/// `Processor::lemma_valid_splits` for `r`: the entry checks on a canonical block with no injection
/// are the checks on its controls and those on its view's guest state.
pub proof fn lemma_valid_splits<H>(r: &Runner<H>, block: Block)
    requires
        block.canonical(),
        block.guest().injection is None,
    ensures
        r.spec_valid(&block) == (r.spec_controls_ok(&block) && (usable(r.spec_entry_caps())
            ==> accepts(r.spec_entry_caps(), block.guest().state()))),
{
    if usable(r.spec_entry_caps()) {
        entry::lemma_valid_splits(r.spec_entry_caps(), block);
    }
}

/// `Processor::lemma_controls_ok` for `r`: the controls of a canonical block that hv keeps well
/// formed for what the backend offers on the processor pass there, since the offer's
/// physical-address width is the processor's (`offer::spec::offer`).
pub proof fn lemma_controls_ok<H>(r: &Runner<H>, block: Block)
    requires
        block.canonical(),
        controls_wf(&block, r.spec_offer()),
    ensures
        r.spec_controls_ok(&block),
{
    if usable(r.spec_entry_caps()) {
        entry::lemma_controls_ok(r.spec_entry_caps(), r.spec_offer(), block);
    }
}

/// A block that passes the entry checks on `r`'s processor passes those on its controls there.
pub proof fn lemma_valid_controls<H>(r: &Runner<H>, block: Block)
    requires
        r.spec_valid(&block),
    ensures
        r.spec_controls_ok(&block),
{
    if usable(r.spec_entry_caps()) {
        entry::lemma_valid_controls(r.spec_entry_caps(), block);
    }
}

/// A run that changed only the guest's registers of guest `t`, the SYSCALL MSRs and IA32_SPEC_CTRL
/// among them, giving `x`, and kept the bits of CR0 and CR4 that hv owns, is one that hv-virt's `ran`
/// allows, the injections aside.
pub proof fn lemma_ran_regs(t: Guest, x: Guest)
    requires
        x == (Guest { regs: x.regs, syscall: x.syscall, spec_ctrl: x.spec_ctrl, ..t }),
        owned_kept(x, t),
    ensures
        ran(Guest { injection: None, ..t }, Guest { injection: None, ..x }),
{
}

/// A run that ends where nothing since its last entry is to be kept (`enter::Runner::held`) takes
/// the planned injection out of guest `g`, which leaves `g1`, calls step `armed` off, which leaves
/// `g2`, and may unblock NMIs, which leaves `h`. So hv-svm changes only registers that it takes for
/// itself.
pub(super) proof fn lemma_held(g: Guest, g1: Guest, g2: Guest, h: Guest, armed: Option<Armed>)
    requires
        g1 == (Guest { injection: None, ..g }),
        g2 == match armed {
            Some(a) => disarmed(g1, a),
            None => g1,
        },
        h == g2 || h == (Guest { nmi_blocked: false, ..g2 }),
    ensures
        adjusts(g, h),
{
    lemma_same_regs(g, g1);
    if let Some(a) = armed {
        lemma_adjusted(g1, a, arbitrary(), 0);
        lemma_adjusts_trans(None, g, g1, g2);
    }
    lemma_same_regs(g2, h);
    lemma_adjusts_trans(None, g, g2, h);
}

/// VMRUN `v`, which hv composed from a block with view `t`, stepped if `armed`, entered as
/// `entered`, with the trampoline's switch `before`, and which left block `a` and switch `after`,
/// added its run to the processor's, if its guest ran (`Block::run`), from runner `r0` to `r`. So
/// these are what `logged` says, where hv ended the VMRUN as `ran`, with block `b`, which keeps
/// what hv-svm changes itself around a run as `a` has it (`adjusted_kept`).
pub(super) proof fn lemma_once<H>(
    r0: Runner<H>,
    r: Runner<H>,
    v: Vmrun,
    t: Guest,
    armed: Option<Armed>,
    entered: Block,
    a: Block,
    before: Switch,
    after: Switch,
    b: Block,
    ran: Ran,
)
    requires
        r.spec_runs() == if v.code() == VMEXIT_INVALID {
            r0.spec_runs()
        } else {
            r0.spec_runs().push(run_of(v))
        },
        ran_on_own(r.on(), entered, a, v),
        ran_debugctl(entered, armed is Some, before, after, v),
        a.guest().reg(Reg::DebugCtl) == t.reg(Reg::DebugCtl),
        v.guest() == t,
        v.taken().vmcb.control.exit_code == v.code(),
        entered.guest() == t.with_reg(Reg::Rip, injected_rip(t)),
        match ran {
            Ran::Gated => false,
            Ran::Broken(_) => b.spec_routed().end matches End::Broken(code, _) && code == v.code(),
            Ran::Exited => {
                &&& save_defined(v.code()) && settles(v.taken(), b.guest())
                &&& b.page()@.control == v.taken().vmcb.control
                &&& b.guest() == (Guest {
                    regs: b.guest().regs,
                    syscall: b.guest().syscall,
                    spec_ctrl: b.guest().spec_ctrl,
                    ..t
                })
                &&& adjusted_kept(a, b.guest())
                &&& beside_kept(t, a.guest())
                &&& formed(b)
                &&& b.guest().reg(Reg::DebugCtl) == if before.debugctl {
                    debugctl_taken(a, after)
                } else {
                    a.guest().reg(Reg::DebugCtl)
                }
                &&& b.entry_rip() == injected_rip(t) && b.rewind_rip() == t.reg(Reg::Rip)
            },
        },
    ensures
        logged(r0, r, t, armed, b, ran),
{
    reveal(logged);
    let (runs, e) = (r0.spec_runs(), run_of(v));
    assert(runs.push(e).last() == e);
    if v.code() != VMEXIT_INVALID {
        lemma_ran_once(r.on(), runs, entered, a, v, t);
    }
    if ran is Exited {
        lemma_taken(r.on(), runs, entered, a, v, t, b.guest());
        reveal(ran_once);
        assert(forall|x: u64| 0u64 & x == 0) by (bit_vector);
    }
}

/// The `enter` that started with runner `r0` and block `b0` carries block `p` at runner `was`, from
/// which it makes one VMRUN more (`logged`), which ended as `ended`, with runner `r` and block `b`:
/// where the guest didn't run, or its run left nothing to keep, so that the block is as it was, the
/// `enter` can end there; and otherwise that run is its last so far (`ran_last`).
pub(super) proof fn lemma_logged<H>(
    r0: Runner<H>,
    was: Runner<H>,
    r: Runner<H>,
    b0: Block,
    p: Block,
    armed: Option<Armed>,
    b: Block,
    ended: Ran,
)
    requires
        carries(r0, was, b0, p),
        r.on() == was.on(),
        ran(b0.guest(), Guest { injection: None, ..p.guest() }),
        logged(was, r, p.guest(), armed, b, ended),
        !(ended is Exited) ==> b.guest() == p.guest(),
        ended is Gated ==> b.spec_routed().end is Held,
        !(ended is Exited) ==> b.spec_routed() == (Routed {
            end: b.spec_routed().end,
            ..p.spec_routed()
        }),
        ended matches Ran::Broken(e) ==> e is TripleFault || e is Unsupported,
    ensures
        ended is Gated ==> r.spec_runs() == was.spec_runs() && ends(r0, r, b0, b, Exit::Nmi, false),
        ended matches Ran::Broken(e) ==> ends(r0, r, b0, b, e, false),
        ended is Exited ==> ran_last(
            r.on(),
            r0.spec_runs(),
            r.spec_runs(),
            b0.guest(),
            p.guest(),
            Some(b.guest()),
        ),
{
    reveal(logged);
    let (on, before, runs, next, g) = (
        r.on(),
        r0.spec_runs(),
        was.spec_runs(),
        r.spec_runs(),
        p.guest(),
    );
    lemma_same_regs(g, g);
    reveal(ran_once);
    if ended is Exited {
        lemma_ran(on, before, runs, next, b0.guest(), g, Some(b.guest()));
    } else if next == runs {
        lemma_carried(on, before, runs, b0.guest(), g, g);
    } else {
        lemma_ran(on, before, runs, next, b0.guest(), g, None);
        reveal(ran_last);
        lemma_after(on, before, next, b0.guest(), g, None, g);
    }
}

/// The run routed the exit of the processor's last run, of which `v` is the record
/// (`exited_from`), from block `a`, which left `b`: its record of that route has what the processor
/// reported of that run's exit (`reads_last`).
pub(super) proof fn lemma_recorded<H>(
    r0: Runner<H>,
    r: Runner<H>,
    v: Vmrun,
    taken: Block,
    armed: bool,
    a: Block,
    b: Block,
)
    requires
        exited_from(r, v, taken, armed, a),
        b.spec_routed().end is Routed,
        b.spec_routed().code == a.page().control.exit_code,
        b.spec_routed().info1 == a.page().control.exit_info1,
        b.spec_routed().info2 == a.page().control.exit_info2,
        b.spec_routed().control == a.page()@.control,
    ensures
        reads_last(r0, r, b.spec_routed()),
        fault_of(r.spec_runs().last()) == page_fault(a),
{
}

/// The same of what the `enter` carries of the exits (`Chain`): the VMRUN of block `b`'s guest,
/// with step `armed`, if any, is one that the run may make (`goes_in`), and hv ended it as `ended`,
/// with block `c`.
pub(super) proof fn lemma_in_chain<H>(
    r0: Runner<H>,
    was: Runner<H>,
    r: Runner<H>,
    b0: Block,
    b: Block,
    c: Block,
    armed: Option<Armed>,
    ended: Ran,
)
    requires
        carries(r0, was, b0, b),
        r.on() == was.on(),
        goes_in(b0, b, armed),
        logged(was, r, b.guest(), armed, c, ended),
        ended is Gated ==> c.spec_routed().end is Held,
    ensures
        if ended is Exited {
            &&& Chain::of(r0, r, b0).went_in(armed)
            &&& holds_exit(r.on(), r.spec_runs().last(), c)
            &&& keeps_debugctl(r.spec_runs().last(), armed, c.guest())
            &&& r.spec_runs().last().guest == b.guest()
        } else {
            Chain::of(r0, r, b0).stops(b.guest(), armed, c.spec_routed().end)
        },
{
    reveal(logged);
    reveal(ran_once);
    let (e, f) = (Chain::of(r0, was, b0), Chain::of(r0, r, b0));
    lemma_stops(e, b0, b, armed);
    if f.runs != e.runs {
        lemma_went_in(e, f, last_route(b), b.spec_routed().guest, armed);
    }
}

/// Taking the guest's pending debug exception (`block::events::spec::debug_taken`) changes only
/// DR6, the pending debug exceptions, and the planned event. So guest `h`, which it leaves of `g`,
/// is one that a run of `g0`'s guest could have left wherever `g` is, the planned events aside,
/// and a child's guest keeps what its run promises.
pub proof fn lemma_debug_taken(g0: Guest, g: Guest, h: Guest)
    requires
        h == debug_taken(g),
    ensures
        ran(g0, Guest { injection: None, ..g }) ==> ran(g0, Guest { injection: None, ..h }),
        forall|child: bool, debugctl: u64, activity: Activity| #[trigger]
            child_kept(child, debugctl, activity, g) ==> child_kept(child, debugctl, activity, h),
{
    assert(h.reg(Reg::Cr0) == g.reg(Reg::Cr0) && h.reg(Reg::Cr4) == g.reg(Reg::Cr4));
    assert(h.reg(Reg::DebugCtl) == g.reg(Reg::DebugCtl));
}

/// What goes in at a VMRUN of the run (`goes_in`) is the guest of block `b` and its last route's
/// record, so block `c`, which has the same, goes in as `b` does.
pub(super) proof fn lemma_goes_in(b0: Block, b: Block, c: Block, armed: Option<Armed>)
    requires
        goes_in(b0, b, armed),
        c.guest() == b.guest(),
        c.spec_routed() == b.spec_routed(),
    ensures
        goes_in(b0, c, armed),
{
}

/// At an entry of the run from runner `r0` and block `b0` (`looping`), the runner and the block have
/// what a VMRUN asks of them (`Runner::enter_once`), and the guest is one that a run could have left.
pub(super) proof fn lemma_enterable<H>(
    r0: Runner<H>,
    r: Runner<H>,
    b0: Block,
    b: Block,
    armed: Option<Armed>,
)
    requires
        looping(r0, r, b0, b, armed),
        b0.canonical(),
    ensures
        r.spec_valid(&b),
        b.canonical(),
        b.guest().intercepts.nmi,
        b.guest().nested_root == b0.guest().nested_root,
        b.guest().filter == b0.guest().filter,
        ran(b0.guest(), Guest { injection: None, ..b.guest() }),
{
}

/// What the run keeps at an entry (`looping`), at runner `p` with block `b`, it keeps over the VMRUN,
/// at runner `q` with block `c`, which the VMRUN entered.
pub(super) proof fn lemma_looping<H>(
    r0: Runner<H>,
    p: Runner<H>,
    q: Runner<H>,
    b0: Block,
    b: Block,
    c: Block,
    armed: Option<Armed>,
)
    requires
        looping(r0, p, b0, b, armed),
        q.id() == p.id(),
        q.spec_offer() == p.spec_offer(),
        q.spec_entry_caps() == p.spec_entry_caps(),
        q.spec_current() == p.spec_current(),
        q.spec_cached() == p.spec_cached(),
        q.spec_linear() == p.spec_linear(),
        q.spec_mitigations() == p.spec_mitigations(),
        p.spec_iret() ==> q.spec_iret(),
        q.spec_valid(&c),
        c.guest() == b.guest(),
        c.placement() == b.placement(),
        b.canonical() ==> c.canonical(),
        forall|x: Caps| #[trigger] c.filter_ok(x) == b.filter_ok(x),
    ensures
        looping(r0, q, b0, c, armed),
{
}

/// And after a VMRUN that left nothing to keep, block `d` holds what `c` does, which is all that the
/// run's end asks (`holding`).
pub(super) proof fn lemma_holding<H>(
    r0: Runner<H>,
    r: Runner<H>,
    b0: Block,
    c: Block,
    d: Block,
    armed: Option<Armed>,
)
    requires
        looping(r0, r, b0, c, armed),
        child_kept(
            b0.placement().child,
            b0.guest().reg(Reg::DebugCtl),
            b0.guest().activity,
            c.guest(),
        ),
        same(d, c),
    ensures
        holding(r0, r, b0, d),
        d.guest() == c.guest(),
{
    lemma_same(d, c);
}

} // verus!
