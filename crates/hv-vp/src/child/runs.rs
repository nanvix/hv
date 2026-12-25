// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child runs on its own registers, in each entry of its run (T6, #3026).
//!
//! The run's steps have its entries that ran the VP (`steps::Steps::entries`): the VP's guest as the
//! control block in hv's record had it before the entry, and as it has it after, and how many runs of
//! the guest the CPU made in between. The CPU has its own record of all the runs of guests that it made
//! (`Processor::runs`), which only `Processor::enter` adds to. `all_on_own` puts the two side by side:
//! what the CPU's record gained since the run began is these entries' runs, in their order, and none
//! else. And each entry is as hv-virt's `Processor::lemma_own` says of a child's (`on_own`): its guest
//! found what the block has for it in every register that the backend switches, but for the few that
//! docs/theorem-coverage.md names, and at the guest's own exit, the block has what it left there.
//!
//! So a run can't enter the VP on another VP's registers, or lose what the VP left. No entry is missing
//! from its steps, and its steps have no exit of the guest's own that no run of the guest made.

use hv_hwspec::regs::Reg as HwReg;
use hv_virt::block::ControlBlock;
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::processor::{Processor, kept};
use vstd::prelude::*;

use super::steps::Entered;

verus! {

/// A CPU `on` (`Processor::runs_on`), which had made `n` runs of guests, made `e.runs` more for entry `e`
/// of a child, which gives `runs`, and in each of them the child ran on its own registers, in what
/// hv-virt's `Processor::lemma_own` says of it. There's a run unless hv may have made the exit itself
/// (`Exit::may_be_made`).
#[verifier::opaque]
pub open spec fn on_own<P: Processor>(on: P::On, n: int, runs: Seq<P::Run>, e: Entered) -> bool {
    let g = e.before;
    let h = e.after;
    &&& runs.len() == n + e.runs
    &&& !e.exit.may_be_made() ==> e.runs > 0
    &&& if e.runs == 0 {
        forall|r: HwReg| P::exact(on, r) ==> #[trigger] P::Block::held(h, r) == P::Block::held(g, r)
    } else {
        &&& forall|r: HwReg|
            P::exact(on, r) && P::loads(on, g, r) ==> #[trigger] P::found(runs[n], r)
                == P::Block::held(g, r)
        &&& forall|k: int| n < k < runs.len() ==> #[trigger] P::goes_on(on, runs[k - 1], runs[k])
        &&& !e.exit.may_be_made() ==> forall|r: HwReg|
            P::exact(on, r) ==> kept(h, r, #[trigger] P::left(runs.last(), r), P::Block::held(h, r))
        &&& P::takes(on, runs.last(), h) || {
            &&& e.exit is Unsupported || e.exit is TripleFault
            &&& forall|r: HwReg|
                P::exact(on, r) && P::loads(on, h, r) ==> #[trigger] P::found(runs.last(), r)
                    == P::Block::held(h, r)
        }
    }
}

/// `runs`, which a CPU `on` has made, are `start` and then the ones of entries `entries`, in their order,
/// and in each the child ran on its own registers (`on_own`).
pub closed spec fn all_on_own<P: Processor>(
    on: P::On,
    start: Seq<P::Run>,
    runs: Seq<P::Run>,
    entries: Seq<Entered>,
) -> bool
    decreases entries.len(),
{
    if entries.len() == 0 {
        runs == start
    } else {
        let e = entries.last();
        let n = runs.len() - e.runs;
        &&& n >= 0
        &&& all_on_own::<P>(on, start, runs.take(n), entries.drop_last())
        &&& on_own::<P>(on, n, runs, e)
    }
}

/// A CPU's runs so far are its runs so far, and no entry's.
pub proof fn lemma_none<P: Processor>(on: P::On, runs: Seq<P::Run>)
    ensures
        all_on_own::<P>(on, runs, runs, Seq::empty()),
{
}

/// One more entry, `e`, whose runs come right after the ones so far, `before`, belongs to the run.
pub proof fn lemma_one_more<P: Processor>(
    on: P::On,
    start: Seq<P::Run>,
    before: Seq<P::Run>,
    runs: Seq<P::Run>,
    entries: Seq<Entered>,
    e: Entered,
)
    requires
        all_on_own::<P>(on, start, before, entries),
        before.is_prefix_of(runs),
        on_own::<P>(on, before.len() as int, runs, e),
    ensures
        all_on_own::<P>(on, start, runs, entries.push(e)),
{
    let all = entries.push(e);
    assert(runs.len() == before.len() + e.runs) by {
        reveal(on_own);
    }
    assert(all.drop_last() =~= entries);
    assert(runs.take(before.len() as int) =~= before);
}

/// An entry of child block `b` on CPU `p`, which left CPU `q` and block `c` with exit `info`, is one on
/// the child's own registers (`on_own`), unless a machine check failed it. The child's record before the
/// entry has the guest `g`, which holds the same registers as `b`'s: hv's plan for the entry is beside
/// them.
pub proof fn lemma_entered<P: Processor>(
    p: P,
    b: P::Block,
    q: P,
    c: P::Block,
    info: ExitInfo,
    g: hv_virt::guest::spec::Guest,
)
    requires
        b.placement().child,
        q.own(&p, &b, &c, info),
        g.regs == b.guest().regs && g.syscall == b.guest().syscall && g.spec_ctrl
            == b.guest().spec_ctrl,
    ensures
        p.runs().is_prefix_of(q.runs()),
        info.exit is Gated ==> q.runs() == p.runs(),
        info.exit != (Exit::MachineCheck { entry: true }) ==> on_own::<P>(
            q.runs_on(),
            p.runs().len() as int,
            q.runs(),
            Entered {
                runs: (q.runs().len() - p.runs().len()) as nat,
                before: g,
                after: c.guest(),
                exit: info.exit,
            },
        ),
{
    let (n, runs, on) = (p.runs().len() as int, q.runs(), q.runs_on());
    q.lemma_own(&p, &b, &c, info);
    assert forall|r: HwReg| #[trigger] P::Block::held(g, r) == P::Block::held(b.guest(), r) by {
        P::lemma_held(on, g, b.guest(), r);
    }
    if runs.len() > n {
        assert forall|r: HwReg| P::exact(on, r) && P::loads(on, g, r) implies #[trigger] P::found(
            runs[n],
            r,
        ) == P::Block::held(g, r) by {
            P::lemma_held(on, g, b.guest(), r);
        }
    }
    reveal(on_own);
}

} // verus!
