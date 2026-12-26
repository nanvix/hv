// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child runs on its own registers, in each entry of its run (T6, #3026).
//!
//! The run's steps have its entries that ran the VP (`steps::Steps::entries`): the VP's guest as
//! the control block in hv's record had it before the entry, and as it has it after, how many runs
//! of the guest the CPU made in between, and what the CPU held in the registers that hv switches
//! itself, before the entry and after it. The CPU has its own record of all the runs of guests that
//! it made (`Processor::runs`), which only `Processor::enter` adds to, and a token says what it
//! holds (`hv_virt::held::Held`), which only trusted code changes. `all_on_own` puts them side by
//! side with the steps: what the CPU's record gained since the run began is these entries' runs, in
//! their order, and none else, and each entry is as `on_own` says.
//!
//! In every register that the backend switches, but for the few that docs/theorem-coverage.md
//! names, the guest found what the block has for it, and at the guest's own exit, the block has
//! what it left there. In the ones that hv switches itself, it found what the CPU held, which is
//! what the entry before left there, but for the XCR0 and the IA32_XSS that hv set at an exit in
//! between, in the CPU and in the record together (`Switched::reloads`).
//!
//! So a run can't enter the VP on another VP's registers, or lose what the VP left. No entry is
//! missing from its steps, and its steps have no exit of the guest's own that no run of the guest
//! made.

use hv_hwspec::regs::Reg as HwReg;
use hv_virt::block::ControlBlock;
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::guest::spec::Guest;
use hv_virt::held::{Held, keeps, same, software};
use hv_virt::processor::{Processor, kept};
use vstd::prelude::*;

use super::steps::{Entered, runs_of};
use crate::record::spec::determined;
use crate::switch::IA32_XSS;
use crate::switch::held::Switched;

verus! {

/// What hv found in entry `e`, beside the record that it planned the entry from.
pub open spec fn found(e: Entered) -> Switched {
    Switched { held: e.made.had, xcr0: e.xcr0, xss: e.xss }
}

/// What the VP left at the end of entry `e`: a run changes the CPU's registers, and not the record.
pub open spec fn left(e: Entered) -> Switched {
    Switched { held: e.made.has, xcr0: e.xcr0, xss: e.xss }
}

/// A CPU `on` (`Processor::runs_on`), which had made `n` runs of guests, has made `runs` with an entry of a
/// child, and in each new one the child ran on its own registers. The child's guest was `g` in its record
/// before the entry, and `h` after it. In the registers that hv switches itself, the CPU held `held.0`
/// before it, and `held.1` after it. The entry returned `exit`:
/// - in the registers that the backend switches, what hv-virt's `Processor::lemma_own` says. There's a
///   run unless hv may have made the exit itself (`Exit::may_be_made`);
/// - in the ones that hv switches itself and the backend leaves alone, what
///   `Processor::lemma_passes` says: the first run found what the CPU held, each later one what the
///   one before it left, and the CPU holds what the last one left. That's what it held before in
///   XCR0 and IA32_XSS, which a child writes only through exits (`keeps`).
///
/// Both guests are ones that the record's view gives back (`determined`), so what hv-spec's model
/// of the VP has says what the child ran on (`switch::finds::own`).
#[verifier::opaque]
pub open spec fn on_own<P: Processor>(
    on: P::On,
    n: int,
    runs: Seq<P::Run>,
    held: (Held, Held),
    g: Guest,
    h: Guest,
    exit: Exit,
) -> bool {
    &&& determined(g, P::Block::spec_fixed()) && determined(h, P::Block::spec_fixed())
    &&& runs.len() >= n
    &&& !exit.may_be_made() ==> runs.len() > n
    &&& keeps(held.0, held.1, true)
    &&& if runs.len() == n {
        &&& same::<P::Block>(held.0, held.1)
        &&& forall|r: HwReg|
            P::exact(on, r) ==> #[trigger] P::Block::held(h, r) == P::Block::held(g, r)
    } else {
        &&& forall|r: HwReg|
            software(r) && P::Block::untouched(r) ==> #[trigger] P::found(runs[n], r) == held.0.at(
                r,
            )
        &&& forall|k: int, r: HwReg|
            n < k < runs.len() && software(r) && P::Block::untouched(r) ==> #[trigger] P::found(
                runs[k],
                r,
            ) == P::left(runs[k - 1], r)
        &&& forall|r: HwReg|
            software(r) && P::Block::untouched(r) ==> #[trigger] held.1.at(r) == P::left(
                runs.last(),
                r,
            )
        &&& forall|r: HwReg|
            P::exact(on, r) && P::loads(on, g, r) ==> #[trigger] P::found(runs[n], r)
                == P::Block::held(g, r)
        &&& forall|k: int| n < k < runs.len() ==> #[trigger] P::goes_on(on, runs[k - 1], runs[k])
        &&& !exit.may_be_made() ==> forall|r: HwReg|
            P::exact(on, r) ==> kept(h, r, #[trigger] P::left(runs.last(), r), P::Block::held(h, r))
        &&& P::takes(on, runs.last(), h) || {
            &&& exit is Unsupported || exit is TripleFault
            &&& forall|r: HwReg|
                P::exact(on, r) && P::loads(on, h, r) ==> #[trigger] P::found(runs.last(), r)
                    == P::Block::held(h, r)
        }
    }
}

/// What the last of `entries` left, or `start`, with which the run began, if there's none.
pub open spec fn last(start: Switched, entries: Seq<Entered>) -> Switched {
    if entries.len() == 0 {
        start
    } else {
        left(entries.last())
    }
}

/// `runs`, which a CPU `on` has made, are `start.0` and then the ones of entries `entries`, in their order,
/// and in each the child ran on its own registers (`on_own`). In the registers that hv switches itself,
/// each entry found what the one before it left, or `start.1`, for the first, but for what hv set at an
/// exit in between (`Switched::reloads`).
pub closed spec fn all_on_own<P: Processor>(
    on: P::On,
    start: (Seq<P::Run>, Switched),
    runs: Seq<P::Run>,
    entries: Seq<Entered>,
) -> bool
    decreases entries.len(),
{
    if entries.len() == 0 {
        runs == start.0
    } else {
        let e = entries.last();
        let n = runs.len() - e.made.runs;
        &&& n >= 0
        &&& all_on_own::<P>(on, start, runs.take(n), entries.drop_last())
        &&& last(start.1, entries.drop_last()).reloads::<P::Block>(found(e))
        &&& on_own::<P>(on, n, runs, (e.made.had, e.made.has), e.before, e.after, e.exit)
    }
}

/// A child's run has gone from `start` to `now` by entries `entries`, in each of which the child ran on
/// its own registers (`all_on_own`). Each of the two is the runs that CPU `on` has made, and what it holds
/// in the registers that hv switches itself, in which hv has set no more than the VP's exits asked since
/// the last entry (`Switched::reloads`).
pub open spec fn ran_own<P: Processor>(
    on: P::On,
    start: (Seq<P::Run>, Switched),
    now: (Seq<P::Run>, Switched),
    entries: Seq<Entered>,
) -> bool {
    &&& all_on_own::<P>(on, start, now.0, entries)
    &&& last(start.1, entries).reloads::<P::Block>(now.1)
}

/// The CPU made the runs `start.0`, and then those of entries `entries` (`steps::runs_of`).
pub proof fn lemma_runs_of<P: Processor>(
    on: P::On,
    start: (Seq<P::Run>, Switched),
    runs: Seq<P::Run>,
    entries: Seq<Entered>,
)
    requires
        all_on_own::<P>(on, start, runs, entries),
    ensures
        runs.len() == start.0.len() + runs_of(entries),
    decreases entries.len(),
{
    if entries.len() > 0 {
        let n = runs.len() - entries.last().made.runs;
        lemma_runs_of::<P>(on, start, runs.take(n), entries.drop_last());
    }
}

/// A run that made no entry yet is as it began.
pub proof fn lemma_none<P: Processor>(on: P::On, start: (Seq<P::Run>, Switched))
    ensures
        ran_own::<P>(on, start, start, Seq::empty()),
{
}

/// An entry that made no run leaves the child's run where it was, `now`, where the CPU's token still says
/// the same (`same`), and the VP's record has the same XCR0 and IA32_XSS.
pub proof fn lemma_no_more<P: Processor>(
    on: P::On,
    start: (Seq<P::Run>, Switched),
    now: (Seq<P::Run>, Switched),
    after: Switched,
    entries: Seq<Entered>,
)
    requires
        ran_own::<P>(on, start, now, entries),
        same::<P::Block>(now.1.held, after.held),
        after.xcr0 == now.1.xcr0 && after.xss == now.1.xss,
    ensures
        ran_own::<P>(on, start, (now.0, after), entries),
{
    let (from, held, xss) = (last(start.1, entries).held, now.1.held, HwReg::Msr(IA32_XSS));
    P::Block::lemma_switches(HwReg::Xcr0, false);
    P::Block::lemma_switches(xss, false);
    assert(after.held.at(HwReg::Xcr0) == held.at(HwReg::Xcr0) && after.held.at(xss) == held.at(
        xss,
    ));
    assert forall|r: HwReg|
        software(r) && P::Block::untouched(r) && !(r is Xcr0) && r
            != xss implies #[trigger] after.held.at(r) == from.at(r) by {
        assert(held.at(r) == from.at(r));
    }
}

/// One more entry, `e`, whose runs come right after the ones so far, and which found the CPU as it was,
/// `now`, belongs to the run.
pub proof fn lemma_one_more<P: Processor>(
    on: P::On,
    start: (Seq<P::Run>, Switched),
    now: (Seq<P::Run>, Switched),
    runs: Seq<P::Run>,
    entries: Seq<Entered>,
    e: Entered,
)
    requires
        ran_own::<P>(on, start, now, entries),
        now.0.is_prefix_of(runs),
        found(e) == now.1,
        runs.len() == now.0.len() + e.made.runs,
        on_own::<P>(
            on,
            now.0.len() as int,
            runs,
            (e.made.had, e.made.has),
            e.before,
            e.after,
            e.exit,
        ),
    ensures
        ran_own::<P>(on, start, (runs, left(e)), entries.push(e)),
{
    let all = entries.push(e);
    assert(all.drop_last() =~= entries);
    assert(runs.take(now.0.len() as int) =~= now.0);
}

/// How many runs of the guest the CPU made in entries `entries`.
pub open spec fn count(entries: Seq<Entered>) -> nat
    decreases entries.len(),
{
    if entries.len() == 0 {
        0
    } else {
        count(entries.drop_last()) + entries.last().made.runs
    }
}

/// The first `k` of a run's entries have the first of its runs, and only theirs.
proof fn lemma_first<P: Processor>(
    on: P::On,
    start: (Seq<P::Run>, Switched),
    runs: Seq<P::Run>,
    entries: Seq<Entered>,
    k: int,
)
    requires
        all_on_own::<P>(on, start, runs, entries),
        0 <= k <= entries.len(),
    ensures
        runs.len() == start.0.len() + count(entries),
        start.0.len() + count(entries.take(k)) <= runs.len(),
        all_on_own::<P>(
            on,
            start,
            runs.take((start.0.len() + count(entries.take(k))) as int),
            entries.take(k),
        ),
    decreases entries.len(),
{
    if entries.len() > 0 {
        let n = runs.len() - entries.last().made.runs;
        let rest = entries.drop_last();
        lemma_first::<P>(
            on,
            start,
            runs.take(n),
            rest,
            if k < entries.len() {
                k
            } else {
                k - 1
            },
        );
        if k < entries.len() {
            assert(rest.take(k) =~= entries.take(k));
            let m = (start.0.len() + count(entries.take(k))) as int;
            assert(runs.take(n).take(m) =~= runs.take(m));
        }
    }
    if k == entries.len() {
        assert(entries.take(k) =~= entries);
        assert(runs.take(runs.len() as int) =~= runs);
    }
}

/// The runs that the CPU made since a run began are the ones of its entries (`count`), and none
/// else.
pub proof fn lemma_count<P: Processor>(
    on: P::On,
    start: (Seq<P::Run>, Switched),
    runs: Seq<P::Run>,
    entries: Seq<Entered>,
)
    requires
        all_on_own::<P>(on, start, runs, entries),
    ensures
        start.0.is_prefix_of(runs),
        runs.len() == start.0.len() + count(entries),
{
    lemma_first::<P>(on, start, runs, entries, 0);
    assert(entries.take(0) =~= Seq::empty());
    assert(runs.take(start.0.len() as int) == start.0);
}

/// What a run's entry `k` did, by itself: its runs come right after the ones of the entries before
/// it (`count`), it found what these left, but for the XCR0 and the IA32_XSS that hv set in
/// between, and the child ran on its own registers in each (`on_own`). If the CPU held the record's
/// XCR0 and IA32_XSS as the run began, it does before the entry and after it.
pub proof fn lemma_entry<P: Processor>(
    on: P::On,
    start: (Seq<P::Run>, Switched),
    runs: Seq<P::Run>,
    entries: Seq<Entered>,
    k: int,
)
    requires
        all_on_own::<P>(on, start, runs, entries),
        0 <= k < entries.len(),
    ensures
        ({
            let (n, e) = (start.0.len() + count(entries.take(k)), entries[k]);
            &&& n + e.made.runs <= runs.len()
            &&& last(start.1, entries.take(k)).reloads::<P::Block>(found(e))
            &&& start.1.current() ==> found(e).current() && left(e).current()
            &&& on_own::<P>(
                on,
                n as int,
                runs.take((n + e.made.runs) as int),
                (e.made.had, e.made.has),
                e.before,
                e.after,
                e.exit,
            )
        }),
{
    let n = (start.0.len() + count(entries.take(k))) as int;
    lemma_first::<P>(on, start, runs, entries, k + 1);
    lemma_first::<P>(on, start, runs, entries, k);
    assert(entries.take(k + 1).drop_last() =~= entries.take(k));
    if start.1.current() {
        lemma_last_current::<P>(on, start, runs.take(n), entries.take(k));
        lemma_last_current::<P>(
            on,
            start,
            runs.take(n + entries[k].made.runs),
            entries.take(k + 1),
        );
    }
}

/// All along a run that began so, the CPU holds the XCR0 and the IA32_XSS that the VP's record has
/// (`Switched::current`): also as the last of its entries left it.
pub proof fn lemma_last_current<P: Processor>(
    on: P::On,
    start: (Seq<P::Run>, Switched),
    runs: Seq<P::Run>,
    entries: Seq<Entered>,
)
    requires
        all_on_own::<P>(on, start, runs, entries),
        start.1.current(),
    ensures
        last(start.1, entries).current(),
    decreases entries.len(),
{
    if entries.len() > 0 {
        let n = runs.len() - entries.last().made.runs;
        lemma_last_current::<P>(on, start, runs.take(n), entries.drop_last());
        reveal(on_own);
    }
}

/// An entry of child block `b` on CPU `p`, which left CPU `q` and block `c` with exit `info`, is one on
/// the child's own registers (`on_own`), unless a machine check failed it. The CPU held `had` before in
/// the registers that hv switches itself, and `has` after. The child's record before the entry has the
/// guest `g`, which holds the same registers as `b`'s: hv's plan for the entry is beside them.
pub proof fn lemma_entered<P: Processor>(
    p: P,
    b: P::Block,
    q: P,
    c: P::Block,
    info: ExitInfo,
    g: Guest,
    had: Held,
    has: Held,
)
    requires
        b.placement().child,
        q.own(&p, &b, &c, info),
        q.passes(&p, had, has),
        keeps(had, has, true),
        g.regs == b.guest().regs && g.syscall == b.guest().syscall && g.spec_ctrl
            == b.guest().spec_ctrl,
        determined(g, P::Block::spec_fixed()),
        determined(c.guest(), P::Block::spec_fixed()),
    ensures
        p.runs().is_prefix_of(q.runs()),
        info.exit is Gated ==> q.runs() == p.runs() && same::<P::Block>(had, has),
        info.exit != (Exit::MachineCheck { entry: true }) ==> on_own::<P>(
            q.runs_on(),
            p.runs().len() as int,
            q.runs(),
            (had, has),
            g,
            c.guest(),
            info.exit,
        ),
{
    let (n, runs, on) = (p.runs().len() as int, q.runs(), q.runs_on());
    q.lemma_own(&p, &b, &c, info);
    q.lemma_passes(&p, had, has);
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
