// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What becomes of a guest's RIP, RFLAGS, DR6, and IA32_DEBUGCTL over the VMRUNs of one
//! `Processor::enter` (T6). hv-svm changes these four itself around a guest's runs
//! (`block::run::regs::adjusted`), so that what a guest finds there isn't just what it left. This
//! says exactly what it is: the guest of each VMRUN is the one that the exit before it gives
//! (`follows`), the first one's is the one with which `enter` started, and the view that `enter`
//! leaves is the one that its last exit gives, or the one at whose entry it ended
//! (`Chain::closes`). It leaves open only what hv keeps beside a guest's view (`gives`). Where the
//! exit's fields don't name the instruction, hv reads it from the bytes at RIP, and this says which:
//! the ones that it fetched there since the processor's last run of a guest (`At`). hv-svm makes
//! these changes to the four, and no other:
//!
//! - **A software event's RIP.** INT n, INT3, INTO, and ICEBP's #DB push the RIP past their
//!   instruction, so the VMRUN that injects one enters there (`injected_rip`). If the exit cut the
//!   delivery short, with the guest still there, RIP goes back to the instruction (`rewinds`), from
//!   which hv delivers the event again, or the fault that the delivery raised.
//! - **A step's TF and BS.** hv runs the guest over one instruction with TF set and DR6.BS clear
//!   (`stepping`): over the IRET at which it exited, or over the instruction in its interrupt
//!   shadow, for its NMI window (`enters_as`). After the exit, TF is the guest's own again, or what
//!   the instruction loaded there (POPF, IRET, SYSRET), and BS is as it was, unless the trap was
//!   the guest's own, too (`step::spec::finished`). If hv calls the step off, both are as they were
//!   (`disarmed`).
//! - **IA32_DEBUGCTL's BTF,** without which a step runs (`finds_debugctl`): after the step, it's
//!   the guest's own again. In the guest's other runs, a #DB that it takes clears it, and hv takes
//!   that over (`keeps_debugctl`).
//! - **A pending #DB,** such as the single-step trap that the guest is due after an instruction
//!   which hv completed while TF was set. When hv delivers it, DR6 has its conditions
//!   (`debug_taken`).
//! - **A completed instruction,** the one that the exit names by its code, its EXITINFO, and the
//!   bytes at RIP (`block::exit::spec::insn_back`): RIP goes past it, RFLAGS.RF is clear, and if TF
//!   is set and BTF isn't, the single-step #DB is left pending (`completed`). A WRMSR may write
//!   IA32_DEBUGCTL.
//!
//! After an intercepted #DF, the APM leaves RIP undefined (§15.12.9), and hv puts the guest back as
//! it went in. IA32_SPEC_CTRL isn't here where hv doesn't switch it (`cpu::On`), since no guest
//! reaches it there.

use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::VMEXIT_INVALID;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::event::spec::cut_len;
use hv_virt::exit::ExitInfo;
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;

use super::Runner;
use super::spec::{at_entry, goes_in, holds_exit, shadow_stepped};
use crate::block::Block;
use crate::block::events::spec::debug_taken;
use crate::block::exit::spec::{
    cut, exited, needs_bytes, raised, read, reported, source, stepped, taken_back,
};
use crate::block::exit::{End, Route};
use crate::block::run::regs::{finds_debugctl, keeps_debugctl};
use crate::cpu::{On, Run};
use crate::fetch::Port;
use crate::fetch::spec::Fetches;
use crate::step::Armed;
use crate::step::spec::disarmed;

verus! {

/// Processor `on` once it has made `runs` runs of guests, and before the next one, with what it has
/// fetched (`fetches`).
pub ghost struct At {
    pub on: On,
    pub fetches: Fetches,
    pub runs: nat,
}

impl At {
    /// hv has fetched `bytes` at the RIP of the guest in view `g`, since the processor's last run of
    /// a guest (`fetch::spec::fetched_at`).
    pub open spec fn fetched(self, g: Guest, bytes: Seq<u8>) -> bool {
        (self.fetches)(self.runs, g, bytes)
    }

    /// hv decodes `bytes` after block `b`'s exit, the one of the processor's last run: what it has
    /// fetched for that, or none if the exit needs none (`block::exit::spec::needs_bytes`).
    #[verifier::opaque]
    pub open spec fn decodes(self, b: Block, bytes: Seq<u8>) -> bool {
        if needs_bytes(b) {
            self.fetched(b.guest(), bytes)
        } else {
            bytes.len() == 0
        }
    }
}

/// Guest `y` is exactly the one that the exit of run `e` gives, over which hv stepped the guest
/// with `a`, if at all, where the exit pipeline of processor `at` takes the exit back into the
/// guest as `r` (`block::exit::spec::taken_back`), by the bytes that it fetched (`At::decodes`).
///
/// That reads more than the run's record has: what hv keeps beside the guest's view, which is
/// whether the entry kicked its own CPU, whose guest it is, and the bits of IA32_EFER that the guest
/// may set. This leaves those open, and `Block::route`'s contract has them. It also leaves open what
/// `holds_exit` does: the bits of CR0, DR6, and DR7 that read as fixed values, and IA32_SPEC_CTRL
/// where hv doesn't switch it.
pub open spec fn gives(at: At, e: Run, a: Option<Armed>, r: Route, y: Guest) -> bool {
    exists|b: Block, bytes: Seq<u8>|
        holds_exit(at.on, e, b) && keeps_debugctl(e, a, b.guest()) && at.decodes(b, bytes)
            && #[trigger] taken_back(b, a, bytes, at.on.caps, r, y)
}

/// Report `info` says of block `b`'s exit, over which hv stepped the guest with `a`, if at all, what
/// the exit's fields give, with the bytes `bytes` at RIP: the exit itself, of the guest that it left
/// (`block::exit::spec::source`), and the event whose delivery it cut short, if any (`cut`), with
/// its instruction's length if it's a software event (`raised`). That's the planned one, if it never
/// got that far, and otherwise EXITINTINFO's.
#[verifier::opaque]
pub open spec fn tells(
    caps: SvmCaps,
    b: Block,
    a: Option<Armed>,
    bytes: Seq<u8>,
    info: ExitInfo,
) -> bool {
    let c = b.page().control;
    let exit = (c.exit_code, c.exit_info1, c.exit_info2);
    &&& info.reportable()
    &&& info.interrupted == cut(b, c.exit_int_info, bytes) && raised(b, c.exit_int_info, bytes)
    &&& exists|d: Block|
        {
            &&& d.guest() == exited(b, a) && d.efer_bits() == b.efer_bits()
            &&& source(
                #[trigger] read(d, exit, bytes, caps, b.spec_kicked(), Route::Report(info)),
                info,
            )
        }
}

/// Report `info` hands back event `i`, which was to go in, if any, with its instruction's length if
/// it's a software event.
pub open spec fn hands_back(info: ExitInfo, i: Option<Injection>) -> bool {
    info.interrupted == i && info.insn_len == cut_len(i)
}

/// What `Block::route` promises of guest `y`, which it leaves with route `r` after block `b`'s
/// exit, the one of the last run of processor `at`, over which hv stepped the guest with `a`, if at
/// all, by the bytes that hv fetched (`At::decodes`): exactly the one that goes back in
/// (`taken_back`), or that the exit left, where it reports it (`reported`, `tells`), with the
/// guest's NMIs unblocked if the exit cut one short. Of one that hv puts back, it promises nothing.
pub open spec fn routes(at: At, b: Block, a: Option<Armed>, r: Route, y: Guest) -> bool {
    r is PutBack || exists|bytes: Seq<u8>| #[trigger]
        at.decodes(b, bytes) && match r {
            Route::Report(info) => {
                &&& stepped(b, a) && tells(at.on.caps, b, a, bytes, info)
                &&& reported(exited(b, a), info.interrupted, y)
            },
            _ => taken_back(b, a, bytes, at.on.caps, r, y),
        }
}

/// Guest `t` is the one with which hv enters on processor `at`, with step `a`, if any, where the
/// exit pipeline left guest `y` with route `r`, or where the `enter` started with it (`None`), as
/// `spec::goes_in` says:
/// - after an IRET's exit, `y` itself, which the pipeline has set up for its step over the IRET;
/// - otherwise, `y` with its pending #DB taken (`debug_taken`), as hv steps it over the instruction
///   in its interrupt shadow, if it does (`spec::shadow_stepped`).
pub open spec fn enters_as(at: At, y: Guest, r: Option<Route>, t: Guest, a: Option<Armed>) -> bool {
    match (r, a) {
        (Some(Route::Step(s)), _) => a == Some(s) && t == y,
        (_, Some(s)) => shadow_stepped(at, debug_taken(y), t, s),
        (_, None) => t == debug_taken(y),
    }
}

/// Guest `t`, with which hv entered with step `s`, if any, is exactly the one that the exit of run
/// `e` gives, the last one that processor `at` had made, over which hv stepped the guest with `a`,
/// if at all.
pub open spec fn follows(at: At, e: Run, a: Option<Armed>, t: Guest, s: Option<Armed>) -> bool {
    exists|r: Route, y: Guest| #[trigger] gives(at, e, a, r, y) && enters_as(at, y, Some(r), t, s)
}

/// Guest `t`, which was to go in with step `a`, if any, as hv leaves it where the `enter` ends
/// there instead: without the step (`disarmed`), and without the planned event, which hv reports
/// (`Chain::closes`), with NMIs unblocked if it's an NMI.
pub open spec fn called_off(t: Guest, a: Option<Armed>) -> Guest {
    let g = Guest { injection: None, ..t };
    let h = match a {
        Some(a) => disarmed(g, a),
        None => g,
    };
    Guest { nmi_blocked: h.nmi_blocked && t.injection != Some(Injection::Nmi), ..h }
}

/// Whether hv gave up on the last run of an `enter` that ended as the block's record says, `end`,
/// and put the guest back as it went in there: it refused the run's exit, or the VMRUN broke. A
/// VMRUN that the processor refused (VMEXIT_INVALID) was no run.
pub open spec fn put_back(end: End) -> bool {
    match end {
        End::Refused(_) => true,
        End::Broken(code, _) => code != VMEXIT_INVALID,
        _ => false,
    }
}

/// The route of the last exit that the run of block `b` routed, if it routed one.
pub open spec fn last_route(b: Block) -> Option<Route> {
    if b.spec_routed().end is Started {
        None
    } else {
        Some(b.spec_routed().route)
    }
}

/// The VMRUNs of one `Processor::enter`: the processor, with what it fetches (`At`), the runs that
/// it had made when the `enter` started, all that it has made by now, and the guest with which the
/// `enter` started.
pub ghost struct Chain {
    pub on: On,
    pub fetches: Fetches,
    pub before: Seq<Run>,
    pub runs: Seq<Run>,
    pub start: Guest,
}

impl Chain {
    /// The `enter` that started with runner `r0` and block `b0`, at runner `r`.
    pub open spec fn of<H: Port>(r0: Runner<H>, r: Runner<H>, b0: Block) -> Chain {
        let (on, fetches) = (r.on(), r.at().fetches);
        Chain { on, fetches, before: r0.spec_runs(), runs: r.spec_runs(), start: b0.guest() }
    }

    /// The processor once it had made `i` runs.
    pub open spec fn at(self, i: int) -> At {
        At { on: self.on, fetches: self.fetches, runs: i as nat }
    }

    /// The processor by now.
    pub open spec fn now(self) -> At {
        self.at(self.runs.len() as int)
    }

    /// hv stepped the guest in each of the `enter`'s runs as `steps` says, or not at all: the first
    /// guest that went in is the one with which the `enter` started (`enters_as`), each later one
    /// is the one that the exit before it gave (`follows`), and each found its own IA32_DEBUGCTL,
    /// but for BTF in a step (`finds_debugctl`).
    pub open spec fn linked(self, steps: Seq<Option<Armed>>) -> bool {
        let (n, runs) = (self.before.len() as int, self.runs);
        &&& self.before.is_prefix_of(runs)
        &&& steps.len() == runs.len() - n
        &&& steps.len() > 0 ==> enters_as(self.at(n), self.start, None, runs[n].guest, steps[0])
        &&& forall|k: int|
            0 < k < steps.len() ==> #[trigger] follows(
                self.at(n + k),
                runs[n + k - 1],
                steps[k - 1],
                runs[n + k].guest,
                steps[k],
            )
        &&& forall|k: int| 0 <= k < steps.len() ==> #[trigger] finds_debugctl(runs[n + k], steps[k])
    }

    /// The `enter` goes on from guest `y`, which the exit of its last run gave with route `r`, or
    /// with which it started, if it made no run yet (`None`).
    #[verifier::opaque]
    pub open spec fn awaits(self, r: Option<Route>, y: Guest) -> bool {
        exists|steps: Seq<Option<Armed>>| #[trigger]
            self.linked(steps) && match r {
                Some(r) => steps.len() > 0 && gives(
                    self.now(),
                    self.runs.last(),
                    steps.last(),
                    r,
                    y,
                ),
                None => steps.len() == 0 && y == self.start,
            }
    }

    /// The `enter` made its last run with step `a`, if any.
    #[verifier::opaque]
    pub open spec fn went_in(self, a: Option<Armed>) -> bool {
        exists|steps: Seq<Option<Armed>>| #[trigger]
            self.linked(steps) && steps.len() > 0 && steps.last() == a
    }

    /// The `enter` can end, as the block's record says (`end`), at an entry of guest `t` with step
    /// `a`, if any: at its last run's, if hv gave up on that run (`put_back`), and otherwise at one
    /// that it didn't make.
    #[verifier::opaque]
    pub open spec fn stops(self, t: Guest, a: Option<Armed>, end: End) -> bool {
        if put_back(end) {
            self.went_in(a) && t == self.runs.last().guest
        } else {
            exists|r: Option<Route>, y: Guest| #[trigger]
                self.awaits(r, y) && enters_as(self.now(), y, r, t, a)
        }
    }

    /// The `enter` returned `info`, ended as the block's record says (`end`), and left guest `g`:
    /// - with its last run's exit, if `reported_last`, exactly the guest that this exit left, with
    ///   a step over, and RIP back where that's due (`block::exit::spec::exited`);
    /// - if the gate held it back before anything ran, the one with which it started;
    /// - otherwise the one at whose entry it ended (`stops`, `called_off`).
    ///
    /// In the first, `info` has what that exit gives, with the event whose delivery it cut short
    /// (`tells`), and in the last two, the event that was to go in (`hands_back`), which `g` no
    /// longer has.
    #[verifier::opaque]
    pub open spec fn closes(self, g: Guest, info: ExitInfo, end: End, reported_last: bool) -> bool {
        if reported_last {
            exists|a: Option<Armed>, b: Block| #[trigger]
                self.went_in(a) && #[trigger] holds_exit(self.on, self.runs.last(), b)
                    && keeps_debugctl(self.runs.last(), a, b.guest()) && routes(
                    self.now(),
                    b,
                    a,
                    Route::Report(info),
                    g,
                )
        } else if info.exit is Gated {
            &&& self.runs == self.before
            &&& g == (Guest { injection: None, ..self.start })
            &&& hands_back(info, self.start.injection)
        } else {
            exists|t: Guest, a: Option<Armed>| #[trigger]
                self.stops(t, a, end) && g == called_off(t, a) && hands_back(info, t.injection)
        }
    }
}

/// An `enter` that made no run yet goes on from the guest with which it started.
pub proof fn lemma_begins(e: Chain)
    requires
        e.runs == e.before,
    ensures
        e.awaits(None, e.start),
{
    reveal(Chain::awaits);
    assert(e.linked(Seq::empty()));
}

/// The `enter` can end at the entry of block `b`'s guest that it was to make next (`goes_in`), or
/// at which its pending #DB ends it (`at_entry`).
pub proof fn lemma_stops(e: Chain, b0: Block, b: Block, a: Option<Armed>)
    requires
        e.awaits(last_route(b), b.spec_routed().guest),
        goes_in(e.now(), b0, b, a) || a is None && at_entry(b0, b),
    ensures
        enters_as(e.now(), b.spec_routed().guest, last_route(b), b.guest(), a),
        forall|end: End| !put_back(end) ==> #[trigger] e.stops(b.guest(), a, end),
{
    reveal(Chain::stops);
}

/// The `enter` makes one more run, with step `a`, if any, which gives `f`. If hv gives up on it,
/// the `enter` ends with the guest put back.
pub proof fn lemma_went_in(e: Chain, f: Chain, r: Option<Route>, y: Guest, a: Option<Armed>)
    requires
        e.awaits(r, y),
        f == (Chain { runs: e.runs.push(f.runs.last()), ..e }),
        enters_as(e.now(), y, r, f.runs.last().guest, a),
        finds_debugctl(f.runs.last(), a),
    ensures
        f.went_in(a),
        forall|end: End| put_back(end) ==> #[trigger] f.stops(f.runs.last().guest, a, end),
{
    reveal(Chain::awaits);
    reveal(Chain::went_in);
    reveal(Chain::stops);
    let (n, runs, next) = (e.before.len() as int, e.runs, f.runs);
    let steps = choose|steps: Seq<Option<Armed>>| #[trigger]
        e.linked(steps) && match r {
            Some(r) => steps.len() > 0 && gives(e.now(), runs.last(), steps.last(), r, y),
            None => steps.len() == 0 && y == e.start,
        };
    let more = steps.push(a);
    assert(next.subrange(0, n) =~= runs.subrange(0, n));
    assert forall|k: int| 0 < k < more.len() implies #[trigger] follows(
        f.at(n + k),
        next[n + k - 1],
        more[k - 1],
        next[n + k].guest,
        more[k],
    ) by {
        if k < steps.len() {
            assert(follows(
                e.at(n + k),
                runs[n + k - 1],
                steps[k - 1],
                runs[n + k].guest,
                steps[k],
            ));
        } else {
            assert(gives(e.now(), runs.last(), steps.last(), r->0, y));
        }
    }
    assert forall|k: int| 0 <= k < more.len() implies #[trigger] finds_debugctl(
        next[n + k],
        more[k],
    ) by {
        if k < steps.len() {
            assert(finds_debugctl(runs[n + k], steps[k]));
        }
    }
    assert(f.linked(more));
}

/// The exit of the `enter`'s last run, which block `b` holds, and which the exit pipeline routed as
/// `r`, leaving guest `y` (`routes`): the `enter` goes on from there, ends with it, or gives up on
/// it.
pub proof fn lemma_routes(e: Chain, a: Option<Armed>, b: Block, r: Route, y: Guest)
    requires
        e.went_in(a),
        holds_exit(e.on, e.runs.last(), b),
        keeps_debugctl(e.runs.last(), a, b.guest()),
        routes(e.now(), b, a, r, y),
    ensures
        r is Again || r is Step ==> e.awaits(Some(r), y),
        r matches Route::Report(info) ==> e.closes(y, info, End::Routed, true),
        forall|end: End| put_back(end) ==> #[trigger] e.stops(e.runs.last().guest, a, end),
{
    reveal(Chain::awaits);
    reveal(Chain::went_in);
    reveal(Chain::stops);
    reveal(Chain::closes);
    if r is Again || r is Step {
        assert(gives(e.now(), e.runs.last(), a, r, y));
    }
}

/// An `enter` that ends as `end`, with `info`, at an entry of guest `t` (`stops`), or whose gate
/// held it back before anything ran, leaves guest `g`.
pub proof fn lemma_closes(e: Chain, t: Guest, a: Option<Armed>, info: ExitInfo, end: End, g: Guest)
    requires
        if info.exit is Gated {
            &&& e.runs == e.before
            &&& g == (Guest { injection: None, ..e.start })
            &&& hands_back(info, e.start.injection)
        } else {
            e.stops(t, a, end) && g == called_off(t, a) && hands_back(info, t.injection)
        },
    ensures
        e.closes(g, info, end, false),
{
    reveal(Chain::closes);
}

} // verus!
