// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a dispatch's run did with its VP, for the proofs (T7, #3034): from the record that the
//! dispatch's checks left (`super::Seen::start`) to the one that the dispatch hands back.
//!
//! In between are `child::run`'s own steps (`child::steps::Steps`). Before them, the dispatch makes
//! the VP's control block current, and the host switches in the state that hv switches in software
//! (`loaded`). After them, the host switches it back, and hv checks the XSAVE area that this saved,
//! which ends the run as a shutdown if no CPU would load it (`saved`, `Ran::ok`). What the host loads
//! are the VP's registers, and what it saves is what the VP left there (`switch::held`, T6).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use hv_hwspec::regs::Reg as HwReg;
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::Activity;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;
use hv_virt::held::Held;
#[cfg(verus_keep_ghost)]
use hv_virt::processor::Processor;

use crate::child::Stop;
#[cfg(verus_keep_ghost)]
use crate::child::calls::Call;
#[cfg(verus_keep_ghost)]
use crate::child::runs::ran_own;
use crate::child::steps::Steps;
#[cfg(verus_keep_ghost)]
use crate::child::steps::{Phase, Point};
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::switch::IA32_XSS;
#[cfg(verus_keep_ghost)]
use crate::switch::held::{Switched, due, stands, switched_in};
#[cfg(verus_keep_ghost)]
use crate::switch::proofs::lemma_switched_msrs;
#[cfg(verus_keep_ghost)]
use crate::switch::spec::{header_ok, software_switched};
#[cfg(verus_keep_ghost)]
use crate::vps::regs::spec::area;

verus! {

/// A dispatch's run of its VP: the run's steps (`steps`), the record where they end (`end`), the
/// PIC's vector that they leave in the run page (`pic`), and their stop (`stop`); the record as the
/// host then saved it (`shown`, `super::show_record`), and whether hv lost its XSAVE area (`lost`,
/// `super::settle_area`); the record that the dispatch hands back (`left`); and what the CPU held in the
/// registers that hv switches itself as the run began (`had`), and as it ended (`has`).
pub struct Ran<B> {
    pub steps: Steps<B>,
    pub end: Record<B>,
    pub pic: Option<u8>,
    pub stop: Stop,
    pub shown: Record<B>,
    pub lost: bool,
    pub left: Record<B>,
    pub had: Held,
    pub has: Held,
}

impl<B: ControlBlock> Ran<B> {
    /// The run started from record `start`, and the dispatch reports it as `stop`: the run's own, or a
    /// shutdown if hv lost the area, unless hv's fatal path takes the run's. Opaque, as `loaded` and
    /// `saved` are, so that the dispatch only hands it on.
    #[verifier::opaque]
    pub open spec fn ok(self, start: Record<B>, stop: Stop) -> bool {
        &&& loaded(start, self.steps.first().rec)
        &&& self.steps.first().phase is Out
        &&& self.steps.ends(self.end, self.pic, Phase::Out, Some(self.stop))
        &&& saved(self.end, self.shown, self.left, self.lost)
        &&& stop == reported(self.stop, self.lost)
        &&& switched_in(start, self.steps.first().rec, self.had)
        &&& stands(self.shown, self.has)
    }

    /// It's a dispatch's run from record `start`, with the PIC's vector `pic` in the run page, which
    /// the dispatch reports as `stop` (`ok`), and which left the vector `untaken` and the record `left`.
    pub open spec fn of(
        self,
        start: Record<B>,
        pic: Option<u8>,
        stop: Stop,
        untaken: Option<u8>,
        left: Record<B>,
    ) -> bool {
        &&& self.ok(start, stop)
        &&& self.steps.first().left == pic
        &&& self.pic == untaken
        &&& self.left == left
    }

    /// The run `steps` of a dispatch, from record `start`, which it loaded as `first`, with the PIC's
    /// vector `pic` in the run page, to record `end` and vector `untaken`, for `stop`, after which the
    /// host saves the VP as `shown`, and the dispatch hands it back as `left`, having `lost` its area or
    /// not. The CPU held `had` as the run began, and `has` as it ended.
    pub(crate) proof fn new(
        steps: Steps<B>,
        start: Record<B>,
        first: Record<B>,
        pic: Option<u8>,
        end: Record<B>,
        untaken: Option<u8>,
        stop: Stop,
        shown: Record<B>,
        lost: bool,
        left: Record<B>,
        had: Held,
        has: Held,
    ) -> (r: Self)
        requires
            steps.first() == (Point { rec: first, left: pic, phase: Phase::Out }),
            steps.ends(end, untaken, Phase::Out, Some(stop)),
            loaded(start, first),
            saved(end, shown, left, lost),
            switched_in(start, first, had),
            stands(shown, has),
        ensures
            r.of(start, pic, reported(stop, lost), untaken, left),
            r.steps == steps && r.end == end && r.stop == stop,
            r.had == had && r.has == has,
    {
        reveal(Ran::ok);
        Ran { steps, end, pic: untaken, stop, shown, lost, left, had, has }
    }
}

/// The calls that a dispatch has to make of its host for its run `ran`: the ones that the run's steps
/// ask for (`Steps::calls`), and none if the VP didn't run.
pub open spec fn calls<B: ControlBlock>(ran: Option<Ran<B>>) -> Seq<Call> {
    match ran {
        Some(n) => n.steps.calls(),
        None => Seq::empty(),
    }
}

/// The runs of guests that a CPU `on` made in a dispatch, which had made `start` before and has made `runs`
/// since, are the ones of the entries of its run `ran`, in their order, and in each the VP ran on its own
/// registers (`child::runs`, T6). If the VP didn't run, the CPU made none. It says nothing of a run that a
/// machine check ended, which stops hv. What the CPU held as the run began and as it ended is `ran`'s.
#[verifier::opaque]
pub open spec fn on_own<P: Processor>(
    on: P::On,
    start: Seq<P::Run>,
    runs: Seq<P::Run>,
    ran: Option<Ran<P::Block>>,
) -> bool {
    match ran {
        Some(n) => n.stop is MachineCheck || ran_own::<P>(
            on,
            (start, Switched::of(n.had, n.steps.first().rec)),
            (runs, Switched::of(n.has, n.end)),
            n.steps.entries(),
        ),
        None => runs == start,
    }
}

/// A dispatch in which the CPU made no run, and which has none, is as `on_own` says.
pub(crate) proof fn lemma_not_run<P: Processor>(on: P::On, runs: Seq<P::Run>)
    ensures
        on_own::<P>(on, runs, runs, None),
{
    reveal(on_own);
}

/// The stop that a dispatch reports for a run that stopped for `stop`, whose area hv `lost`.
pub open spec fn reported(stop: Stop, lost: bool) -> Stop {
    if lost && !(stop is MachineCheck || stop is Reset) {
        Stop::Shutdown
    } else {
        stop
    }
}

/// Record `b` is `a` once the VP's control block is current on the dispatch's CPU
/// (`Processor::load`), and the host switched in the state that hv switches in software
/// (`Host::enter`): of what the record holds, only the block's own SYSCALL MSRs may change.
#[verifier::opaque]
pub open spec fn loaded<B: ControlBlock>(a: Record<B>, b: Record<B>) -> bool {
    &&& b == Record { block: b.block, ..a }
    &&& b.block.guest() == Guest { syscall: b.block.guest().syscall, ..a.block.guest() }
}

/// Record `b` is `a`, where a run ended, as the dispatch hands it back. `shown` is `a` as the host saved
/// it: with the state that hv switches in software (`Host::leave`), and, for a stage B VP, the CR8 that
/// its APIC side gives (`Host::shown`). `b` keeps all of that, and names the CPU that the VP ran on. hv
/// `lost` the area that the host saved exactly where XRSTORS wouldn't take it (`header_ok`): then `b` has
/// another one, and the VP is shut down.
#[verifier::opaque]
pub open spec fn saved<B: ControlBlock>(
    a: Record<B>,
    shown: Record<B>,
    b: Record<B>,
    lost: bool,
) -> bool {
    &&& shown == Record { cr8: shown.cr8, msrs: shown.msrs, xsave_perm: shown.xsave_perm, ..a }
    &&& !a.apic ==> shown.cr8 == a.cr8
    &&& lost == !header_ok(shown.limits.features, area(shown))
    &&& b == Record { block: b.block, xsave_perm: b.xsave_perm, last_cpu: b.last_cpu, ..shown }
    &&& !lost ==> b.xsave_perm == shown.xsave_perm
    &&& b.block.guest() == if lost {
        Guest { activity: Activity::Shutdown, ..a.block.guest() }
    } else {
        a.block.guest()
    }
}

/// Record `b` is `a` once loaded (`loaded`), if only its control block changed, and of that one's
/// guest only the SYSCALL MSRs.
pub(crate) proof fn lemma_loaded<B: ControlBlock>(a: Record<B>, b: Record<B>)
    requires
        b == (Record { block: b.block, ..a }),
        b.block.guest() == (Guest { syscall: b.block.guest().syscall, ..a.block.guest() }),
    ensures
        loaded(a, b),
{
    reveal(loaded);
}

/// Once the host switched the VP in, from record `a`, which it left as `b` (`switched_in`), the CPU
/// holds the XCR0 and the IA32_XSS that the record has.
pub(crate) proof fn lemma_current<B: ControlBlock>(a: Record<B>, b: Record<B>, held: Held)
    requires
        loaded(a, b),
        switched_in(a, b, held),
    ensures
        Switched::of(held, b).current(),
{
    reveal(loaded);
    let xss = HwReg::Msr(IA32_XSS);
    lemma_switched_msrs();
    assert(software_switched::<B>(xss));
    assert(held.at(HwReg::Xcr0) == due(a, HwReg::Xcr0) && held.at(xss) == due(a, xss));
}

/// The record that a run's end saved (`saved`) may name another CPU.
pub(crate) proof fn lemma_saved_cpu<B: ControlBlock>(
    a: Record<B>,
    shown: Record<B>,
    b: Record<B>,
    c: Record<B>,
    lost: bool,
)
    requires
        saved(a, shown, b, lost),
        c == (Record { last_cpu: c.last_cpu, ..b }),
    ensures
        saved(a, shown, c, lost),
{
    reveal(saved);
}

/// What the end of a run saved from record `f` (`saved`), shown with `a`'s control block, it saved
/// from `a`, where `f` is `a` loaded (`loaded`) with `a`'s guest: a VP that sleeps, which never
/// entered, is handed back with a record saved from the one that the dispatch held.
pub(crate) proof fn lemma_saved_loaded<B: ControlBlock>(
    a: Record<B>,
    f: Record<B>,
    shown: Record<B>,
    b: Record<B>,
    lost: bool,
)
    requires
        loaded(a, f),
        f.block.guest() == a.block.guest(),
        saved(f, shown, b, lost),
    ensures
        saved(a, Record { block: a.block, ..shown }, b, lost),
{
    reveal(saved);
    reveal(loaded);
}

} // verus!
