// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-virt's `Processor::enter` for SVM (`Runner::run`; docs/architecture/svm-control-blocks.md,
//! "Entry and exit"; svm-events-and-paging.md, "Events without virtual NMIs"): the guest runs,
//! through as many VMRUNs as it takes (`Runner::enter_once`), until an exit that the interface sees.
//!
//! Before each VMRUN but the first, hv's wiring takes the work that it must do before the guest
//! runs again (`Reentry`), and gives the check of the processor's tables that the VMRUN uses up. The
//! NMI window that the plan asks for is reported without a run where
//! it's open, opened by a step over the instruction in an interrupt shadow, or by a kick of the
//! processor itself where an event other than an NMI is planned. After each exit, the exit pipeline
//! routes it (`Block::route`), with the bytes at the guest's RIP where it asks for them, fetched
//! through hv's wiring (`fetch::fetch`). The run ends:
//! - with an exit that the block allows, once the block passes the entry checks again, and a
//!   child's IA32_DEBUGCTL has gained no bit and the child is active, or has the activity that it
//!   had;
//! - with the gate's hold before anything ran (`Exit::Gated`), or as hv's NMI (`Exit::Nmi`, reason
//!   0) where the gate or the wiring held back a VMRUN after the guest ran: hv's work comes first;
//! - with a triple fault or an unsupported exit, with the block put back as it was before its last
//!   VMRUN, but for its ASID, which it gives up, where the run left nothing to keep, or the routing
//!   or a check refused what it left.
//!
//! The run checks the block before each VMRUN as the interface asks of an entry, and puts it back
//! where it fails. Wherever the run doesn't enter the guest again, the injection that it planned is
//! reported as interrupted, for hv to deliver again, with NMIs unblocked where it's an NMI, whose
//! handler doesn't run yet. A check that fails after the backend's own changes to a valid block,
//! which change nothing that VMRUN's checks read, stops the processor (`cpu::stall`).

use hv_guest::fetch::{Fetched, MAX_INSTRUCTION_LEN};
#[cfg(verus_only)]
use hv_hwspec::svm::exit::save_defined;
use hv_hwspec::svm::exit::{VMEXIT_EXCP0, VMEXIT_SHUTDOWN};
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::block::spec::IA32_XSS;
#[cfg(verus_only)]
use hv_virt::caps::Caps;
#[cfg(verus_only)]
use hv_virt::event::spec::len_fits;
use hv_virt::event::{Injection, cut_len};
#[cfg(verus_only)]
use hv_virt::exit::proofs::lemma_report;
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::flush::{Loan, Refreshed};
#[cfg(verus_only)]
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Activity, Reg};
use hv_virt::held::Held;
#[cfg(verus_only)]
use hv_virt::held::keeps;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_only)]
use super::chain::{
    At, Chain, called_off, lemma_begins, lemma_closes, lemma_routes, lemma_stops, routes, tells,
};
#[cfg(verus_only)]
use super::proofs::{
    lemma_enterable, lemma_holding, lemma_in_chain, lemma_logged, lemma_looping, lemma_recorded,
};
use super::refused::Refusal;
#[cfg(verus_only)]
use super::spec::{
    at_entry, broke, carries, child_kept, ends, enters, exited_from, gave_up, goes_in, holding,
    holds_exit, looping, ran_on, reads_last, reentered, run_left, same_runner, shadow_stepped,
};
use super::{Ran, Reentry, Runner};
use crate::block::Block;
#[cfg(verus_only)]
use crate::block::events::spec::{own_debug, window_at_entry};
use crate::block::events::{OwnDebug, Window};
use crate::block::exit::Route;
#[cfg(verus_only)]
use crate::block::exit::proofs::{lemma_ran_allows, lemma_ran_trans};
#[cfg(verus_only)]
use crate::block::exit::spec::{holds_nmi, needs_bytes, nmi_owed, page_fault, source};
#[cfg(verus_only)]
use crate::block::exit::{End, Routed};
use crate::block::run::Snapshot;
#[cfg(verus_only)]
use crate::block::run::regs::proofs::{
    lemma_adjusted, lemma_after, lemma_carried, lemma_ended, lemma_passes_none, lemma_passes_on,
    lemma_routed, lemma_same_regs, lemma_started,
};
#[cfg(verus_only)]
use crate::block::run::regs::{adjusts, followed, keeps_debugctl, passes, ran_last};
#[cfg(verus_only)]
use crate::block::run::spec::{holds, intr_exits, owned_kept};
use crate::cpu::{Vmrun, stall};
use crate::exits::decode::debug_conditions;
use crate::fetch::{self, Port};
use crate::step::{self, Armed};

verus! {

/// The reason of the unsupported exit for a block that fails the entry checks once its pending
/// debug exception has been taken (`Runner::take_debug`), which can't happen: taking it changes
/// only DR6's low bits, the pending debug exceptions, and the planned event, and the checks accept
/// a #DB's injection whatever else the block holds. It's VMEXIT_INVALID's, as for an entry that
/// VMRUN's checks refuse.
const DEBUG_UNCHECKED: u32 = u32::MAX;

/// What the run checks at its end of a child's guest against its start (`spec::child_kept`).
struct Start {
    child: bool,
    debugctl: u64,
    activity: Activity,
}

impl Start {
    /// What `block` holds at the run's start.
    fn of(block: &Block) -> (s: Start)
        ensures
            s.child == block.placement().child,
            s.debugctl == block.guest().reg(Reg::DebugCtl),
            s.activity == block.guest().activity,
    {
        proof {
            hv_virt::guest::proofs::lemma_regs(Reg::DebugCtl);
        }
        Start {
            child: block.child(),
            debugctl: block.reg(Reg::DebugCtl),
            activity: block.activity(),
        }
    }

    /// Whether `block` keeps what the interface promises of a child's run since the start.
    fn kept(&self, block: &Block) -> (ok: bool)
        ensures
            ok == child_kept(self.child, self.debugctl, self.activity, block.guest()),
    {
        proof {
            hv_virt::guest::proofs::lemma_regs(Reg::DebugCtl);
        }
        let active_or_same =
            matches!(
            (self.activity, block.activity()),
            (_, Activity::Active)
                | (Activity::Halted, Activity::Halted)
                | (Activity::WaitForSipi, Activity::WaitForSipi)
                | (Activity::Shutdown, Activity::Shutdown)
        );
        !self.child || (block.reg(Reg::DebugCtl) & !self.debugctl == 0 && active_or_same)
    }
}

/// What the run does after an exit that its last VMRUN took (`Runner::after_exit`).
enum Next {
    /// It ends with this exit.
    Done(ExitInfo),
    /// It enters the guest again, with step `armed`, and with the processor's kick of itself
    /// allowed where `may_kick`.
    Again { armed: Option<Armed>, may_kick: bool },
}

/// What `Runner::route_exit` leaves of block `b` with route `r`, from the run's start `b0`: every
/// route but `PutBack` leaves the view as runs from `b0` could (hv-virt's `ran`), but for the plan's
/// next injection, and a report is of a well-formed exit that `b0` allows, which hv-spec's exit
/// report can give (`ExitInfo::reportable`) and `b` keeps (`ControlBlock::exit_report`), and which
/// describes it (`Exit::described`), as `exit::spec::routed` says of the exit's own view.
spec fn routed_from(b0: Block, b: Block, r: Route) -> bool {
    &&& !(r is PutBack) ==> ran(b0.guest(), Guest { injection: None, ..b.guest() })
    &&& r matches Route::Report(info) ==> {
        &&& info.wf()
        &&& info.reportable()
        &&& info.reports(b.exit_report())
        &&& info.exit.described(b.exit_report())
        &&& b0.guest().allows_exit(info.exit)
        &&& b.guest().cr_exit_ok(info.exit)
        &&& b.guest().injection is None
        &&& info.interrupted == Some(Injection::Nmi) ==> !b.guest().nmi_blocked
    }
    &&& r is Step ==> b.guest().injection is None
}

impl<H: Port + Reentry> Runner<H> {
    /// The bytes at the guest's RIP if `asked`, as the exit pipeline asks for them
    /// (`Block::needs_bytes`), as the guest's own fetch could read them through hv's wiring, and
    /// none otherwise (`At::decodes`).
    fn bytes(&self, block: &Block, asked: bool) -> (f: Fetched)
        requires
            asked == needs_bytes(*block),
        ensures
            f.len <= MAX_INSTRUCTION_LEN,
            self.at().decodes(*block, f.bytes@.subrange(0, f.len as int)),
    {
        proof {
            reveal(At::decodes);
        }
        if asked {
            fetch::fetch(block, &self.wiring, self.paging.features(), &self.cpu)
        } else {
            Fetched { bytes: [0u8;MAX_INSTRUCTION_LEN], len: 0 }
        }
    }

    /// Arms a step over the instruction in the guest's interrupt shadow, for its NMI window, where a
    /// step may run it (`step::arm`), with the bytes at RIP fetched through hv's wiring.
    fn shadow_step(&self, block: &mut Block) -> (a: Option<Armed>)
        requires
            window_at_entry(old(block).guest()) is Shadow,
            self.spec_valid(old(block)),
        ensures
            final(block).guest().injection is None,
            ran(old(block).guest(), final(block).guest()),
            adjusts(old(block).guest(), final(block).guest()),
            self.spec_valid(final(block)),
            final(block).placement() == old(block).placement(),
            old(block).canonical() ==> final(block).canonical(),
            forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
            final(block).guest().reg(Reg::DebugCtl) == old(block).guest().reg(Reg::DebugCtl),
            final(block).guest().activity == old(block).guest().activity,
            final(block).guest().nmi_blocked == old(block).guest().nmi_blocked,
            final(block).spec_routed() == old(block).spec_routed(),
            match a {
                Some(s) => shadow_stepped(self.at(), old(block).guest(), final(block).guest(), s),
                None => final(block).guest() == old(block).guest(),
            },
    {
        let f = fetch::fetch(block, &self.wiring, self.paging.features(), &self.cpu);
        let a = step::arm(block, slice_subrange(&f.bytes, 0, f.len), false);
        proof {
            let g = old(block).guest();
            lemma_adjusted(g, arbitrary(), *block, 0);
            lemma_same_regs(g, g);
            assert(self.at().fetched(g, f.bytes@.subrange(0, f.len as int)));
        }
        // A step changes the guest's TF and DR6.BS, which VMRUN's checks don't read.
        if !self.passes(block) {
            stall();
        }
        a
    }

    /// Takes the planned injection out of `block`'s plan and returns it, calling off the step, which
    /// `armed` the block for an entry that didn't happen, if any, and with NMIs unblocked where it's
    /// an NMI: what a run that ends without that entry does (`held`). It's a function of its own, so
    /// that `held`'s query doesn't carry the registers that these write.
    fn call_off(block: &mut Block, armed: Option<Armed>) -> (i: Option<Injection>)
        ensures
            i == old(block).guest().injection,
            final(block).guest() == called_off(old(block).guest(), armed),
            adjusts(old(block).guest(), final(block).guest()),
            ran(Guest { injection: None, ..old(block).guest() }, final(block).guest()),
            final(block).guest().reg(Reg::DebugCtl) == old(block).guest().reg(Reg::DebugCtl),
            final(block).guest().activity == old(block).guest().activity,
            final(block).guest().nmi_blocked == (old(block).guest().nmi_blocked && i != Some(
                Injection::Nmi,
            )),
            final(block).placement() == old(block).placement(),
            old(block).canonical() ==> final(block).canonical(),
            forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
            final(block).spec_routed() == old(block).spec_routed(),
    {
        let i = block.take_injection();
        let ghost g1 = block.guest();
        if let Some(a) = armed {
            step::disarm(block, a);
        }
        let ghost g2 = block.guest();
        if let Some(Injection::Nmi) = i {
            block.unblock_nmis();
        }
        proof {
            super::proofs::lemma_held(old(block).guest(), g1, g2, block.guest(), armed);
        }
        i
    }

    /// Ends the run with `exit`, hv's NMI, a triple fault, or an unsupported exit, with code `code`,
    /// where nothing since the block's last entry, which `armed` stepped or not, is to be kept:
    /// calls the step off, and reports the planned injection as interrupted, with NMIs unblocked
    /// where it's an NMI.
    fn held(
        &self,
        block: &mut Block,
        armed: Option<Armed>,
        exit: Exit,
        code: u64,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            holding(r0, *self, b0, *old(block)),
            exit is Nmi || exit is TripleFault || exit is Unsupported,
            exit is Nmi ==> code == 0 && reentered(*old(block)) && old(
                block,
            ).spec_routed().end is Held,
            !(exit is Nmi) ==> gave_up(
                *old(block),
                ExitInfo { exit, insn_len: 0, interrupted: None, reason: code as u32 },
            ),
            ends(r0, *self, b0, *old(block), exit, false),
            Chain::of(r0, *self, b0).stops(old(block).guest(), armed, old(block).spec_routed().end),
        ensures
            ran_on(r0, *self, b0, *final(block), info),
    {
        let i = Self::call_off(block, armed);
        proof {
            let (g, h) = (old(block).guest(), block.guest());
            lemma_ran_trans(b0.guest(), Guest { injection: None, ..g }, h);
            lemma_ended(self.on(), r0.spec_runs(), self.spec_runs(), b0.guest(), g, h, exit, false);
        }
        block.set_launched();
        let info = ExitInfo { exit, insn_len: cut_len(i), interrupted: i, reason: code as u32 };
        proof {
            lemma_report(info);
            let (t, end) = (old(block).guest(), block.spec_routed().end);
            lemma_closes(Chain::of(r0, *self, b0), t, armed, info, end, block.guest());
        }
        block.set_exit_report(Ghost(info.report()));
        // The block was valid, and the step and the plan change nothing that VMRUN's checks read
        // but the injection, which an EVENTINJ of 0 leaves out of them.
        if !self.passes(block) {
            stall();
        }
        proof {
            super::proofs::lemma_valid_controls(self, *block);
            super::proofs::lemma_valid_controls(&r0, b0);
        }
        info
    }

    /// Ends the run with the gate's hold before anything ran (`Exit::Gated`), where the run
    /// recorded it (`End::Held`) and the guest hasn't run (`!reentered`): puts back the block as
    /// `first` holds it, from the run's start, and reports the planned injection as interrupted.
    fn not_run(
        &self,
        block: &mut Block,
        first: &Snapshot,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            holding(r0, *self, b0, *old(block)),
            holds(*first, b0),
            old(block).spec_routed().end is Held,
            !reentered(*old(block)),
            self.spec_runs() == r0.spec_runs(),
        ensures
            ran_on(r0, *self, b0, *final(block), info),
    {
        block.put_back(first, Ghost(b0));
        proof {
            crate::block::run::proofs::lemma_alike(*block, b0);
        }
        let i = block.take_injection();
        let info = ExitInfo { exit: Exit::Gated, insn_len: cut_len(i), interrupted: i, reason: 0 };
        proof {
            lemma_report(info);
            let (on, runs, g0) = (self.on(), self.spec_runs(), b0.guest());
            lemma_started(on, runs, g0);
            lemma_same_regs(g0, block.guest());
            lemma_carried(on, runs, runs, g0, g0, block.guest());
            let end = block.spec_routed().end;
            lemma_closes(Chain::of(r0, *self, b0), g0, None, info, end, block.guest());
        }
        block.set_exit_report(Ghost(info.report()));
        // The block was valid, and the injection is the only change.
        if !self.passes(block) {
            stall();
        }
        proof {
            super::proofs::lemma_valid_controls(self, *block);
            super::proofs::lemma_valid_controls(&r0, b0);
            let d = b0.guest().reg(Reg::DebugCtl);
            assert(d & !d == 0) by (bit_vector);
        }
        info
    }

    /// Records why the run gives up on the exit with code `code` that the exit pipeline routed
    /// last, `why`, which it does only with its evidence (`spec::gave_up`): the route put the exit
    /// back, the block that it left fails the entry checks, a child's guest didn't keep what the
    /// interface promises, or the route reported an exit that didn't enter. Then puts back the
    /// block as snapshot `s` holds it, `taken`, from before its last VMRUN, which `armed`
    /// stepped or not, with a fresh ASID for its next entry (`Block::give_up_asid`), and ends the
    /// run with an unsupported exit with code `code`.
    #[allow(clippy::too_many_arguments, reason = "the snapshot, the step, the code, and ghosts")]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    fn give_up(
        &self,
        block: &mut Block,
        s: &Snapshot,
        Ghost(taken): Ghost<Block>,
        armed: Option<Armed>,
        code: u64,
        why: Refusal,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            old(block).spec_routed().end is Routed,
            old(block).spec_routed().code == code,
            reads_last(r0, *self, old(block).spec_routed()),
            why is Route ==> old(block).spec_routed().route is PutBack,
            why is Checks ==> !self.spec_valid(old(block)),
            why is Kept ==> !child_kept(
                b0.placement().child,
                b0.guest().reg(Reg::DebugCtl),
                b0.guest().activity,
                old(block).guest(),
            ),
            why is NotEntered ==> (old(block).spec_routed().route matches Route::Report(i)
                && !i.exit.entered()),
            !(why is Reported),
            same_runner(r0, *self),
            r0.spec_valid(&b0),
            b0.guest().intercepts.nmi,
            holds(*s, taken),
            old(block).placement() == taken.placement(),
            taken.placement() == b0.placement(),
            ran(b0.guest(), Guest { injection: None, ..taken.guest() }),
            b0.canonical() ==> taken.canonical() && old(block).canonical(),
            forall|c: Caps| #[trigger] taken.filter_ok(c) == b0.filter_ok(c),
            child_kept(
                b0.placement().child,
                b0.guest().reg(Reg::DebugCtl),
                b0.guest().activity,
                taken.guest(),
            ),
            len_fits(b0.guest().injection) ==> len_fits(taken.guest().injection),
            nmi_owed(b0.guest()) ==> nmi_owed(taken.guest()) || self.spec_iret(),
            exists|x: Option<Guest>| #[trigger]
                ran_last(self.on(), r0.spec_runs(), self.spec_runs(), b0.guest(), taken.guest(), x),
            Chain::of(r0, *self, b0).stops(taken.guest(), armed, End::Refused(why)),
        ensures
            ran_on(r0, *self, b0, *final(block), info),
    {
        block.set_end(Ghost(End::Refused(why)));
        // The run may have cached translations, under the ASID that it used, of state that the
        // put-back discards, such as a CR3 that the guest loaded: the block's next entry takes a
        // fresh ASID, which holds none of them. The put-back leaves it given up.
        block.give_up_asid();
        block.put_back(s, Ghost(taken));
        proof {
            crate::block::run::proofs::lemma_alike(*block, taken);
            let (on, before, runs) = (self.on(), r0.spec_runs(), self.spec_runs());
            let (g0, t) = (b0.guest(), taken.guest());
            let x = choose|x: Option<Guest>| #[trigger] ran_last(on, before, runs, g0, t, x);
            reveal(ran_last);
            lemma_same_regs(t, t);
            lemma_after(on, before, runs, g0, t, x, t);
        }
        self.held(
            block,
            armed,
            Exit::Unsupported { reason: code as u32 },
            code,
            Ghost(r0),
            Ghost(b0),
        )
    }

    /// Routes an exit that the run's last VMRUN took (`Ran::Exited`) from block `taken` through the
    /// exit pipeline (`Block::route`), with the bytes at RIP where it asks for them, and returns the
    /// route with the exit's code, those bytes, and whether it asked for them.
    #[verifier::spinoff_prover]
    fn route_exit(
        &self,
        block: &mut Block,
        armed: Option<Armed>,
        Ghost(taken): Ghost<Block>,
        Ghost(b0): Ghost<Block>,
    ) -> (rc: (Route, u64, Fetched, bool))
        requires
            ran(b0.guest(), Guest { injection: None, ..taken.guest() }),
            save_defined(old(block).page().control.exit_code),
            old(block).guest() == (Guest {
                regs: old(block).guest().regs,
                syscall: old(block).guest().syscall,
                spec_ctrl: old(block).guest().spec_ctrl,
                ..taken.guest()
            }),
            owned_kept(old(block).guest(), taken.guest()),
        ensures
            routed_from(b0, *final(block), rc.0),
            !(rc.0 is PutBack) ==> followed(
                page_fault(*old(block)),
                old(block).guest(),
                final(block).guest(),
            ),
            rc.0 is Report ==> adjusts(old(block).guest(), final(block).guest()),
            routes(self.at(), *old(block), armed, rc.0, final(block).guest()),
            len_fits(taken.guest().injection) ==> {
                &&& rc.0 matches Route::Report(info) ==> len_fits(info.interrupted)
                &&& rc.0 is Again ==> len_fits(final(block).guest().injection)
            },
            !(armed matches Some(a) && a.iret) ==> holds_nmi(
                nmi_owed(taken.guest()),
                *final(block),
                rc.0,
            ),
            final(block).spec_routed().route == rc.0,
            final(block).spec_routed().guest == final(block).guest(),
            final(block).spec_routed().end is Routed,
            final(block).spec_routed().code == rc.1,
            rc.1 == old(block).page().control.exit_code,
            final(block).spec_routed().info1 == old(block).page().control.exit_info1,
            final(block).spec_routed().info2 == old(block).page().control.exit_info2,
            final(block).spec_routed().control == old(block).page()@.control,
            rc.0 matches Route::Report(info) ==> source(final(block).spec_routed(), info),
            final(block).placement() == old(block).placement(),
            old(block).canonical() ==> final(block).canonical(),
            forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
    {
        let ghost ex = block.guest();
        proof {
            super::proofs::lemma_ran_regs(taken.guest(), ex);
            lemma_ran_trans(
                b0.guest(),
                Guest { injection: None, ..taken.guest() },
                Guest { injection: None, ..ex },
            );
            lemma_ran_allows(b0.guest(), Guest { injection: None, ..ex });
        }
        let code = block.exit_code();
        let asked = block.needs_bytes();
        let f = self.bytes(block, asked);
        let (caps, bytes) = (self.cpu.caps().svm(), slice_subrange(&f.bytes, 0, f.len));
        let ghost from = *block;
        let route = block.route(caps, armed, bytes);
        proof {
            lemma_routed(from, armed, bytes@, *caps, route, block.guest());
            if !(route is PutBack) {
                assert(ran(
                    Guest { injection: None, ..ex },
                    Guest { injection: None, ..block.guest() },
                ));
                lemma_ran_trans(
                    b0.guest(),
                    Guest { injection: None, ..ex },
                    Guest { injection: None, ..block.guest() },
                );
            }
            if let Route::Report(info) = route {
                reveal(tells);
                assert(Guest { injection: None, ..ex }.allows_exit(info.exit));
            }
        }
        (route, code, f, asked)
    }

    /// After an exit that the run's last VMRUN took (`Ran::Exited`) from block `taken`, which
    /// snapshot `s` holds, and whose record is `ran`: routes it through the exit pipeline
    /// (`Block::route`), with the bytes at RIP where it asks for them. Once the block passes the
    /// entry checks, and a child's guest keeps what the interface promises since `start`, the run
    /// ends with a report of an exit that entered the guest, or enters again on `Again` and `Step`.
    /// Otherwise hv's wiring hears why (`Reentry::refused`), and the run puts back the snapshot and
    /// ends with an unsupported exit. The wiring hears of a reported exit that's unsupported too.
    #[allow(clippy::too_many_arguments, reason = "the snapshot, the step, the start, and ghosts")]
    #[verifier::spinoff_prover]
    fn after_exit(
        &self,
        block: &mut Block,
        armed: Option<Armed>,
        start: &Start,
        s: &Snapshot,
        Ghost(taken): Ghost<Block>,
        Ghost(ran): Ghost<Vmrun>,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (n: Next)
        requires
            looping(r0, *self, b0, taken, armed),
            // By its own record, the processor's last VMRUN had this guest and step, and it's that
            // VMRUN's exit that the block holds (#3027).
            exited_from(*self, ran, taken, armed is Some, *old(block)),
            child_kept(start.child, start.debugctl, start.activity, taken.guest()),
            start.child == b0.placement().child,
            start.debugctl == b0.guest().reg(Reg::DebugCtl),
            start.activity == b0.guest().activity,
            holds(*s, taken),
            run_left(taken, *old(block)),
            armed matches Some(a) && a.iret ==> self.spec_iret(),
            ran_last(
                self.on(),
                r0.spec_runs(),
                self.spec_runs(),
                b0.guest(),
                taken.guest(),
                Some(old(block).guest()),
            ),
            // The exit is that of the last run, which hv stepped with `armed`, if at all.
            Chain::of(r0, *self, b0).went_in(armed),
            holds_exit(self.on(), self.spec_runs().last(), *old(block)),
            keeps_debugctl(self.spec_runs().last(), armed, old(block).guest()),
            self.spec_runs().last().guest == taken.guest(),
        ensures
            n matches Next::Done(info) ==> ran_on(r0, *self, b0, *final(block), info),
            n matches Next::Again { armed: a, .. } ==> {
                &&& looping(r0, *self, b0, *final(block), a)
                &&& carries(r0, *self, b0, *final(block))
                &&& child_kept(start.child, start.debugctl, start.activity, final(block).guest())
                &&& reentered(*final(block))
                &&& goes_in(self.at(), b0, *final(block), a)
            },
    {
        let rip = block.exit_rip();
        let ghost left = block.guest();
        let ghost from = *block;
        let (route, code, fetched, asked) = self.route_exit(block, armed, Ghost(taken), Ghost(b0));
        proof {
            lemma_recorded(r0, *self, ran, taken, armed is Some, *old(block), *block);
            lemma_routes(Chain::of(r0, *self, b0), armed, from, route, block.guest());
            lemma_after(
                self.on(),
                r0.spec_runs(),
                self.spec_runs(),
                b0.guest(),
                taken.guest(),
                Some(left),
                block.guest(),
            );
        }
        let (checked, kept) = (self.passes(block), start.kept(block));
        let ok = checked && kept;
        match route {
            Route::Report(info) => {
                let entered =
                    !matches!(info.exit, Exit::Gated | Exit::MachineCheck { entry: true });
                if ok && entered {
                    self.reported(block, &info, armed.is_some(), rip, asked, fetched);
                    block.set_launched();
                    proof {
                        super::proofs::lemma_valid_controls(self, *block);
                        super::proofs::lemma_valid_controls(&r0, b0);
                    }
                    return Next::Done(info);
                }
            },
            Route::Again { kick } => {
                if ok {
                    // A pending debug exception that the exit left, such as the single step that
                    // the backend owes after an instruction that it completed under TF, goes in
                    // first, before the window's choice at the next entry (`take_debug`).
                    if let Some(info) = self.take_debug(block, start, Ghost(r0), Ghost(b0)) {
                        return Next::Done(info);
                    }
                    return Next::Again { armed: None, may_kick: kick };
                }
            },
            Route::Step(a) => {
                if ok {
                    return Next::Again { armed: Some(a), may_kick: false };
                }
            },
            Route::PutBack => {},
        }
        let why = if matches!(route, Route::PutBack) {
            Refusal::Route
        } else if !checked {
            Refusal::Checks
        } else if !kept {
            Refusal::Kept
        } else {
            Refusal::NotEntered
        };
        self.wiring.refused(&block.refused(why, armed.is_some(), rip, asked, fetched));
        Next::Done(self.give_up(block, s, Ghost(taken), armed, code, why, Ghost(r0), Ghost(b0)))
    }

    /// Hands hv's wiring what the run knew of the exit that it reports, `info`, where it's
    /// unsupported (`Reentry::refused`), after an entry that stepped the guest if `stepped`, where
    /// the guest's RIP at the exit was `rip`, with the bytes `fetched` at RIP, which the run
    /// fetched if the exit pipeline asked for them, `asked`. It's a function of its own, whose
    /// branch `after_exit`'s query then leaves out.
    #[verifier::spinoff_prover]
    fn reported(
        &self,
        block: &Block,
        info: &ExitInfo,
        stepped: bool,
        rip: u64,
        asked: bool,
        fetched: Fetched,
    ) {
        if let Exit::Unsupported { .. } = info.exit {
            self.wiring.refused(&block.refused(Refusal::Reported, stepped, rip, asked, fetched));
        }
    }

    /// Takes the guest's pending debug exception before an entry that no step holds
    /// (`Block::take_debug`). Returns the run's end where the block intercepts the #DB, with its exit
    /// (`debug_exit`), or where the block fails the entry checks after the #DB is taken
    /// (`refuse_debug`), which changes only DR6, the pending debug exceptions, and the planned
    /// event, so that the run goes on otherwise with what it keeps at each entry (`spec::looping`),
    /// and with nothing pending.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    #[verifier::spinoff_prover]
    fn take_debug(
        &self,
        block: &mut Block,
        start: &Start,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (end: Option<ExitInfo>)
        requires
            looping(r0, *self, b0, *old(block), None),
            child_kept(start.child, start.debugctl, start.activity, old(block).guest()),
            start.child == b0.placement().child,
            start.debugctl == b0.guest().reg(Reg::DebugCtl),
            start.activity == b0.guest().activity,
            ({
                let t = old(block).spec_routed();
                &&& t.end is Started && t.guest == b0.guest() || t.end is Routed && t.route is Again
                &&& old(block).guest() == t.guest
            }),
            carries(r0, *self, b0, *old(block)),
        ensures
            end is None ==> carries(r0, *self, b0, *final(block)),
            end matches Some(info) ==> ran_on(r0, *self, b0, *final(block), info),
            end is None ==> looping(r0, *self, b0, *final(block), None) && child_kept(
                start.child,
                start.debugctl,
                start.activity,
                final(block).guest(),
            ),
            end is None ==> final(block).spec_routed() == old(block).spec_routed() && enters(
                b0,
                *final(block),
            ),
            end is None ==> final(block).guest().reg(Reg::PendingDebug) == 0,
    {
        let ghost g = block.guest();
        // The entry checks refuse a #DB pending in an interrupt shadow, and `spec_valid` reads them for
        // capabilities that discovery accepts, as the processor's are.
        let _ = self.cpu.caps().svm();
        let debug = block.take_debug();
        proof {
            lemma_stops(Chain::of(r0, *self, b0), b0, *block, None);
            lemma_adjusted(g, arbitrary(), *block, 0);
            lemma_carried(
                self.on(),
                r0.spec_runs(),
                self.spec_runs(),
                b0.guest(),
                g,
                block.guest(),
            );
            super::proofs::lemma_debug_taken(b0.guest(), g, block.guest());
        }
        let ok = match debug {
            OwnDebug::Nothing => true,
            _ => self.passes(block),
        };
        match debug {
            _ if !ok => Some(self.refuse_debug(block, Ghost(r0), Ghost(b0))),
            OwnDebug::Intercepted => Some(self.debug_exit(block, Ghost(r0), Ghost(b0))),
            _ => None,
        }
    }

    /// Ends the run where the block fails the entry checks once the guest's pending #DB is taken,
    /// with an unsupported exit of code 0 and reason `DEBUG_UNCHECKED`, which it records only with
    /// that evidence (`End::Debug`).
    fn refuse_debug(
        &self,
        block: &mut Block,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            same_runner(r0, *self),
            r0.spec_valid(&b0),
            b0.guest().intercepts.nmi,
            old(block).placement() == b0.placement(),
            ran(b0.guest(), Guest { injection: None, ..old(block).guest() }),
            b0.canonical() ==> old(block).canonical(),
            forall|c: Caps| #[trigger] old(block).filter_ok(c) == b0.filter_ok(c),
            child_kept(
                b0.placement().child,
                b0.guest().reg(Reg::DebugCtl),
                b0.guest().activity,
                old(block).guest(),
            ),
            len_fits(b0.guest().injection) ==> len_fits(old(block).guest().injection),
            nmi_owed(b0.guest()) ==> nmi_owed(old(block).guest()) || self.spec_iret(),
            !self.spec_valid(old(block)),
            ends(r0, *self, b0, *old(block), Exit::Unsupported { reason: DEBUG_UNCHECKED }, false),
            !(old(block).spec_routed().end is Broken),
            Chain::of(r0, *self, b0).stops(old(block).guest(), None, End::Debug),
        ensures
            ran_on(r0, *self, b0, *final(block), info),
    {
        block.set_end(Ghost(End::Debug));
        let exit = Exit::Unsupported { reason: DEBUG_UNCHECKED };
        self.held(block, None, exit, 0, Ghost(r0), Ghost(b0))
    }

    /// Ends the run with the #DB that the block's next entry would deliver, which the block
    /// intercepts (`OwnDebug::Intercepted`). VMX delivers it after its entry, and it exits at once,
    /// with the guest no further on, so hv-svm reports it without an entry, as its own #DB
    /// intercept does (`exits::decode`): its conditions, from DR6, which the #DB's detection set
    /// before the intercept, and the run counts as entered.
    fn debug_exit(
        &self,
        block: &mut Block,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            looping(r0, *self, b0, *old(block), None),
            at_entry(b0, *old(block)),
            own_debug(old(block).spec_routed().guest) is Intercepted,
            child_kept(
                b0.placement().child,
                b0.guest().reg(Reg::DebugCtl),
                b0.guest().activity,
                old(block).guest(),
            ),
            carries(r0, *self, b0, *old(block)),
        ensures
            ran_on(r0, *self, b0, *final(block), info),
    {
        proof {
            hv_virt::guest::proofs::lemma_regs(Reg::Dr6);
        }
        let payload = debug_conditions(block.reg(Reg::Dr6));
        let ghost g = block.guest();
        block.set_launched();
        let info = ExitInfo {
            exit: Exit::Exception { vector: 1, error_code: None, payload, software: false },
            insn_len: 0,
            interrupted: None,
            reason: (VMEXIT_EXCP0 + 1) as u32,
        };
        proof {
            lemma_report(info);
        }
        block.set_exit_report(Ghost(info.report()));
        proof {
            lemma_same_regs(g, g);
            lemma_carried(self.on(), r0.spec_runs(), self.spec_runs(), b0.guest(), g, g);
            assert(Guest { injection: None, ..g } == g);
            lemma_stops(Chain::of(r0, *self, b0), b0, *block, None);
            lemma_closes(Chain::of(r0, *self, b0), g, None, info, block.spec_routed().end, g);
            assert(2u32 == 1u32 << 1u8) by (bit_vector);
            super::proofs::lemma_valid_controls(self, *block);
            super::proofs::lemma_valid_controls(&r0, b0);
        }
        info
    }

    /// Enters the guest once (`Runner::enter_once`), with step `armed`, and with the processor's
    /// kick of itself where `kick`, from a block that the run keeps at each entry
    /// (`spec::looping`), and routes the exit (`after_exit`). Where the VMRUN left nothing to keep,
    /// the run ends (`unkept`). The VMRUN uses up `check`. It's a function of its own, apart from
    /// `run`'s loop, whose query took 85% of rlimit 10 with it (#2355).
    #[allow(clippy::too_many_arguments, reason = "the step, the kick, the start, and ghosts")]
    #[verifier::spinoff_prover]
    fn enter_route(
        &mut self,
        block: &mut Block,
        armed: Option<Armed>,
        kick: bool,
        again: bool,
        start: &Start,
        first: &Snapshot,
        Tracked(check): Tracked<Refreshed<'_>>,
        held: &mut Tracked<Held>,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (n: Next)
        requires
            looping(r0, *old(self), b0, *old(block), armed),
            child_kept(start.child, start.debugctl, start.activity, old(block).guest()),
            start.child == b0.placement().child,
            start.debugctl == b0.guest().reg(Reg::DebugCtl),
            start.activity == b0.guest().activity,
            holds(*first, b0),
            goes_in(old(self).at(), b0, *old(block), armed),
            again ==> reentered(*old(block)),
            !again ==> !reentered(*old(block)),
            check.root() == b0.guest().nested_root,
            b0.canonical(),
            check.cpu() == old(self).id(),
            carries(r0, *old(self), b0, *old(block)),
            !again ==> old(self).spec_runs() == r0.spec_runs(),
        ensures
            n matches Next::Done(info) ==> ran_on(r0, *final(self), b0, *final(block), info),
            n matches Next::Again { armed: a, .. } ==> {
                &&& looping(r0, *final(self), b0, *final(block), a)
                &&& carries(r0, *final(self), b0, *final(block))
                &&& child_kept(start.child, start.debugctl, start.activity, final(block).guest())
                &&& reentered(*final(block))
                &&& goes_in(final(self).at(), b0, *final(block), a)
            },
            passes(old(self).spec_runs(), final(self).spec_runs(), old(held)@, final(held)@),
            keeps(old(held)@, final(held)@, (b0.guest().filter.msr)(IA32_XSS, true)),
    {
        // Every way out of here returns what a callee promises of the run (`ran_on`, `looping`) and
        // of the next VMRUN (`goes_in`) as it is, and lemmas carry them over this one.
        hide(ran_on);
        hide(looping);
        hide(holding);
        hide(goes_in);
        hide(exited_from);
        hide(run_left);
        let ghost iret = self.iret@ || (armed matches Some(a) && a.iret);
        self.iret = Ghost(iret);
        let ghost (was, b) = (*self, *block);
        proof {
            lemma_enterable(r0, *old(self), b0, b, armed);
        }
        let (outcome, s, taken, ran) = self.enter_once(block, armed, kick, Tracked(check), held);
        proof {
            lemma_looping(r0, *old(self), *self, b0, b, taken@, armed);
            if !(outcome is Exited) {
                lemma_holding(r0, *self, b0, taken@, *block, armed);
            }
            lemma_logged(r0, was, *self, b0, b, armed, *block, outcome);
            lemma_in_chain(r0, was, *self, b0, b, *block, armed, outcome);
        }
        if let Ran::Exited = outcome {
            return self.after_exit(block, armed, start, &s, taken, ran, Ghost(r0), Ghost(b0));
        }
        Next::Done(self.unkept(block, armed, again, first, outcome, Ghost(r0), Ghost(b0)))
    }

    /// Ends the run after a VMRUN that left nothing to keep, and ended as `outcome`
    /// (`Runner::enter_once`): with the gate's hold before anything ran, which puts back `first`, at
    /// the run's first entry (not `again`), and otherwise as hv's NMI, a triple fault, or an
    /// unsupported exit (`held`).
    #[allow(clippy::too_many_arguments, reason = "the step, the entry, the outcome, and ghosts")]
    fn unkept(
        &self,
        block: &mut Block,
        armed: Option<Armed>,
        again: bool,
        first: &Snapshot,
        outcome: Ran,
        Ghost(r0): Ghost<Runner<H>>,
        Ghost(b0): Ghost<Block>,
    ) -> (info: ExitInfo)
        requires
            holding(r0, *self, b0, *old(block)),
            holds(*first, b0),
            match outcome {
                Ran::Gated => {
                    &&& old(block).spec_routed().end is Held
                    &&& again == reentered(*old(block))
                    &&& !again ==> self.spec_runs() == r0.spec_runs()
                    &&& ends(r0, *self, b0, *old(block), Exit::Nmi, false)
                },
                Ran::Broken(e) => {
                    &&& old(block).spec_routed().end matches End::Broken(c, why) && broke(c, why)
                        && (c == VMEXIT_SHUTDOWN ==> e is TripleFault) && (c != VMEXIT_SHUTDOWN
                        ==> e == Exit::Unsupported { reason: c as u32 })
                    &&& ends(r0, *self, b0, *old(block), e, false)
                },
                Ran::Exited => false,
            },
            Chain::of(r0, *self, b0).stops(old(block).guest(), armed, old(block).spec_routed().end),
        ensures
            ran_on(r0, *self, b0, *final(block), info),
    {
        match outcome {
            Ran::Broken(e) => {
                // The put-back restored the code of the exit before. The failing VMRUN's is the
                // one that `e` carries, which `held` reports in 32 bits, and a triple fault's is
                // VMEXIT_SHUTDOWN.
                let code = match e {
                    Exit::Unsupported { reason } => reason as u64,
                    _ => VMEXIT_SHUTDOWN,
                };
                self.held(block, armed, e, code, Ghost(r0), Ghost(b0))
            },
            // The gate's hold: this function never gets `Ran::Exited`.
            _ => if again {
                self.held(block, armed, Exit::Nmi, 0, Ghost(r0), Ghost(b0))
            } else {
                self.not_run(block, first, Ghost(r0), Ghost(b0))
            },
        }
    }

    /// Runs `block`'s guest until an exit that hv-virt's interface sees (`spec::ran_on`), as
    /// `Processor::enter` asks, but for the processor's tags, to which the caller adds the block's
    /// nested root. Its first VMRUN uses up `check`, `enter`'s, and each other one of its own, from
    /// hv's wiring (`Reentry::reenter`), which borrows the CPU's slot on from `check`'s (`Loan`).
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::spinoff_prover]
    pub(super) fn run(
        &mut self,
        block: &mut Block,
        check: Tracked<Refreshed<'_>>,
        held: &mut Tracked<Held>,
    ) -> (info: ExitInfo)
        requires
            check@.root() == old(block).guest().nested_root,
            old(block).canonical(),
            check@.cpu() == old(self).id(),
            old(self).spec_valid(old(block)),
            old(block).guest().intercepts.nmi,
            intr_exits(old(block).placement().child, old(block).guest().intercepts),
        ensures
            ran_on(*old(self), *final(self), *old(block), *final(block), info),
            passes(old(self).spec_runs(), final(self).spec_runs(), old(held)@, final(held)@),
            keeps(old(held)@, final(held)@, (old(block).guest().filter.msr)(IA32_XSS, true)),
    {
        let ghost (r0, b0) = (*self, *block);
        self.iret = Ghost(false);
        let start = Start::of(block);
        let first = block.snapshot();
        // What the block keeps of an earlier run's route and end doesn't count for this one, which
        // starts with the guest as the block has it.
        block.set_routed(
            Ghost(
                Routed {
                    guest: b0.guest(),
                    route: Route::PutBack,
                    end: End::Started,
                    ..b0.spec_routed()
                },
            ),
        );
        let mut armed: Option<Armed> = None;
        let mut may_kick = true;
        let mut again = false;
        let mut loan = Loan::of(check);
        proof {
            let d = b0.guest().reg(Reg::DebugCtl);
            assert(d & !d == 0) by (bit_vector);
            lemma_started(self.on(), self.spec_runs(), b0.guest());
            lemma_begins(Chain::of(r0, *self, b0));
            lemma_passes_none(self.spec_runs(), held@, held@);
        }
        // The guest's pending debug exception goes in first, before the window's choice at the
        // first entry (`take_debug`). A gate's hold before anything ran puts back `first`, which
        // still holds it.
        if let Some(info) = self.take_debug(block, &start, Ghost(r0), Ghost(b0)) {
            return info;
        }
        loop
            invariant
                r0 == *old(self),
                b0 == *old(block),
                looping(r0, *self, b0, *block, armed),
                child_kept(start.child, start.debugctl, start.activity, block.guest()),
                start.child == b0.placement().child,
                start.debugctl == b0.guest().reg(Reg::DebugCtl),
                start.activity == b0.guest().activity,
                holds(first, b0),
                b0.canonical(),
                again ==> reentered(*block),
                !again ==> !reentered(*block),
                !again ==> armed is None,
                goes_in(self.at(), b0, *block, armed),
                loan.root() == b0.guest().nested_root,
                loan.cpu() == self.id(),
                !again ==> loan.fresh(),
                carries(r0, *self, b0, *block),
                !again ==> self.spec_runs() == r0.spec_runs(),
                passes(r0.spec_runs(), self.spec_runs(), old(held)@, held@),
                keeps(old(held)@, held@, (b0.guest().filter.msr)(IA32_XSS, true)),
        {
            let ghost (runs, now) = (self.spec_runs(), held@);
            proof {
                let g = block.guest();
                lemma_same_regs(g, g);
                lemma_carried(self.on(), r0.spec_runs(), self.spec_runs(), b0.guest(), g, g);
                // The run can end here, before the entry.
                lemma_stops(Chain::of(r0, *self, b0), b0, *block, armed);
            }
            let check = if again {
                match self.wiring.reenter(&mut loan) {
                    Some(own) => own,
                    None => {
                        block.set_end(Ghost(End::Held));
                        return self.held(block, armed, Exit::Nmi, 0, Ghost(r0), Ghost(b0));
                    },
                }
            } else {
                loan.callers_check()
            };
            let mut kick = false;
            if armed.is_none() {
                match block.window_at_entry() {
                    Window::Open => {
                        block.set_launched();
                        let info = ExitInfo {
                            exit: Exit::NmiWindow,
                            insn_len: 0,
                            interrupted: None,
                            reason: 0,
                        };
                        proof {
                            lemma_report(info);
                        }
                        block.set_exit_report(Ghost(info.report()));
                        proof {
                            let (g, end) = (block.guest(), block.spec_routed().end);
                            lemma_closes(Chain::of(r0, *self, b0), g, None, info, end, g);
                            super::proofs::lemma_valid_controls(self, *block);
                            super::proofs::lemma_valid_controls(&r0, b0);
                        }
                        return info;
                    },
                    Window::Shadow => {
                        let ghost h = block.guest();
                        armed = self.shadow_step(block);
                        proof {
                            assert(Guest { injection: None, ..h } == h);
                            lemma_ran_trans(b0.guest(), h, block.guest());
                            lemma_carried(
                                self.on(),
                                r0.spec_runs(),
                                self.spec_runs(),
                                b0.guest(),
                                h,
                                block.guest(),
                            );
                        }
                    },
                    Window::Kick => kick = may_kick,
                    Window::Wait => {},
                }
            }
            let next = self.enter_route(
                block,
                armed,
                kick,
                again,
                &start,
                &first,
                check,
                held,
                Ghost(r0),
                Ghost(b0),
            );
            proof {
                lemma_passes_on(r0.spec_runs(), runs, self.spec_runs(), old(held)@, now, held@);
            }
            match next {
                Next::Done(info) => return info,
                Next::Again { armed: a, may_kick: k } => {
                    armed = a;
                    may_kick = k;
                    again = true;
                },
            }
        }
    }
}

} // verus!
