// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a child's run did, as a list of steps (T7, #3034).
//!
//! A run (`super::run`) plans an entry, enters the VP, and handles its exit, over and over, until it
//! returns the CPU to the root. Each of these is a step (`Step`), and leads from one point of the
//! run to the next (`Point`): the VP's record, the PIC's vector in its run page, and whether the VP
//! is out of an entry, about to enter, or at an exit that hv hasn't handled (`Phase`). A step holds
//! the fact that hv's proofs have of it (`Step::ok`), which a lemma in `switch` shows to be hv-spec's
//! own step.
//!
//! `Steps` lists a run's steps, each from the point where the one before it ended, and `run`'s
//! contract says where the list ends (`Steps::ends`): at the record and the vector that the run
//! returns, with the stop that it returns, which its last step gives (`Step::stop`). So a run can't
//! change the VP between two steps, nor return without one, nor for another reason than its last
//! step's. `Steps::add` is the only way to add a step, and it takes the step's fact. `Steps::entries`
//! has the entries that ran the VP, and `run` says that the CPU made them, on these registers
//! (`super::runs`, T6). A step that serves a MOV to the xAPIC page names the CPU's runs when hv
//! fetched the MOV, which are those of the run's entries until then (`dated`, `Steps::now`).
//!
//! The run may take steps while it's at an exit, in the order of its holds of a stage B VP's lock:
//! an access to the vLAPIC, a halt, and each event that goes back to where it came from. The exit's
//! own step comes last, and leaves the VP out of the entry. Every exit has one, with its fact: whoever
//! adds an exit to hv, or routes one elsewhere, states what hv leaves of the VP there, or
//! `child::exit_ended`'s proof fails.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use hv_abi_verus::policy::{MSR_GUEST_OS_ID, MSR_HYPERCALL};
#[cfg(verus_keep_ghost)]
use hv_spec::abi::child::call_code;
use hv_spec::prim::CpuId;
use hv_virt::block::ControlBlock;
use hv_virt::event::{Injection, Plan};
#[cfg(verus_keep_ghost)]
use hv_virt::exit::{Disposition, route};
use hv_virt::exit::{Exit, ExitInfo};
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;
use hv_virt::held::Held;
#[cfg(verus_keep_ghost)]
use hv_vlapic::registers::Effect;

use super::call::CallRegs;
#[cfg(verus_keep_ghost)]
use super::call::spec::{model, of_guest};
#[cfg(verus_keep_ghost)]
use super::calls::Call;
use super::held::Write;
#[cfg(verus_keep_ghost)]
use super::own;
use super::{
    Accessed, Exited, Given, HaltHeld, Halting, Late, PicBack, Probed, Served, Stop, Untaken,
    Windows,
};
#[cfg(verus_keep_ghost)]
use super::{
    Handled, after_access, concluded, fatal, forwarded, halts_out, handed, pic_from, replanned,
    requeued, routed, serves_itself, shuts, spec, spec_is_pic,
};
#[cfg(verus_keep_ghost)]
use crate::apic::access::{Access, Outcome};
#[cfg(verus_keep_ghost)]
use crate::apic::plan::spec::accepts_pic;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::spec::{child_guest, determined};
#[cfg(verus_keep_ghost)]
use crate::switch::exited::reports;
#[cfg(verus_keep_ghost)]
use crate::switch::spec::apic_msr;
#[cfg(verus_keep_ghost)]
use crate::vps::policy::spec::limits_ok;

verus! {

/// Where a run is between two of its steps.
#[allow(clippy::large_enum_variant, reason = "only ghost code builds it")]
pub enum Phase {
    /// The VP is out of an entry: it's as its record and its run page's PIC vector hold it.
    Out,
    /// hv planned entry `plan`, which injects `plan.inject`, if anything, opens the windows that `opens`
    /// says, and carries the PIC's vector `carried` of the VP's delivery, if that delivery is the PIC's
    /// (`Pic::carried`). Of its windows, the exits of `vmms` are the VMM's (`theirs`). hv-spec's VP has the
    /// injection as its pending interruption already. The record gets it only if the entry runs nothing
    /// (`requeued`).
    Planned { plan: Plan, vmms: Windows, carried: Option<u8> },
    /// The entry ran the VP to exit `info`, which hv handles. The entry held back the delivery `held`,
    /// and carried the PIC's vector `carried`. `did` has what hv did at the exit so far: each step
    /// there adds its part, and the exit's own step reads that nothing is missing.
    Exited { info: ExitInfo, held: Option<Injection>, carried: Option<u8>, did: Did },
}

/// What hv did so far at an exit (`Phase::Exited`).
pub struct Did {
    /// The deliveries that it gave back (`gave_back`): in the end, the ones that the exit displaced
    /// (`none_lost`).
    pub back: Set<Injection>,
    /// The PIC's vectors went where they belong (`Step::PicBack`), given this delivery to redo.
    pub pic: Option<Option<Injection>>,
    /// Its work for the exit under a stage B VP's lock, which it does once, before it finishes the exit
    /// (`Step::Finished`).
    pub own: Own,
    /// Whether the exit is one of a window whose exits are the VMM's (`theirs`), as the entry's plan had
    /// it: hv hands the VMM that exit, and no other window's.
    pub vmms: bool,
    /// What the host answered of where the exit goes (`Step::Asked`), which hv asks first, once.
    pub asked: Option<Asked>,
}

/// What the host answered at an exit `exit` of a VP, a stage B VP's if `apic`, of the things that
/// decide where the exit goes, as the run's log has them (`Asked::calls`): for an MSR that the vLAPIC
/// doesn't take, whether the partition's MSR policy covers it (`covered`, `Host::covered`); for a
/// VMCALL, whether the policy covers the guest OS ID MSR (`os`), and then the hypercall MSR (`hc`),
/// and if both, so that hv keeps the partition's hypercall page, the hypercall MSR's mirror (`page`,
/// `Host::page_read`), whether the TLFS refuses the VMCALL with that MSR (`refuses`), and if not,
/// the VMCALL's registers without its XMMs (`control`), its call code (`code`), and whether the
/// partition's hypercall policy lists that code (`listed`, `Host::fast_call`).
pub struct Asked {
    pub exit: Exit,
    pub apic: bool,
    pub covered: bool,
    pub os: bool,
    pub hc: bool,
    pub page: u64,
    pub refuses: bool,
    pub control: CallRegs,
    pub code: u16,
    pub listed: bool,
}

impl Asked {
    /// The exit is an access to an MSR that the vLAPIC doesn't take, so that hv asks the host.
    pub open spec fn asks_msr(self) -> bool {
        self.exit matches Exit::Msr { msr, .. } && !(self.apic && apic_msr(msr))
    }

    /// The exit is covered, as hv-spec's `exit::covers` has it: but for an MSR that hv asks about,
    /// every exit is.
    pub open spec fn covers(self) -> bool {
        !self.asks_msr() || self.covered
    }

    /// hv keeps the partition's hypercall page: the policy covers both of the page's MSRs.
    pub open spec fn keeps(self) -> bool {
        self.os && self.hc
    }

    /// The exit is a VMCALL that hv refuses: the TLFS refuses it, and hv keeps the page.
    pub open spec fn refused(self) -> bool {
        self.exit is Hypercall && self.keeps() && self.refuses
    }

    /// The exit is a VMCALL that hv asks the hypercall policy about: one that the TLFS doesn't refuse,
    /// while hv keeps the page.
    pub open spec fn listing(self) -> bool {
        self.exit is Hypercall && self.keeps() && !self.refuses
    }

    /// The exit is a VMCALL that hv serves: the hypercall policy lists its code.
    pub open spec fn served(self) -> bool {
        self.listing() && self.listed
    }

    /// The answers are of the exit of a VP with guest state `g`: while hv keeps the page, the TLFS
    /// refuses its VMCALL as `refuses` says, and a VMCALL that hv asks the policy about has the
    /// registers, but for its XMMs, and the call code that `control` and `code` say.
    pub open spec fn of(self, g: Guest) -> bool {
        &&& self.exit is Hypercall && self.keeps() ==> self.refuses == spec::vmcall_refused(
            g,
            self.page,
        )
        &&& self.listing() ==> self.control == of_guest(g, self.control.xmm) && self.code as nat
            == call_code(model(self.control))
    }

    /// Where the exit goes, by these answers, with `vmms` whether it's a window's that is the VMM's
    /// (`Did::vmms`): hv-virt's `route` for a child's exit.
    pub open spec fn route(self, vmms: bool) -> Disposition {
        route(self.exit, false, self.covers(), vmms, self.refused() || self.served(), self.apic)
    }

    /// The run's calls of its host, which were `made`, with hv's questions and the host's answers, in
    /// their order.
    pub open spec fn calls(self, made: Seq<Call>) -> Seq<Call> {
        if self.asks_msr() {
            made.push(Call::Covered(self.exit->Msr_msr, self.covered))
        } else if self.exit is Hypercall {
            let os = made.push(Call::Covered(MSR_GUEST_OS_ID, self.os));
            let hc = os.push(Call::Covered(MSR_HYPERCALL, self.hc));
            let page = hc.push(Call::Page(MSR_HYPERCALL, self.page));
            if !self.os {
                os
            } else if !self.hc {
                hc
            } else if self.refuses {
                page
            } else {
                page.push(Call::Listed(self.code, self.listed))
            }
        } else {
            made
        }
    }
}

/// What hv did for an exit under a stage B VP's lock (`Did::own`).
pub enum Own {
    /// Nothing.
    Not,
    /// It read that the vLAPIC claims the xAPIC page at which the VP faulted (`Step::Probed`), and did no
    /// access: it may still, or the vLAPIC no longer claimed the page when it went to (`Step::Accessed`), and
    /// the VP makes its access again.
    Claimed,
    /// It did the VP's access to its vLAPIC, or completed its HLT and decided on it (`Step::Accessed`,
    /// `Step::Halted`), and the VP may run on.
    Done,
    /// It did the VP's access, by an MSR or CR8, which faults, and the VP runs on into its #GP(0).
    Faulted,
    /// It did the access or the HLT, or found no APIC side to do it on, and the run ends for this stop
    /// (`leads`).
    Ends(Stop),
}

impl Own {
    /// hv did the work, which calls for `stop`, if any.
    pub open spec fn done(stop: Option<Stop>) -> Own {
        match stop {
            Some(s) => Own::Ends(s),
            None => Own::Done,
        }
    }

    /// hv did the VP's access to its vLAPIC, with outcome `o`. Where the vLAPIC no longer claims the page, hv
    /// did none, as where it only read that the vLAPIC claims it.
    pub open spec fn accessed(o: Outcome) -> Own {
        if o is Fault {
            Own::Faulted
        } else if o is Unclaimed {
            Own::Claimed
        } else {
            Own::done(after_access(o))
        }
    }

    /// The work is still to do, if the exit has any.
    pub open spec fn undone(self) -> bool {
        self is Not || self is Claimed
    }

    /// The work is still to do, and hv may do it as access `a`: one to the xAPIC page only once hv read
    /// that the vLAPIC claims the page. If it no longer does by then, the VP makes the access again.
    pub open spec fn allows(self, a: Access) -> bool {
        if a is PageRead || a is PageWrite {
            self is Claimed
        } else {
            self.undone()
        }
    }

    /// What the work leaves to do where the exit's handling ends (`child::concluded`): to raise the #GP(0) of
    /// an access that faults.
    pub open spec fn handled(self) -> Handled {
        if self is Faulted {
            Handled::Raise { vector: 13, error_code: Some(0) }
        } else {
            Handled::Done
        }
    }

    /// Once hv finished the exit, the run goes on (`stop` is none), or ends for `stop`: for the one that the
    /// work called for, or, after an access or a HLT that called for none, as hv's own return, so that the CPU
    /// wakes the receivers of the VP's IPI. It goes on after an access that faults, into its #GP(0), and where
    /// hv knows only that the vLAPIC claims the page: the VP makes its access again.
    pub open spec fn leads(self, stop: Option<Stop>) -> bool {
        match self {
            Own::Ends(due) => stop == Some(due),
            Own::Done => stop matches Some(s) ==> s is Interrupted,
            Own::Faulted | Own::Claimed => stop is None,
            Own::Not => false,
        }
    }
}

impl Did {
    /// Nothing yet, as where the handling of an exit starts, of the VMM's window if `vmms`.
    pub open spec fn nothing(vmms: bool) -> Did {
        Did { back: Set::empty(), pic: None, own: Own::Not, vmms, asked: None }
    }

    /// The handling of the exit starts, perhaps once hv asked where the exit goes.
    pub open spec fn fresh(self) -> bool {
        self == Did { asked: self.asked, ..Did::nothing(self.vmms) }
    }
}

/// A point of a VP's run, between two of its steps: the VP's record, the PIC's vector in its run
/// page (`Pic::left`), and the phase.
pub struct Point<B> {
    pub rec: Record<B>,
    pub left: Option<u8>,
    pub phase: Phase,
}

impl<B> Point<B> {
    /// The run is at the exit of a window that is the VMM's (`Did::vmms`).
    pub open spec fn vmms(self) -> bool {
        self.phase matches Phase::Exited { did, .. } && did.vmms
    }
}

/// What the CPU did for an entry that ran the VP (`Step::Ran`): how many runs of the guest it made
/// (`Processor::runs`), which may be none: under VMX, one, unless the VM entry failed, and under SVM
/// perhaps more, unless hv-svm made the exit itself; whether the backend gave up the exit, an NMI's,
/// which hv's NMI handler takes all the same (`Processor::given_up`); and what it held in the registers
/// that hv switches itself, as hv made the entry (`had`) and as it came back (`has`).
pub struct Made {
    pub runs: nat,
    pub nmi: bool,
    pub had: Held,
    pub has: Held,
}

/// An entry that ran the VP (`Step::Ran`): what the CPU did for it, the VP's guest as hv's record had it
/// before the entry (`before`) and as it has it after (`after`), the exit that the entry returned, and
/// the XCR0 and the IA32_XSS that the record had.
#[cfg(verus_keep_ghost)]
pub ghost struct Entered {
    pub made: Made,
    pub before: Guest,
    pub after: Guest,
    pub exit: Exit,
    pub xcr0: u64,
    pub xss: u64,
}

/// How many runs of the guest the CPU made for entries `entries` (`Made::runs`).
pub open spec fn runs_of(entries: Seq<Entered>) -> nat
    decreases entries.len(),
{
    if entries.len() == 0 {
        0
    } else {
        runs_of(entries.drop_last()) + entries.last().made.runs
    }
}

/// One step of a VP's run.
#[allow(clippy::large_enum_variant, reason = "only ghost code builds it")]
pub enum Step<B> {
    /// hv planned an entry, as `Late` says: hv-spec's `Inject` of the event that the plan took fresh,
    /// in stage B after the timer's `Expire`, or nothing (`switch::unplanned::lemma_late_a`,
    /// `switch::stage_b::early::lemma_late_b`). It opens the windows that `opens` says, of the ones that
    /// the VMM asked for, which hv read (`Host::asked`).
    Planned(Late<B>, Windows),
    /// The entry ran the VP to its exit: hv-spec's `Run`.
    Ran(Made),
    /// hv asked the host what decides where the exit goes, before anything else at the exit
    /// (`Asked::calls`), and the exit's own step goes where the answers send it (`told`): no step
    /// of hv-spec's.
    Asked(Asked),
    /// The exit's handling gave back an event that it displaced (`Untaken::ok`): hv-spec's `Untake`
    /// (`switch::stage_b::untake::lemma_untake_b`). `Untaken` is about a stage B VP's APIC side, with
    /// the entries that the hold of its lock found and left.
    Untaken(Untaken),
    /// The exit's handling gave back to a stage A VP's slot an event that it displaced (`Given::ok`):
    /// hv-spec's `Untake` (`switch::follows::planned::lemma_given`), with the entries of the slot's event
    /// words that the write found and left (`HeldBus::give`), as the DispatchVp glue's TRUSTED row ties the
    /// slot's events to the model VP's.
    Given(Given),
    /// The exit's handling ended, with the PIC's vector that the entry carried back in the run page
    /// where it displaced that (`PicBack::ok`): hv-spec's `Untake` of the PIC's event, or nothing
    /// (`switch::stage_b::untake::lemma_pic_back_b`).
    PicBack(PicBack),
    /// hv read whether a stage B VP's vLAPIC claims the page at which the VP faulted (`Probed::ok`): no
    /// step of hv-spec's.
    Probed(Probed),
    /// hv served the exit, a stage B VP's access to its vLAPIC (`Accessed::ok`): hv-spec's
    /// `Exit::Apic`, as far as the vLAPIC goes (`switch::stage_b::access::lemma_access_b`).
    Accessed(Accessed<B>),
    /// hv completed a stage B VP's HLT (`Halting::ok`), and decided what the VP does then, unless its
    /// slot holds no APIC side (`HaltHeld::ok`): hv-spec's `Expire`, if the VP's timer was due, and
    /// then `exit::hlt_vp` (`switch::stage_b::halted::lemma_halted_b`).
    Halted(Halting<B>, HaltHeld),
    /// hv has nothing to do for the VP at the exit (`passes`), so the VP runs on as the exit left it
    /// (`Exited::ok`): no step of hv-spec's.
    Passed(Exited<B>),
    /// hv forwards the exit (`Exited::ok`), a stage A VP's HLT once it completed it (`Exited::halted`),
    /// and returns the CPU to the root for this reason, which is the exit's own (`handed`): hv-spec's
    /// `exit::to_root` (`switch::exited`).
    Forwarded(Exited<B>, Stop),
    /// The exit shut the VP down (`Exited::shut`), and hv returns the CPU to the root: hv-spec's
    /// `exit::to_root` after a triple fault (`switch::shut`).
    Shut(Exited<B>),
    /// The exit is an exception that hv reflects, and that shuts the VP down (`Exited::reflected`):
    /// hv-spec's `exit::handled`, and then `exit::to_root` after a triple fault
    /// (`switch::reflected`).
    Reflected(Exited<B>),
    /// hv served the exit itself (`Served::ok`), and the VP runs on: hv-spec's `exit::handled`
    /// (`switch::served`, `switch::answered`, `switch::effected`).
    Served(Served<B>),
    /// hv returns the CPU to the root on its own, for this reason, with the VP as it was, and with what
    /// the entry was to inject if hv planned one that ran nothing: hv-spec's `Exit::Yield`
    /// (`switch::unplanned`). `Reach` says how far hv got with an entry before.
    Yield(Stop, Reach),
    /// hv's checks refused the entry that it planned, so the VP didn't run, and hv returns the CPU to
    /// the root (`Stop::Invalid`) with the VP as a yield leaves it (`refused`): hv-spec's
    /// `Exit::EntryRefused` (`switch::refused`). Why they refused it, the run's contract says
    /// (`child::turned_away`).
    Refused,
    /// hv stops the machine, for this reason (`halts`), so the VP no longer matters: at the entry
    /// that it planned, if `true`, which reached the processor, or at an exit.
    Halt(Stop, bool),
    /// hv finished the exit, a stage B VP's HLT or its access to its vLAPIC, whose work it did before
    /// (`finished`), and the run goes on, or ends for this reason. hv-spec's step for the exit is the work's:
    /// it has the return to the root that the work calls for, and the #GP(0) of an access that faults, which
    /// hv raises only here. Where the VP makes its access again, hv-spec takes the VP's `Run`. hv's own return
    /// after the work, for the receivers of the VP's IPI, or from a slot that holds no APIC side, is
    /// hv-spec's `Exit::Yield` (hv-virt's `lemma_yield`).
    Finished(Option<Stop>),
}

/// How far hv got with an entry before it returned the CPU to the root on its own (`Step::Yield`).
pub enum Reach {
    /// hv began none: it had handled its last exit, or found, once it opened the CPU's entry gate,
    /// that it owes the root something on the CPU (`Host::reopen`).
    Unasked,
    /// hv opened the gate, owed the root nothing, and found another VP's TLB flush's mark on the VP
    /// (`HeldBus::is_stale`).
    Opened,
    /// hv looked and found nothing that ends the run (`looked`), but the partition is closing
    /// (`Host::refresh`).
    Looked,
    /// hv looked, checked what the CPU caches for the VP (`Host::refresh`), and then planned no entry.
    Checked,
    /// hv planned one, and didn't make it.
    Planned,
    /// hv made it, and the backend's gate held it back (`Exit::Gated`).
    Gated,
}

impl<B: ControlBlock> Step<B> {
    /// The stop that the step ends the run with, if it does.
    pub open spec fn stop(self) -> Option<Stop> {
        match self {
            Step::Planned(..)
            | Step::Ran(_)
            | Step::Asked(_)
            | Step::Passed(_)
            | Step::Served(_) => None,
            Step::Untaken(_) | Step::Given(_) | Step::PicBack(_) | Step::Probed(_) => None,
            Step::Accessed(_) | Step::Halted(..) => None,
            Step::Shut(_) | Step::Reflected(_) => Some(Stop::Shutdown),
            Step::Forwarded(_, stop) | Step::Yield(stop, _) | Step::Halt(stop, _) => Some(stop),
            Step::Refused => Some(Stop::Invalid),
            Step::Finished(stop) => stop,
        }
    }

    /// The run's calls of its host, which were `made`, with the ones that hv has to make for the
    /// step (`super::calls`): each entry that hv planned has a look of its own for what ends the run,
    /// which found nothing (`looked`), then its check, whose token goes unused if hv then doesn't make
    /// the entry, and the read of the VMM's windows that its plan opens; each entry that hv makes tells
    /// the host first, and each exit that reached the processor tells it after (`entered`); an NMI's
    /// exit, after which the VP runs on, goes to hv's NMI handler; hv's questions of where an exit goes
    /// have their answers (`Asked::calls`); and an exit that hv served has the calls that it asks for
    /// (`spec::served_calls`).
    pub open spec fn calls(self, made: Seq<Call>) -> Seq<Call> {
        match self {
            Step::Planned(_, w) => looked(made).push(Call::Refresh).push(Call::Windows(w)),
            Step::Yield(_, Reach::Checked) => looked(made).push(Call::Refresh).push(Call::Unused),
            Step::Yield(_, Reach::Planned) | Step::Refused => made.push(Call::Unused),
            Step::Yield(_, Reach::Gated) => made.push(Call::Entering),
            Step::Yield(_, Reach::Looked) => looked(made),
            Step::Yield(_, Reach::Opened) => made.push(Call::Reopen),
            Step::Yield(_, Reach::Unasked) => made,
            Step::Served(Served { exited: e, read, .. }) => spec::served_calls(
                made,
                e.ran.block.guest(),
                e.info.exit,
                read,
            ),
            Step::Ran(m) => entered(made, m.nmi),
            Step::Asked(a) => a.calls(made),
            Step::Halt(_, true) => entered(made, false),
            Step::Passed(e) => if e.info.exit is Nmi {
                made.push(Call::Nmi)
            } else {
                made
            },
            Step::Forwarded(..) | Step::Halt(_, false) => made,
            Step::Untaken(_) | Step::Given(_) | Step::PicBack(_) | Step::Probed(_) => made,
            Step::Accessed(_) | Step::Halted(..) => made,
            Step::Shut(_) | Step::Reflected(_) | Step::Finished(_) => made,
        }
    }

    /// The run's writes of the held slot (`Write`), which were `made`, with the ones that hv has to
    /// make for the step (#3292): a stage A VP's plan takes its fresh injection, after the take and
    /// the give of each interrupt that a second look had it give back (`Planned::writes`), and a
    /// give-back gives its event back (`Given`); each of a stage B VP's holds that writes its APIC
    /// side writes it once, with the entries that it found and left: the plan's
    /// (`PlannedB::found`, `left`), a take-back's (`Untaken`), a halt's (`HaltHeld`), and an
    /// access's that the vLAPIC took as a write (`Accessed`), which, for an ICR's, sends it after. No
    /// other step writes the slot.
    pub open spec fn writes(self, made: Seq<Write>) -> Seq<Write> {
        match self {
            Step::Planned(l, _) => if l.rec.apic {
                made.push(Write::Side(l.planned.found, l.planned.left))
            } else {
                made + l.planned_a.writes()
            },
            Step::Given(g) => made.push(Write::Give(g.injection, g.found, g.left)),
            Step::Untaken(u) => made.push(Write::Side(u.found, u.left)),
            Step::Halted(_, d) => made.push(Write::Side(d.found, d.left)),
            Step::Accessed(a) => match a.outcome {
                Outcome::Written(Effect::Ipi(icr)) => made.push(Write::Side(a.found, a.left)).push(
                    Write::Send(icr, !(a.access is PageWrite)),
                ),
                Outcome::Written(_) => made.push(Write::Side(a.found, a.left)),
                _ => made,
            },
            _ => made,
        }
    }

    /// The run's entries so far, which were `made`, with the step's, which leads from point `from` to
    /// point `to`, if it's one that ran the VP.
    pub open spec fn entries(self, from: Point<B>, to: Point<B>, made: Seq<Entered>) -> Seq<
        Entered,
    > {
        match (self, to.phase) {
            (Step::Ran(m), Phase::Exited { info, .. }) => made.push(
                Entered {
                    made: m,
                    before: from.rec.block.guest(),
                    after: to.rec.block.guest(),
                    exit: info.exit,
                    xcr0: from.rec.xcr0,
                    xss: from.rec.msrs[6],
                },
            ),
            _ => made,
        }
    }

    /// The step's fact, where it leads from point `from` to point `to`. Where hv's work for an exit
    /// called for a stop (`Own::Ends`), the exit's own step ends the run for it.
    pub open spec fn ok(self, from: Point<B>, to: Point<B>) -> bool {
        let root = Disposition::ToRoot;
        &&& from.phase matches Phase::Exited { did: Did { own: Own::Ends(due), .. }, .. }
            ==> to.phase is Exited || self.stop() == Some(due)
        &&& match self {
            Step::Planned(l, w) => planned(l, w, from, to),
            Step::Ran(_) => ran(from, to),
            Step::Asked(a) => asked(a, from, to),
            Step::Untaken(u) => u.ok() && from.rec.apic && gave_back(
                u.injection,
                u.carried,
                from,
                to,
            ),
            Step::Given(g) => g.ok() && !from.rec.apic && gave_back(
                g.injection,
                g.carried,
                from,
                to,
            ),
            Step::PicBack(b) => b.ok() && pic_back(b, from, to),
            Step::Probed(p) => p.ok() && probed(p, from, to),
            Step::Accessed(a) => a.ok() && accessed(a, from, to),
            Step::Halted(h, d) => h.ok() && halted(h, d, from, to),
            Step::Passed(e) => e.ok() && exited(e, from, to) && passes(e.info.exit, from.vmms()),
            Step::Forwarded(e, stop) => {
                &&& exited(e, from, to) && routed(from.rec.apic, root, e.info.exit)
                &&& told(from, root)
                &&& of_window(e.info.exit) ==> from.vmms()
                &&& if halts_out(root, e.info.exit) {
                    e.halted() && child_guest(e.ran) && !from.rec.apic && handed(e.info, stop)
                } else {
                    &&& e.ok() && forwarded(root, e.info.exit)
                    &&& handed(e.info, stop) || (from.phase matches Phase::Exited { did, .. }
                        && did.own == Own::Ends(Stop::Interrupted))
                }
            },
            Step::Shut(e) => {
                &&& e.shut() && exited(e, from, to)
                &&& shuts(root, e.info.exit) && routed(from.rec.apic, root, e.info.exit)
                &&& told(from, root)
            },
            Step::Reflected(e) => {
                &&& e.reflected() && exited(e, from, to)
                &&& routed(from.rec.apic, Disposition::Handle, e.info.exit)
                &&& told(from, Disposition::Handle)
            },
            Step::Served(s) => {
                &&& s.ok() && exited(s.exited, from, to)
                &&& told(from, Disposition::Handle)
                &&& from.phase->Exited_did.asked->Some_0.served() == (s.calls is Some)
                &&& serves_itself(from.rec.apic, Disposition::Handle, s.exited.info.exit)
                &&& routed(from.rec.apic, Disposition::Handle, s.exited.info.exit)
            },
            Step::Yield(stop, reach) => {
                &&& (reach is Planned || reach is Gated) == from.phase is Planned
                &&& stop is Interrupted && yielded(from, to)
            },
            Step::Refused => refused(from, to),
            Step::Halt(stop, entry) => halts(stop, entry, from),
            Step::Finished(stop) => finished(stop, from, to),
        }
    }
}

/// The run's calls of its host, which were `made`, with a look for what ends the run that found
/// nothing, in its order: hv opens the CPU's entry gate and finds that it owes the root nothing there
/// (`Host::reopen`), and then finds no other VP's TLB flush's mark on the VP (`HeldBus::is_stale`).
/// Work that comes after the look closes the gate again, so the entry that hv plans after it gets
/// that work, or the gate holds it back (`signal::window`).
pub open spec fn looked(made: Seq<Call>) -> Seq<Call> {
    made.push(Call::Reopen).push(Call::Unmarked)
}

/// The run's calls of its host, which were `made`, with the ones of an entry that reached the
/// processor: the host learns of it right before it, and of its exit right after, and if `nmi`, hv's
/// NMI handler takes the NMI of the exit that the backend gave up (`Processor::given_up`).
pub open spec fn entered(made: Seq<Call>, nmi: bool) -> Seq<Call> {
    let calls = made.push(Call::Entering).push(Call::Exited);
    if nmi {
        calls.push(Call::Nmi)
    } else {
        calls
    }
}

/// hv planned an entry at point `from`, which it leaves at `to`, as `l` says (`Late::of`,
/// `pic_from`): from the record and, in stage B, the run page's vector of `from`, with the plan's
/// injection, and the PIC's vectors that the plan leaves; with the windows that `opens` says, given the
/// windows `w` that the VMM asked for. It changes neither the record nor, in stage A, the run page's
/// vector.
pub open spec fn planned<B: ControlBlock>(
    l: Late<B>,
    w: Windows,
    from: Point<B>,
    to: Point<B>,
) -> bool {
    &&& from.phase is Out
    &&& to.rec == from.rec
    &&& to.phase matches Phase::Planned { plan, vmms, carried } && {
        let inject = plan.inject;
        &&& l.of(from.rec, inject, carried is Some)
        &&& pic_from(l, from.rec, carried, to.left)
        &&& opens(l, w, from.rec, to.left, plan, vmms)
        &&& if from.rec.apic {
            &&& l.planned.rec == from.rec && l.planned.pic == from.left
            &&& l.planned.plan.inject == inject
        } else {
            &&& l.planned_a.rec == from.rec && to.left == from.left
            &&& l.planned_a.inject == inject
        }
    }
}

/// Plan `mine`, hv's own for an entry of the VP of record `rec`, that opens the windows `w` that the
/// VMM asked for too, where the VP can take their events: none while the entry holds back a delivery
/// to redo, which the VP takes before any other; otherwise the NMI window, and the interrupt window
/// once CR8 is below the priority class that it asks for, if any.
pub open spec fn opening<B>(mine: Plan, w: Windows, rec: Record<B>) -> Plan {
    let free = mine.inject is Some || rec.redo is None;
    Plan {
        inject: mine.inject,
        interrupt_window: mine.interrupt_window || free && w.interrupt && (w.class == 0 || rec.cr8
            < w.class),
        nmi_window: mine.nmi_window || free && w.nmi,
    }
}

/// Of the windows of `opening`, the ones whose exits hv hands the VMM: the VMM's, but for one that hv
/// needs for its own event, which goes first. hv passes over that window's exit; if the run enters
/// again, it plans anew. A stage B VP's interrupt window is the VMM's even then: it's for the VMM's
/// PIC, whose vectors go before the vLAPIC's. Neither window is the VMM's while the entry holds back
/// a delivery to redo (`free`): hv keeps the window for that delivery.
pub open spec fn theirs<B>(mine: Plan, w: Windows, rec: Record<B>) -> Windows {
    let free = mine.inject is Some || rec.redo is None;
    Windows {
        interrupt: free && w.interrupt && (w.class == 0 || rec.cr8 < w.class) && (rec.apic
            || !mine.interrupt_window),
        class: 0,
        nmi: free && w.nmi && !mine.nmi_window,
    }
}

/// Exit `e` is a window's.
pub open spec fn of_window(e: Exit) -> bool {
    e is InterruptWindow || e is NmiWindow
}

/// Exit `e` is the one of a window of `w`. Opaque, so that an entry's proof, which has the exit in
/// its queries, doesn't split them on it (`child::enter_run`).
#[verifier::opaque]
pub open spec fn among(w: Windows, e: Exit) -> bool {
    match e {
        Exit::InterruptWindow => w.interrupt,
        Exit::NmiWindow => w.nmi,
        _ => false,
    }
}

/// Entry plan `plan`, which hv planned from record `rec` as `l` says, and which leaves the run page's
/// PIC vector `left`, opens hv's windows and the VMM's, `w` (`opening`), and `vmms` are the ones whose
/// exits are the VMM's (`theirs`). hv's windows are those of its base plan: in stage A, the plan that
/// it made of the VP's events (`Planned::plan`); in stage B, the plan that it made of the APIC side.
/// The VMM's are `w`, but in stage B, its interrupt window, which is for its PIC alone, counts only
/// once the vLAPIC accepts the PIC's interrupts and the run page's vector went.
pub open spec fn opens<B: ControlBlock>(
    l: Late<B>,
    w: Windows,
    rec: Record<B>,
    left: Option<u8>,
    plan: Plan,
    vmms: Windows,
) -> bool {
    let (mine, w) = if rec.apic {
        let pic = w.interrupt && accepts_pic(l.planned.before) && left is None;
        (l.planned.plan, Windows { interrupt: pic, class: 0, nmi: w.nmi })
    } else {
        (l.planned_a.plan(), w)
    };
    plan == opening(mine, w, rec) && vmms == theirs(mine, w, rec)
}

/// The entry that hv planned at point `from` ran the VP (`Exit::entered`) to its exit, at point `to`,
/// which the control block reports as hv-spec reads it (`reports`, `Exit::described`): the record's
/// control block alone changed; the VP was active before and after, for hv-spec; the entry held back the
/// delivery to redo unless the plan injected one; and the PIC's vectors stayed. A window's exit is the
/// VMM's where the plan has it so.
pub open spec fn ran<B: ControlBlock>(from: Point<B>, to: Point<B>) -> bool {
    &&& from.phase matches Phase::Planned { plan, vmms, carried }
        && to.phase matches Phase::Exited { info, held, carried: c, did } && {
        let report = to.rec.block.exit_report();
        &&& info.wf() && reports(info, report) && info.exit.described(report)
        &&& info.exit.entered()
        &&& did == Did::nothing(among(vmms, info.exit))
        &&& held == if plan.inject is None {
            from.rec.redo
        } else {
            None
        }
        &&& c == carried
    }
    &&& from.rec.block.guest().activity@ is Active && to.rec.block.guest().activity@ is Active
    &&& to.rec == Record { block: to.rec.block, ..from.rec }
    &&& to.left == from.left
}

/// hv asked the host at the exit at point `from`, before anything else there, what decides where
/// the exit goes, and it answered as `a` says (`Asked`), of the VP's record there, whose guest's
/// VMCALL the TLFS refuses, or has the registers and the call code, that `a` says. hv changed
/// nothing else.
pub open spec fn asked<B: ControlBlock>(a: Asked, from: Point<B>, to: Point<B>) -> bool {
    let g = from.rec.block.guest();
    &&& from.phase matches Phase::Exited { info, held, carried, did } && {
        &&& did == Did::nothing(did.vmms)
        &&& a.exit == info.exit
        &&& to.phase == Phase::Exited { info, held, carried, did: Did { asked: Some(a), ..did } }
    }
    &&& a.apic == from.rec.apic
    &&& a.of(g)
    &&& to == Point { phase: to.phase, ..from }
}

/// At the exit at point `from`, the host's answers to where it goes (`Step::Asked`) send it to `d`.
/// They're of the exit, and of the VP's record there (`Asked::of`), whose guest hv keeps as a ready
/// block's (`child_guest`).
pub open spec fn told<B: ControlBlock>(from: Point<B>, d: Disposition) -> bool {
    &&& from.phase matches Phase::Exited { info, did, .. } && did.asked matches Some(a) && {
        &&& a.exit == info.exit && a.apic == from.rec.apic
        &&& a.route(did.vmms) == d
        &&& a.of(from.rec.block.guest())
    }
    &&& child_guest(from.rec)
}

/// hv gave back delivery `injection` at the exit at point `from`, whose entry carried the PIC's vector
/// `carried`, and changed nothing else.
pub open spec fn gave_back<B: ControlBlock>(
    injection: Injection,
    carried: Option<u8>,
    from: Point<B>,
    to: Point<B>,
) -> bool {
    &&& from.phase matches Phase::Exited { info, held, carried: c, did } && {
        let did = Did { back: did.back.insert(injection), ..did };
        &&& carried == c
        &&& to.phase == Phase::Exited { info, held, carried, did }
    }
    &&& to == Point { phase: to.phase, ..from }
}

/// What hv gives back of delivery `d`, which an exit displaced: an NMI or an external interrupt. It
/// drops an exception or a software event, since its instruction runs again, and the PIC's vector
/// `carried` goes back to the run page instead (`Step::PicBack`).
pub open spec fn returns(d: Option<Injection>, carried: Option<u8>) -> Set<Injection> {
    match d {
        Some(e) => if (e is Nmi || e is Interrupt) && !spec_is_pic(d, carried) {
            Set::empty().insert(e)
        } else {
            Set::empty()
        },
        None => Set::empty(),
    }
}

/// What hv gives back at an exit after which it redoes `redo` (`returns`): the delivery that the exit
/// cut short, `cut`, and the one that its entry held back, `held`, but the one that it redoes. `cut`
/// goes first, so `held` is that one only if the exit cut none short.
pub open spec fn displaced(
    cut: Option<Injection>,
    held: Option<Injection>,
    carried: Option<u8>,
    redo: Option<Injection>,
) -> Set<Injection> {
    let cut_back = if redo == cut {
        Set::empty()
    } else {
        returns(cut, carried)
    };
    let held_back = if cut is None && redo == held {
        Set::empty()
    } else {
        returns(held, carried)
    };
    cut_back.union(held_back)
}

/// The exit at point `from`, after which hv leaves the record `rec`, lost no delivery, and hv made none
/// up: it gave back the ones that the exit displaced (`displaced`), but the one to redo, and saw to the
/// PIC's vector for that one, which is lost only where the VMM left another one in the run page
/// (`PicBack::ok`). And the record marks the delivery to redo as the PIC's exactly where it's the vector
/// that the entry carried (`Record::redo_pic`), so that a later exit gives it back to the run page.
/// That's so in both stages: a stage A VP's deliveries go back to its slot (`Step::Given`), and a
/// stage B VP's to its APIC side (`Step::Untaken`).
pub open spec fn none_lost<B: ControlBlock>(from: Point<B>, rec: Record<B>) -> bool {
    from.phase matches Phase::Exited { info, held, carried, did } ==> {
        &&& did.back == displaced(info.interrupted, held, carried, rec.redo)
        &&& did.pic == Some(rec.redo)
        &&& rec.redo_pic == spec_is_pic(rec.redo, carried)
    }
}

/// The handling of the exit at point `from` ended, and the PIC's vectors that the entry left went
/// where `b` says, the run page's to `to`'s, with the deliveries of that exit. hv does it once.
pub open spec fn pic_back<B: ControlBlock>(b: PicBack, from: Point<B>, to: Point<B>) -> bool {
    &&& from.phase matches Phase::Exited { info, held, carried, did } && {
        &&& b.interrupted == info.interrupted
        &&& b.held == held
        &&& b.carried == carried
        &&& did.pic is None
        &&& to.phase == Phase::Exited { info, held, carried, did: Did { pic: Some(b.redo), ..did } }
    }
    &&& b.left == from.left
    &&& to == Point { left: b.back, phase: to.phase, ..from }
}

/// hv read, as `p` says, whether the vLAPIC of a stage B VP claims the page at which the VP faulted at
/// the exit at point `from`, and changed nothing. A slot without an APIC side ends the run.
pub open spec fn probed<B: ControlBlock>(p: Probed, from: Point<B>, to: Point<B>) -> bool {
    &&& from.rec.apic
    &&& from.phase matches Phase::Exited { info, held, carried, did } && {
        &&& may_be_page(info.exit)
        &&& info.exit->NestedFault_gpa == p.gpa
        &&& did.own is Not
        &&& to.phase == Phase::Exited { info, held, carried, did: Did { own: p.own(), ..did } }
    }
    &&& to == Point { phase: to.phase, ..from }
}

/// Access `a` is the exit of a stage B VP at point `from` (`Accessed::named`), from the record that
/// the entry left, with the guest that hv keeps a ready block's (`child_guest`), and hv completed its
/// instruction at `to` (`spec::vlapic_access`), through the block between its write of a read's value
/// and its completion (`spec::access_answered`), and changed nothing else. hv does it once, unless the
/// vLAPIC no longer claims the page, and it leaves to the exit's end what `Own::accessed` says.
pub open spec fn accessed<B: ControlBlock>(a: Accessed<B>, from: Point<B>, to: Point<B>) -> bool {
    &&& from.rec.apic
    &&& from.phase matches Phase::Exited { info, held, carried, did } && {
        let own = Own::accessed(a.outcome);
        &&& a.info == info
        &&& did.own.allows(a.access)
        &&& to.phase == Phase::Exited { info, held, carried, did: Did { own, ..did } }
    }
    &&& a.named()
    &&& a.access is PageRead || a.access is PageWrite || a.len == a.info.insn_len
    &&& a.rec == from.rec
    &&& child_guest(a.rec)
    &&& limits_ok(a.rec.table(), a.rec.limits)
    &&& to == Point { rec: Record { block: to.rec.block, ..from.rec }, phase: to.phase, ..from }
    &&& to.rec.block.guest() == spec::vlapic_access(
        a.rec.block.guest(),
        a.access,
        a.outcome,
        a.gpr,
        a.len,
    )
    &&& spec::access_answered(a.rec.block, to.rec.block, a.access, a.outcome, a.gpr, a.len)
}

/// Step `step`, if it's an access to the xAPIC page, served the MOV that hv fetched on the CPU and
/// after the runs of guests that `now` gives (`Accessed::at`): the run's, right after the exit that
/// it's at.
pub open spec fn dated<B: ControlBlock>(step: Step<B>, now: (CpuId, nat)) -> bool {
    step matches Step::Accessed(a) ==> (a.access is PageRead || a.access is PageWrite ==> a.at
        == now)
}

/// The exit at point `from` is a stage B VP's HLT, which hv completed at `to` as `h` says, from the
/// record that the entry left, and on which hv decided as `d` says, with the run page's PIC vector.
/// hv does it once, and it calls for the decision's stop (`HaltHeld::stop`).
pub open spec fn halted<B: ControlBlock>(
    h: Halting<B>,
    d: HaltHeld,
    from: Point<B>,
    to: Point<B>,
) -> bool {
    &&& from.rec.apic
    &&& from.phase matches Phase::Exited { info, held, carried, did } && {
        &&& h.info == info && h.held == held
        &&& did.own.undone()
        &&& to.phase == Phase::Exited {
            info,
            held,
            carried,
            did: Did { own: Own::done(d.stop()), ..did },
        }
    }
    &&& h.info.exit is Hlt
    &&& h.ran == from.rec
    &&& reports(h.info, h.report())
    &&& h.info.exit.described(h.report())
    &&& child_guest(h.ran)
    &&& to == Point { rec: h.rec, phase: to.phase, ..from }
    &&& d.ok(h.rec, from.left)
}

/// Exit `e` is the one at point `from`, with the record that the entry left and the delivery that
/// it held back, and the block's report describes it for hv-spec (`reports`, `Exit::described`). hv
/// leaves the VP at `to` with the record that `e` says, and loses no delivery (`none_lost`). hv didn't
/// do the exit's work before (`Own`), so this is all that it did.
pub open spec fn exited<B: ControlBlock>(e: Exited<B>, from: Point<B>, to: Point<B>) -> bool {
    &&& from.phase matches Phase::Exited { info, held, did, .. } && {
        &&& e.info == info && e.held == held
        &&& !(did.own is Done || did.own is Faulted)
    }
    &&& e.info.wf() && reports(e.info, e.report()) && e.info.exit.described(e.report())
    &&& none_lost(from, e.rec)
    &&& e.ran == from.rec
    &&& to == Point { rec: e.rec, left: from.left, phase: Phase::Out }
}

/// Exit `e` may be a stage B VP's access to its xAPIC page, which `page::page_exit` takes: a nested
/// fault of the final translation, without a reserved bit in the tables.
pub open spec fn may_be_page(e: Exit) -> bool {
    e matches Exit::NestedFault { final_translation: true, reserved: false, .. }
}

/// Exit `e` is one for which hv may have nothing to do for the VP, so that the VP just runs on: an
/// NMI, which hv serves for the CPU (`Host::nmi`), one of a window that isn't the VMM's (`vmms`),
/// an INIT, or a nested fault that the partition's tables no longer cause. Nothing here shows that
/// they don't, which is the host's word (`Host::spurious`).
pub open spec fn passes(e: Exit, vmms: bool) -> bool {
    ||| e is Nmi || of_window(e) && !vmms || e is TimerExpired
    ||| e is Init || e is NestedFault
}

/// hv finished the exit at point `from`, once it did its work for it under a stage B VP's lock (`Own`), and
/// leaves the VP at `to` as the work left it, but for the delivery to redo, as at every exit that hv
/// handles itself (`child::concluded`), and the #GP(0) of an access that faults (`Own::handled`). So
/// nothing else of the VP changed since, or, where hv knows only that the vLAPIC claims the page, since
/// the exit. It loses no delivery, and marks the PIC's (`none_lost`), and the run goes on, or ends for
/// `stop` (`Own::leads`).
pub open spec fn finished<B: ControlBlock>(
    stop: Option<Stop>,
    from: Point<B>,
    to: Point<B>,
) -> bool {
    &&& from.rec.apic
    &&& from.phase matches Phase::Exited { info, held, did, .. } && {
        let rec = Record { redo_pic: from.rec.redo_pic, ..to.rec };
        &&& concluded(from.rec, rec, info, held, did.own.handled())
        &&& did.own.leads(stop)
    }
    &&& none_lost(from, to.rec)
    &&& to.left == from.left
    &&& to.phase is Out
}

/// hv stops the machine for `stop` at point `from`: at an exit that's `fatal`, or where a machine check
/// failed the entry that it planned, or had the backend give up its exit (`Processor::given_up`), the
/// entry's (`entry`).
pub open spec fn halts<B: ControlBlock>(stop: Stop, entry: bool, from: Point<B>) -> bool {
    match from.phase {
        Phase::Out => false,
        Phase::Planned { .. } => stop is MachineCheck && entry,
        Phase::Exited { info, .. } => fatal(info.exit, stop) && !entry,
    }
}

/// hv returns the CPU to the root at point `from`, out of an entry or before one that it planned ran
/// anything, and leaves the VP at `to`: with the entry's injection as its delivery to redo
/// (`requeued`), and with a control block that took at most the entry's plan and TSC offset
/// (`replanned`).
pub open spec fn yielded<B: ControlBlock>(from: Point<B>, to: Point<B>) -> bool {
    let rec = match from.phase {
        Phase::Planned { plan, carried, .. } => requeued(from.rec, plan.inject, carried is Some),
        _ => from.rec,
    };
    &&& !(from.phase is Exited)
    &&& to.rec == Record { block: to.rec.block, ..rec }
    &&& to.rec.block == rec.block || replanned(rec.block.guest(), to.rec.block.guest())
    &&& to.left == from.left
    &&& to.phase is Out
}

/// hv's checks refused the entry that hv planned at point `from` (`enter_planned`), and hv leaves the
/// VP at `to` as it does where it returns on its own (`yielded`): active, for hv-spec, and with a
/// control block that the record's view gives back (`determined`).
pub open spec fn refused<B: ControlBlock>(from: Point<B>, to: Point<B>) -> bool {
    let g = to.rec.block.guest();
    &&& from.phase is Planned && yielded(from, to)
    &&& g.activity@ is Active && determined(g, B::spec_fixed())
}

/// The steps of a VP's run, from the point where it started (`start`), on the CPU that `on` names,
/// which had made `on.1` runs of guests then (`Processor::runs`), after the writes of the VP's slot's
/// event words that its dispatch made before it (`written`): each step with the point that it leads
/// to.
pub struct Steps<B> {
    pub start: Point<B>,
    pub on: (CpuId, nat),
    pub written: Seq<Write>,
    pub steps: Seq<(Step<B>, Point<B>)>,
}

impl<B: ControlBlock> Steps<B> {
    /// The point that step `i` starts from: where the one before it ended, or the run's start.
    pub closed spec fn at(self, i: int) -> Point<B> {
        if i == 0 {
            self.start
        } else {
            self.steps[i - 1].1
        }
    }

    /// The point that the run started from.
    pub closed spec fn first(self) -> Point<B> {
        self.start
    }

    /// The CPU that the run is on, and how many runs of guests it had made as the run started.
    pub closed spec fn on(self) -> (CpuId, nat) {
        self.on
    }

    /// The CPU that the run is on, and how many runs of guests it has made by the end of these
    /// steps: those before the run, and its entries' (`runs_of`).
    pub open spec fn now(self) -> (CpuId, nat) {
        (self.on().0, self.on().1 + runs_of(self.entries()))
    }

    /// The steps before step `i`.
    pub closed spec fn before(self, i: int) -> Self {
        Steps { steps: self.steps.take(i), ..self }
    }

    /// The calls that hv has to make of its host for the steps, in their order (`Step::calls`).
    pub closed spec fn calls(self) -> Seq<Call>
        decreases self.steps.len(),
    {
        if self.steps.len() == 0 {
            Seq::empty()
        } else {
            self.steps.last().0.calls((Steps { steps: self.steps.drop_last(), ..self }).calls())
        }
    }

    /// The writes of the VP's slot's event words that its dispatch made before the run, and then the
    /// ones that hv has to make for the steps, in their order (`Step::writes`).
    pub closed spec fn writes(self) -> Seq<Write>
        decreases self.steps.len(),
    {
        if self.steps.len() == 0 {
            self.written
        } else {
            self.steps.last().0.writes((Steps { steps: self.steps.drop_last(), ..self }).writes())
        }
    }

    /// The entries that ran the VP, in their order (`Step::entries`).
    pub closed spec fn entries(self) -> Seq<Entered>
        decreases self.steps.len(),
    {
        let n = self.steps.len();
        if n == 0 {
            Seq::empty()
        } else {
            let (step, to) = self.steps.last();
            let before = (Steps { steps: self.steps.drop_last(), ..self }).entries();
            step.entries(self.at(n - 1), to, before)
        }
    }

    /// The run's first `i` steps, which lead to its point `i`.
    pub open spec fn upto(self, i: int) -> Self {
        Steps { steps: self.steps.take(i), ..self }
    }

    /// The run started where `old` did, after the same writes of its dispatch, and hv has to make no
    /// call for these steps beyond `old`'s, and entered the VP in none of them.
    pub open spec fn quiet_since(self, old: Self) -> bool {
        &&& self.first() == old.first()
        &&& self.on() == old.on()
        &&& self.written == old.written
        &&& self.calls() == old.calls()
        &&& self.entries() == old.entries()
    }

    /// The run's last step says that the gate held its entry back (`Reach::Gated`).
    pub closed spec fn gated(self) -> bool {
        self.steps.len() > 0 && self.steps.last().0 matches Step::Yield(_, Reach::Gated)
    }

    /// The run's last step says that hv's checks refused its entry (`Step::Refused`).
    pub closed spec fn refused(self) -> bool {
        self.steps.len() > 0 && self.steps.last().0 is Refused
    }

    /// The record of the point where the run is.
    pub closed spec fn rec(self) -> Record<B> {
        self.at(self.steps.len() as int).rec
    }

    /// What hv did so far at the exit where the run is.
    pub closed spec fn did(self) -> Did {
        match self.at(self.steps.len() as int).phase {
            Phase::Exited { did, .. } => did,
            _ => Did::nothing(false),
        }
    }

    /// Since the steps `old`, hv gave back `events` at the exit where the run is, and did nothing else of
    /// `Did` there.
    pub open spec fn gave(self, old: Self, events: Set<Injection>) -> bool {
        &&& self.did().pic == old.did().pic
        &&& self.did().vmms == old.did().vmms
        &&& self.did().asked == old.did().asked
        &&& self.did().back =~= old.did().back.union(events)
    }

    /// hv's work for exit `info`, where the run is, whose entry held back `held`, is all that hv did there but
    /// for the exit's end, which leaves the VP with record `rec`, up to the PIC's mark (`finished`), and the
    /// run goes on (`r` is none), or ends with `r`'s stop, as that work has it.
    pub open spec fn finishes(
        self,
        rec: Record<B>,
        info: ExitInfo,
        held: Option<Injection>,
        r: Option<(Stop, bool)>,
    ) -> bool {
        let own = self.did().own;
        &&& concluded(self.rec(), rec, info, held, own.handled())
        &&& own.leads(
            match r {
                Some((stop, _)) => Some(stop),
                None => None,
            },
        )
    }

    /// The run is at an exit whose entry carried the PIC's vector `carried`.
    pub closed spec fn exiting(self, carried: Option<u8>) -> bool {
        let p = self.at(self.steps.len() as int);
        &&& self.ends(p.rec, p.left, p.phase, None)
        &&& p.phase matches Phase::Exited { carried: c, .. } && c == carried
    }

    /// The run is at exit `info`, which hv handles, with record `rec` and the run page's PIC vector
    /// `left`, and its entry held back `held` and carried the PIC's vector `carried`.
    pub open spec fn at_exit(
        self,
        rec: Record<B>,
        left: Option<u8>,
        info: ExitInfo,
        held: Option<Injection>,
        carried: Option<u8>,
    ) -> bool {
        &&& self.rec() == rec
        &&& self.exiting(carried)
        &&& self.ends(rec, left, Phase::Exited { info, held, carried, did: self.did() }, None)
    }

    /// These are the steps `old`, and perhaps some that gave back deliveries, which left the run at the
    /// exit where it is, whose entry carried the PIC's vector `carried`.
    pub open spec fn still(self, old: Self, carried: Option<u8>) -> bool {
        &&& self.exiting(carried)
        &&& self.quiet_since(old)
        &&& self.rec() == old.rec()
        &&& self.did().own == old.did().own
        &&& forall|rec: Record<B>, left: Option<u8>, info: ExitInfo, held: Option<Injection>|
         #[trigger]
            old.at_exit(rec, left, info, held, carried) ==> self.at_exit(
                rec,
                left,
                info,
                held,
                carried,
            )
    }

    /// Step `i`'s fact holds from the point where the one before it ended, it ends the run only if
    /// it's the last one, and if it's an access to the xAPIC page, it names the CPU's runs right
    /// before it (`dated`). Opaque, so that a query with the run's list in it unfolds only the steps
    /// that it asks for.
    #[verifier::opaque]
    spec fn step_ok(self, i: int) -> bool {
        &&& self.steps[i].0.ok(self.at(i), self.steps[i].1)
        &&& i + 1 < self.steps.len() ==> self.steps[i].0.stop() is None
        &&& dated(self.steps[i].0, self.before(i).now())
    }

    /// Each step is right (`step_ok`).
    spec fn ok(self) -> bool {
        forall|i: int| 0 <= i < self.steps.len() ==> #[trigger] self.step_ok(i)
    }

    /// The run's steps are right (`Steps::ok`), and lead to the point with record `rec`, the run
    /// page's PIC vector `left`, and phase `phase`. `stop` is the last step's, or none if the run goes
    /// on. It's closed, and takes the point's parts, so that the run, which only hands it on, neither
    /// unfolds it nor compares records.
    pub closed spec fn ends(
        self,
        rec: Record<B>,
        left: Option<u8>,
        phase: Phase,
        stop: Option<Stop>,
    ) -> bool {
        &&& self.ok()
        &&& self.at(self.steps.len() as int) == Point { rec, left, phase }
        &&& stop == if self.steps.len() == 0 {
            None
        } else {
            self.steps.last().0.stop()
        }
    }

    /// A run that starts with record `rec` and the run page's PIC vector `left`, on the CPU and
    /// after the runs that `on` gives, and after the writes `written` of the VP's slot's event words,
    /// before its first step.
    pub proof fn begin(
        rec: Record<B>,
        left: Option<u8>,
        on: (CpuId, nat),
        written: Seq<Write>,
    ) -> (r: Self)
        ensures
            r.ends(rec, left, Phase::Out, None),
            r.first() == (Point { rec, left, phase: Phase::Out }),
            r.on() == on,
            r.written == written,
            r.calls() == Seq::<Call>::empty(),
            r.writes() == written,
            r.entries() == Seq::<Entered>::empty(),
    {
        Steps { start: Point { rec, left, phase: Phase::Out }, on, written, steps: Seq::empty() }
    }

    /// Steps `r`, which are these with `step` added, ask for the calls and the writes of these and then
    /// the step's, and their last step is `step`. Apart from `add`, so that its query doesn't unfold
    /// the calls.
    proof fn lemma_calls(self, r: Self, step: Step<B>, to: Point<B>)
        requires
            r.steps == self.steps.push((step, to)),
            r.start == self.start,
            r.on == self.on,
            r.written == self.written,
        ensures
            r.calls() == step.calls(self.calls()),
            r.writes() == step.writes(self.writes()),
            r.gated() == (step matches Step::Yield(_, Reach::Gated)),
            r.refused() == step is Refused,
    {
        hide(Step::calls);
        hide(Step::writes);
        assert(r.steps.drop_last() =~= self.steps);
    }

    /// Steps `r`, which are these with `step` added, have the entries of these, and then the step's, which
    /// leads from the point where these end. Apart from `add`, as `lemma_calls` is.
    proof fn lemma_entries(self, r: Self, step: Step<B>, to: Point<B>)
        requires
            r.steps == self.steps.push((step, to)),
            r.start == self.start,
            r.on == self.on,
            r.written == self.written,
        ensures
            r.entries() == step.entries(self.at(self.steps.len() as int), to, self.entries()),
    {
        assert(r.steps.drop_last() =~= self.steps);
        assert(r.at(self.steps.len() as int) == self.at(self.steps.len() as int));
    }

    /// Step `i` of steps `r`, which are these with `step` added, is right (`step_ok`). Apart from
    /// `push`, which needs it of each one.
    proof fn lemma_step_ok(self, r: Self, step: Step<B>, to: Point<B>, i: int)
        requires
            self.ok(),
            0 < self.steps.len() ==> self.steps.last().0.stop() is None,
            step.ok(self.at(self.steps.len() as int), to),
            dated(step, self.now()),
            r.steps == self.steps.push((step, to)),
            r.start == self.start,
            r.on == self.on,
            r.written == self.written,
            0 <= i < r.steps.len(),
        ensures
            r.step_ok(i),
    {
        reveal(Steps::step_ok);
        assert(r.at(i) == self.at(i));
        if i < self.steps.len() {
            assert(self.step_ok(i));
            assert(self.steps[i] == r.steps[i]);
            assert(r.steps.take(i) =~= self.steps.take(i));
            assert(r.before(i) == self.before(i));
        } else {
            assert(r.steps.take(i) =~= self.steps);
            assert(r.before(i) == self);
        }
    }

    /// `add`, but for the calls that the step asks for, and its entry. Apart from it, so that this query
    /// doesn't have them.
    proof fn push(
        self,
        rec: Record<B>,
        left: Option<u8>,
        phase: Phase,
        step: Step<B>,
        to: Point<B>,
    ) -> (r: Self)
        requires
            self.ends(rec, left, phase, None),
            step.ok(Point { rec, left, phase }, to),
            dated(step, self.now()),
        ensures
            r.steps == self.steps.push((step, to)),
            r.start == self.start,
            r.on == self.on,
            r.written == self.written,
            r.first() == self.first(),
            r.ends(to.rec, to.left, to.phase, step.stop()),
            r.rec() == to.rec,
            step.stop() is None ==> (to.phase matches Phase::Exited { info, held, carried, did }
                ==> {
                &&& r.at_exit(to.rec, to.left, info, held, carried)
                &&& r.did() == did
            }),
    {
        let r = Steps {
            start: self.start,
            on: self.on,
            written: self.written,
            steps: self.steps.push((step, to)),
        };
        assert forall|i: int| 0 <= i < r.steps.len() implies #[trigger] r.step_ok(i) by {
            self.lemma_step_ok(r, step, to, i);
        }
        r
    }

    /// Adds `step`, which leads from the point where the run is, with record `rec`, vector `left`, and
    /// phase `phase`, to point `to`, as the step's fact says (`Step::ok`).
    pub proof fn add(
        self,
        rec: Record<B>,
        left: Option<u8>,
        phase: Phase,
        step: Step<B>,
        to: Point<B>,
    ) -> (r: Self)
        requires
            self.ends(rec, left, phase, None),
            step.ok(Point { rec, left, phase }, to),
            dated(step, self.now()),
        ensures
            r.first() == self.first(),
            r.on() == self.on(),
            r.written == self.written,
            r.calls() == step.calls(self.calls()),
            r.writes() == step.writes(self.writes()),
            r.entries() == step.entries(Point { rec, left, phase }, to, self.entries()),
            r.gated() == (step matches Step::Yield(_, Reach::Gated)),
            r.refused() == step is Refused,
            r.ends(to.rec, to.left, to.phase, step.stop()),
            r.rec() == to.rec,
            step.stop() is None ==> (to.phase matches Phase::Exited { info, held, carried, did }
                ==> {
                &&& r.at_exit(to.rec, to.left, info, held, carried)
                &&& r.did() == did
            }),
    {
        let r = self.push(rec, left, phase, step, to);
        self.lemma_calls(r, step, to);
        self.lemma_entries(r, step, to);
        r
    }

    /// What the list's end says of it (`ends`): it starts at `first`, each step's fact holds from the
    /// point where the one before it ended, only the last one ends the run, with `stop`, and the last
    /// point is the end's.
    pub proof fn lemma_steps(
        self,
        rec: Record<B>,
        left: Option<u8>,
        phase: Phase,
        stop: Option<Stop>,
    )
        requires
            self.ends(rec, left, phase, stop),
        ensures
            self.at(0) == self.first(),
            self.at(self.steps.len() as int) == (Point { rec, left, phase }),
            forall|i: int|
                0 <= i < self.steps.len() ==> {
                    let (step, to) = #[trigger] self.steps[i];
                    &&& step.ok(self.at(i), to)
                    &&& self.at(i + 1) == to
                    &&& i + 1 < self.steps.len() ==> step.stop() is None
                    &&& i + 1 == self.steps.len() ==> step.stop() == stop
                    &&& dated(step, self.before(i).now())
                },
    {
        assert forall|i: int| 0 <= i < self.steps.len() implies {
            let (step, to) = #[trigger] self.steps[i];
            &&& step.ok(self.at(i), to)
            &&& self.at(i + 1) == to
            &&& i + 1 < self.steps.len() ==> step.stop() is None
            &&& i + 1 == self.steps.len() ==> step.stop() == stop
            &&& dated(step, self.before(i).now())
        } by {
            reveal(Steps::step_ok);
            assert(self.step_ok(i));
        }
    }

    /// The entries of the run's first `i` steps (`upto`) are the first ones of the run's. Step `i`
    /// then adds its own, if it's one that ran the VP.
    pub proof fn lemma_upto(self, i: int)
        requires
            0 <= i <= self.steps.len(),
        ensures
            self.upto(0).entries() == Seq::<Entered>::empty(),
            self.upto(i).entries().is_prefix_of(self.entries()),
            i < self.steps.len() ==> self.upto(i + 1).entries() == self.steps[i].0.entries(
                self.at(i),
                self.steps[i].1,
                self.upto(i).entries(),
            ),
        decreases self.steps.len() - i,
    {
        if i == self.steps.len() {
            assert(self.upto(i).steps =~= self.steps);
        } else {
            let next = self.upto(i + 1);
            assert(next.steps.drop_last() =~= self.upto(i).steps);
            assert(next.at(i) == self.at(i));
            self.lemma_upto(i + 1);
            assert(self.upto(i).entries().is_prefix_of(next.entries()));
        }
    }

    /// Adds that hv asked the host, at exit `info`, where the run is, with record `rec` and the run
    /// page's PIC vector `left`, whose entry held back `held` and carried the PIC's vector `carried`,
    /// what decides where the exit goes, and it answered as `a` says.
    pub proof fn ask(
        self,
        a: Asked,
        rec: Record<B>,
        left: Option<u8>,
        info: ExitInfo,
        held: Option<Injection>,
        carried: Option<u8>,
    ) -> (r: Self)
        requires
            self.at_exit(rec, left, info, held, carried),
            self.did() == Did::nothing(self.did().vmms),
            a.exit == info.exit,
            a.apic == rec.apic,
            a.of(rec.block.guest()),
        ensures
            r.first() == self.first(),
            r.on() == self.on(),
            r.written == self.written,
            r.calls() == a.calls(self.calls()),
            r.writes() == self.writes(),
            r.entries() == self.entries(),
            r.at_exit(rec, left, info, held, carried),
            r.did() == (Did { asked: Some(a), ..self.did() }),
    {
        let did = self.did();
        let phase = Phase::Exited { info, held, carried, did };
        let to = Point {
            rec,
            left,
            phase: Phase::Exited { info, held, carried, did: Did { asked: Some(a), ..did } },
        };
        assert(dated(Step::<B>::Asked(a), self.now()));
        self.add(rec, left, phase, Step::Asked(a), to)
    }

    /// Adds that hv gave back to a stage B VP's APIC side the delivery that `u` says, at an exit whose
    /// entry carried the PIC's vector that `u` names.
    pub proof fn untake(self, u: Untaken) -> (r: Self)
        requires
            u.ok(),
            self.rec().apic,
            self.exiting(u.carried),
        ensures
            r.still(self, u.carried),
            r.writes() == self.writes().push(Write::Side(u.found, u.left)),
            r.did() == (Did { back: self.did().back.insert(u.injection), ..self.did() }),
    {
        let p = self.at(self.steps.len() as int);
        if let Phase::Exited { info, held, carried, did } = p.phase {
            let did = Did { back: did.back.insert(u.injection), ..did };
            let phase = Phase::Exited { info, held, carried, did };
            assert(dated(Step::<B>::Untaken(u), self.now()));
            self.add(p.rec, p.left, p.phase, Step::Untaken(u), Point { phase, ..p })
        } else {
            self
        }
    }

    /// Adds that hv gave back to a stage A VP's slot the delivery that `g` says, at an exit whose entry
    /// carried the PIC's vector that `g` names.
    pub proof fn give(self, g: Given) -> (r: Self)
        requires
            g.ok(),
            !self.rec().apic,
            self.exiting(g.carried),
        ensures
            r.still(self, g.carried),
            r.writes() == self.writes().push(Write::Give(g.injection, g.found, g.left)),
            r.did() == (Did { back: self.did().back.insert(g.injection), ..self.did() }),
    {
        let p = self.at(self.steps.len() as int);
        if let Phase::Exited { info, held, carried, did } = p.phase {
            let did = Did { back: did.back.insert(g.injection), ..did };
            let phase = Phase::Exited { info, held, carried, did };
            assert(dated(Step::<B>::Given(g), self.now()));
            self.add(p.rec, p.left, p.phase, Step::Given(g), Point { phase, ..p })
        } else {
            self
        }
    }
}

} // verus!
