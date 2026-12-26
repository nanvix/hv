// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the run path does after each exit that defines the save area (V10; docs/architecture/
//! svm-control-blocks.md, "Exits"; svm-events-and-paging.md, "Events without virtual NMIs"), once
//! it has taken the VP's IA32_SPEC_CTRL back and settled the save area (`Block::settle`).
//! `Block::route`:
//! - takes in what the exit left of the guest's events (`Block::note_exit`), with the instruction
//!   that raised a software event whose delivery it interrupted;
//! - ends the entry's step (`step::finish`), whose catch goes where it would have gone without it;
//! - takes the run path's own exits: the NMI of its kick for an NMI window, which is the window's
//!   if it's open, and IRET's while hv tracks a blocked NMI, which it steps over (`step::arm`);
//! - decodes the others (`exits::decode`), enters again after a child's SMI, and completes the
//!   instructions that VMX would have run natively, raising or delivering what they would have
//!   (`exits::insn`): a fault that the block intercepts is its exception exit, since EVENTINJ
//!   skips the exception intercepts, and another goes to the guest.
//!
//! An event whose delivery an exit that the interface doesn't see interrupted goes into the plan
//! again, so the next entry delivers it. The run path reports an exit only where the block allows
//! it (`Guest::allows_exit`), which it checks without trusting the processor to honor the block's
//! intercepts, and otherwise puts back the state from before the entry, as it does for what it
//! can't take in: an intercepted #DF, whose saved RIP is undefined; a software event whose
//! instruction doesn't raise it; an instruction that v0 doesn't support; or an exit that both
//! interrupted a delivery and needs another.

use hv_guest::fetch::Fetched;
use hv_hwspec::insn::Mode;
use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::{VMEXIT_EXCP0, VMEXIT_IOIO, VMEXIT_IRET, VMEXIT_NMI};
#[cfg(verus_keep_ghost)]
use hv_hwspec::svm::exit::{rip_defined, save_defined};
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::event::spec::cut_len as cut_len_spec;
#[cfg(verus_keep_ghost)]
use hv_virt::event::spec::len_fits;
use hv_virt::event::{Injection, cut_len};
use hv_virt::exit::{Exit, ExitInfo};
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

use super::Block;
use super::events::insn_matches;
#[cfg(verus_keep_ghost)]
use super::events::proofs::lemma_exit_vectoring;
#[cfg(verus_keep_ghost)]
use super::events::spec::{exit_vectoring, rewinds, window_open};
#[cfg(verus_keep_ghost)]
use crate::block::complete::mode;
use crate::decode::decode;
use crate::exits::cr::Access;
#[cfg(verus_keep_ghost)]
use crate::exits::decode::spec::decode as decode_spec;
use crate::exits::decode::{Decoded, decode as decode_exit};
use crate::exits::insn::Step;
#[cfg(verus_keep_ghost)]
use crate::exits::spec::handled;
use crate::exits::{Handled, insn};
use crate::processor::refused::{Refusal, Refused};
use crate::step::{self, Armed, Finished};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The exit of an intercepted #DF, whose saved RIP the APM leaves undefined (§15.12.9), as
/// hv-hwspec's `exit::rip_defined` says: the events' records read RIP, so the run path puts back
/// the state from before the entry, and a guest that took a #DF is going down anyway.
const DOUBLE_FAULT: u64 = VMEXIT_EXCP0 + 8;

/// What the run path does after an exit (`Block::route`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    /// `enter` returns the interface's exit.
    Report(ExitInfo),
    /// The run path enters the guest again, after a gate check and the entry checks, with what the
    /// block now plans, kicking its own CPU for an NMI window only if `kick`: an event that the
    /// window's own NMI cut short goes without, so that the window waits for that run's exit.
    Again { kick: bool },
    /// The run path enters again with step `Armed` over the IRET that ends a blocked NMI.
    Step(Armed),
    /// The run path puts back the state from before the entry, calls the entry's step off, and
    /// reports an unsupported exit.
    PutBack,
}

/// What `Block::route` read of the last exit that it routed, which the block keeps for the run's
/// end (`Block::spec_routed`), and where it routed it, for which exit it reports (`spec::source`):
/// the VMCB's EXITCODE, EXITINFO1, and EXITINFO2, the guest's DR6 as the exit left it, whether the
/// entry kicked its own CPU for an NMI window, and whether that window is open
/// (`events::spec::window_open`); and, from the guest and the bytes at its RIP,
/// what the backend makes of an intercepted instruction (`exits::insn::spec::step`), what hv does
/// with an access to a control register (`exits::cr::spec::access`), ECX, which names an MSR,
/// whether the MSR's hook raises #GP(0) for the access (`exits::msr::spec::raises`), and the guest
/// that `route` left (`guest`). `route` alone writes these, but at its start, the run clears the
/// route and keeps the guest that it starts with in `guest`; the run's end goes in `end`.
pub ghost struct Routed {
    pub code: u64,
    pub info1: u64,
    pub info2: u64,
    /// The VMCB's control area as the exit left it, of which `route` reads EXITINTINFO and the
    /// interrupt shadow, too.
    pub control: hv_hwspec::svm::vmcb::Control,
    pub dr6: u64,
    pub kicked: bool,
    pub window: bool,
    pub step: Step,
    pub access: Access,
    pub ecx: u32,
    pub raised: bool,
    // Plain builds compile the record, but leave out `hv_virt::guest::spec`.
    #[cfg(verus_keep_ghost)]
    pub guest: Guest,
    pub route: Route,
    pub end: End,
}

/// How far the run that last entered the block got (`Routed::end`), for the exits that hv-svm
/// makes itself (`processor::spec::made`). Each is written where the run gets there, and the
/// reasons to give up only with their evidence (`Runner::give_up`).
pub ghost enum End {
    /// The run started (`Runner::run`) and routed no exit yet.
    Started,
    /// `route` routed an exit.
    Routed,
    /// The run gave up on the exit that `route` routed last, for this reason.
    Refused(Refusal),
    /// A VMRUN broke, with this exit code in the VMCB (`Ran::Broken`), as the run found it.
    Broken(u64, Broke),
    /// The block failed the entry checks once the run had taken the guest's pending #DB.
    Debug,
    /// The gate held back a VMRUN (`Ran::Gated`), or hv's wiring didn't let the guest run again
    /// (`Reentry::reenter`).
    Held,
}

/// What the run found of a VMRUN that broke (`End::Broken`): its exit code alone, VMEXIT_SHUTDOWN
/// or VMEXIT_INVALID (`Code`); the VP's IA32_SPEC_CTRL that the run left, `taken`, with a bit
/// outside the block's, `bits` (`Block::conclude_switch`); or the guest's CR0 and CR4 that the run
/// left, whose bits that hv owns (`cr0_mask`, `cr4_mask`) aren't as they were before it (`was_cr0`,
/// `was_cr4`; `Block::settle`).
pub ghost enum Broke {
    Code,
    SpecCtrl { taken: u64, bits: u64 },
    Owned { cr0: u64, cr4: u64, was_cr0: u64, was_cr4: u64, cr0_mask: u64, cr4_mask: u64 },
}

impl Block {
    /// Whether `route` reads the bytes at the guest's RIP after the block's exit, which the run
    /// path then fetches (`fetch::fetch`): for the instruction that raised a software event whose
    /// delivery the exit interrupted, the IRET that a step runs over, or an intercepted
    /// instruction, INT3's and INTO's exceptions among them, but a one-byte IN or OUT, which has
    /// nothing before its opcode for the IOIO exit's LOCK check to read (`exits::insn`). Otherwise
    /// it passes none.
    pub fn needs_bytes(&self) -> (r: bool)
        ensures
            r == spec::needs_bytes(*self),
    {
        proof {
            use_type_invariant(self);
        }
        let c = &ptr_ref(self.vmcb, Tracked(self.perm.borrow())).control;
        let (code, info1, info2, events) = (
            c.exit_code,
            c.exit_info1,
            c.exit_info2,
            c.exit_int_info,
        );
        if code == DOUBLE_FAULT {
            return false;
        }
        let decoded = decode_exit(code, info1, info2, self.reg(Reg::Dr6));
        let one_byte_io = code == VMEXIT_IOIO && self.next_len(info2) == 1;
        self.needs_insn(events) || code == VMEXIT_IRET || (matches!(decoded, Decoded::Instruction)
            && !one_byte_io)
    }

    /// The length of the instruction at the guest's RIP whose next RIP is `next`, as an IOIO exit's
    /// EXITINFO2 gives it: their difference, wrapped at 64 bits in 64-bit code, and at EIP's 32
    /// elsewhere (`exits::insn::spec::next_len`).
    fn next_len(&self, next: u64) -> (l: u64)
        ensures
            l == insn::spec::next_len(mode(self.guest()), self.guest().reg(Reg::Rip), next),
    {
        let rip = self.reg(Reg::Rip);
        let diff = if next >= rip {
            next - rip
        } else {
            next + (u64::MAX - rip) + 1
        };
        match self.mode() {
            Mode::Long => diff,
            Mode::Legacy { .. } => diff & 0xffff_ffff,
        }
    }

    /// Routes the block's exit, whose code the VMCB holds, with the bytes `bytes` at the guest's
    /// RIP where `needs_bytes` asks for them, on a processor with capabilities `caps`, after an entry
    /// that stepped the guest if `armed` (`spec::routed`): every route but `PutBack` leaves the view
    /// as a run of the guest could (hv-virt's `ran`), but for what the plan injects next, and an
    /// exit that it reports is well formed, one that the block allows, and leaves no injection
    /// planned. The block keeps what it read of the exit, and the route (`spec_routed`), from which
    /// the exit that it reports comes (`spec::source`). It read the guest that the exit left, with RIP
    /// back where the exit cut a delivery short, and as the end of the entry's step leaves it
    /// (`spec::exited`), which keeps the registers but for RIP, TF and DR6.BS (`spec::left`), with
    /// the block's own bits of IA32_EFER (`Block::efer_bits`). An exit that it reports ends the
    /// entry's step, and isn't the step's own (`spec::stepped`), it leaves exactly the guest that the
    /// exit left (`spec::reported`), and its report hands back exactly the event that the exit cut
    /// short (`spec::cut`). An exit that it takes back into the guest is one that it may, and it leaves
    /// exactly the guest that goes back in (`spec::taken_back`).
    pub fn route(&mut self, caps: &SvmCaps, armed: Option<Armed>, bytes: &[u8]) -> (r: Route)
        requires
            save_defined(old(self).page().control.exit_code),
            bytes.len() <= 15,
        ensures
            spec::kept(*old(self), *final(self)),
            spec::routed(old(self).guest(), *final(self), r),
            !(armed matches Some(a) && a.iret) ==> spec::holds_nmi(
                spec::nmi_owed(old(self).guest()),
                *final(self),
                r,
            ),
            r matches Route::Report(info) ==> final(self).exit_report() == info.exit.encoded(
                spec::report(
                    exit_vectoring(
                        old(self).guest(),
                        old(self).entry_rip(),
                        old(self).page().save.rip,
                        old(self).page().control.exit_int_info,
                    ),
                    info.insn_len,
                ),
            ),
            r is Report ==> exists|b: Block|
                #![trigger ran(old(self).guest(), b.guest())]
                {
                    &&& ran(old(self).guest(), b.guest())
                    &&& spec::left(old(self).guest(), b.guest())
                    &&& b.efer_bits() == old(self).efer_bits()
                    &&& b.guest() == spec::exited(*old(self), armed)
                    &&& final(self).spec_routed() == (Routed {
                        guest: final(self).guest(),
                        control: old(self).page()@.control,
                        ..spec::read(
                            b,
                            (
                                old(self).page().control.exit_code,
                                old(self).page().control.exit_info1,
                                old(self).page().control.exit_info2,
                            ),
                            bytes@,
                            *caps,
                            old(self).spec_kicked(),
                            r,
                        )
                    })
                },
            r is Again || r is Step ==> spec::taken_back(
                *old(self),
                armed,
                bytes@,
                *caps,
                r,
                final(self).guest(),
            ),
            r is Report ==> spec::stepped(*old(self), armed),
            r is Report ==> spec::raised(
                *old(self),
                old(self).page().control.exit_int_info,
                bytes@,
            ),
            r matches Route::Report(info) ==> info.interrupted == spec::cut(
                *old(self),
                old(self).page().control.exit_int_info,
                bytes@,
            ),
            r matches Route::Report(info) ==> spec::reported(
                spec::exited(*old(self), armed),
                info.interrupted,
                final(self).guest(),
            ),
            r is Report ==> final(self).spec_routed().ecx == old(self).guest().reg(
                Reg::Gpr(1),
            ) as u32,
            final(self).spec_routed().route == r,
            final(self).spec_routed().guest == final(self).guest(),
            final(self).spec_routed().end is Routed,
            final(self).spec_routed().code == old(self).page().control.exit_code,
            final(self).spec_routed().info1 == old(self).page().control.exit_info1,
            final(self).spec_routed().info2 == old(self).page().control.exit_info2,
            final(self).spec_routed().control == old(self).page()@.control,
            r matches Route::Report(info) ==> spec::source(final(self).spec_routed(), info),
    {
        let ghost b0 = *self;
        let (r, Ghost(b1)) = self.follow(caps, armed, bytes);
        let ghost c = b0.page().control;
        let ghost t = spec::read(
            b1,
            (c.exit_code, c.exit_info1, c.exit_info2),
            bytes@,
            *caps,
            b0.spec_kicked(),
            r,
        );
        self.set_routed(Ghost(Routed { guest: self.guest(), control: b0.page()@.control, ..t }));
        proof {
            if r is Report {
                assert(ran(b0.guest(), b1.guest()));
                assert(b1.guest().reg(Reg::Gpr(1)) == b0.guest().reg(Reg::Gpr(1)));
            }
        }
        r
    }

    /// `route`'s pipeline. It returns the route, and the block as `exits::decode` and `exits::insn`
    /// read it, after the exit's events and the step, from which the exit that it reports comes
    /// (`spec::source`).
    fn follow(&mut self, caps: &SvmCaps, armed: Option<Armed>, bytes: &[u8]) -> (r: (
        Route,
        Ghost<Block>,
    ))
        requires
            save_defined(old(self).page().control.exit_code),
            bytes.len() <= 15,
        ensures
            spec::kept(*old(self), *final(self)),
            spec::routed(old(self).guest(), *final(self), r.0),
            !(armed matches Some(a) && a.iret) ==> spec::holds_nmi(
                spec::nmi_owed(old(self).guest()),
                *final(self),
                r.0,
            ),
            r.0 matches Route::Report(info) ==> final(self).exit_report() == info.exit.encoded(
                spec::report(
                    exit_vectoring(
                        old(self).guest(),
                        old(self).entry_rip(),
                        old(self).page().save.rip,
                        old(self).page().control.exit_int_info,
                    ),
                    info.insn_len,
                ),
            ),
            r.0 is Report ==> ran(old(self).guest(), r.1@.guest()),
            r.0 is Report ==> spec::left(old(self).guest(), r.1@.guest()),
            r.0 is Report ==> r.1@.efer_bits() == old(self).efer_bits(),
            r.0 is Report ==> r.1@.guest() == spec::exited(*old(self), armed),
            r.0 is Again || r.0 is Step ==> spec::taken_back(
                *old(self),
                armed,
                bytes@,
                *caps,
                r.0,
                final(self).guest(),
            ),
            r.0 is Report ==> spec::stepped(*old(self), armed),
            r.0 is Report ==> spec::raised(
                *old(self),
                old(self).page().control.exit_int_info,
                bytes@,
            ),
            r.0 matches Route::Report(info) ==> info.interrupted == spec::cut(
                *old(self),
                old(self).page().control.exit_int_info,
                bytes@,
            ),
            r.0 matches Route::Report(info) ==> spec::reported(
                spec::exited(*old(self), armed),
                info.interrupted,
                final(self).guest(),
            ),
            r.0 matches Route::Report(info) ==> spec::source(
                spec::read(
                    r.1@,
                    (
                        old(self).page().control.exit_code,
                        old(self).page().control.exit_info1,
                        old(self).page().control.exit_info2,
                    ),
                    bytes@,
                    *caps,
                    old(self).spec_kicked(),
                    r.0,
                ),
                info,
            ),
    {
        let ghost b0 = *self;
        proof {
            use_type_invariant(&*self);
        }
        let c = &ptr_ref(self.vmcb, Tracked(self.perm.borrow())).control;
        let (code, info1, info2, events) = (
            c.exit_code,
            c.exit_info1,
            c.exit_info2,
            c.exit_int_info,
        );
        if code == DOUBLE_FAULT {
            return (Route::PutBack, Ghost(b0));
        }
        let kicked = self.kicked();
        let i = match self.take_events(code, events, bytes) {
            Some(i) => i,
            None => return (Route::PutBack, Ghost(b0)),
        };
        let ghost v = exit_vectoring(b0.guest(), b0.entry_rip(), b0.page().save.rip, events);
        let f = match armed {
            Some(a) => {
                let ghost g1 = self.guest();
                let f = step::finish(self, a, code, info1, info2);
                proof {
                    assert(2u32 == 1u32 << 1u8) by (bit_vector);
                    proofs::lemma_ran_trans(b0.guest(), g1, self.guest());
                    if f is Exit {
                        proofs::lemma_finished_left(g1, a, code, info1, info2);
                        proofs::lemma_left_trans(b0.guest(), g1, self.guest());
                    }
                }
                f
            },
            None => Finished::Exit,
        };
        let ghost b1 = *self;
        let exit = (code, info1, info2);
        let r = self.decide(Ghost(b0), Ghost(v), caps, i, f, exit, kicked, bytes);
        proof {
            reveal(spec::taken_back);
            assert(r is Again || r is Step ==> spec::goes_back(
                b1,
                spec::ended(b0, armed),
                exit,
                b0.spec_kicked(),
                i,
                bytes@,
                *caps,
                r,
                self.guest(),
            ));
        }
        (r, Ghost(b1))
    }

    /// Picks the route of the exit with code, EXITINFO1, and EXITINFO2 `exit`, which interrupted the
    /// delivery of `i`, once the entry's step, if it stepped the guest, ended as `f` says
    /// (`step::finish`), with the bytes `bytes` at RIP, after an entry that kicked its own CPU if
    /// `kicked`: it takes what the step caught back into the guest, then hv's own exits (`own`), and
    /// leaves the others to `decoded`. A report holds the IDT-vectoring information and error code
    /// `v`, which report `i`.
    #[allow(clippy::too_many_arguments, reason = "the exit, its delivery, the step, and ghosts")]
    fn decide(
        &mut self,
        Ghost(b0): Ghost<Block>,
        Ghost(v): Ghost<(u32, u32)>,
        caps: &SvmCaps,
        i: Option<Injection>,
        f: Finished,
        exit: (u64, u64, u64),
        kicked: bool,
        bytes: &[u8],
    ) -> (r: Route)
        requires
            ran(b0.guest(), old(self).guest()),
            bytes.len() <= 15,
            spec::vectors(v, i),
            len_fits(b0.guest().injection) ==> len_fits(i),
            f matches Finished::Deliver(e) ==> len_fits(Some(e)),
            spec::step_caught(old(self).guest(), exit.0, f),
        ensures
            spec::kept(*old(self), *final(self)),
            spec::routed(b0.guest(), *final(self), r),
            spec::holds_nmi(
                old(self).guest().nmi_blocked || i == Some(Injection::Nmi),
                *final(self),
                r,
            ),
            r is Report ==> f is Exit,
            r matches Route::Report(info) ==> info.interrupted == i,
            r matches Route::Report(info) ==> spec::reported(
                old(self).guest(),
                info.interrupted,
                final(self).guest(),
            ),
            r matches Route::Report(info) ==> final(self).exit_report() == info.exit.encoded(
                spec::report(v, info.insn_len),
            ),
            r matches Route::Report(info) ==> spec::source(
                spec::read(*old(self), exit, bytes@, *caps, kicked, r),
                info,
            ),
            r is Again || r is Step ==> spec::goes_back(
                *old(self),
                f,
                exit,
                kicked,
                i,
                bytes@,
                *caps,
                r,
                final(self).guest(),
            ),
    {
        match f {
            Finished::Again => self.again(Ghost(b0), i, true),
            Finished::Deliver(e) => match i {
                None => self.again(Ghost(b0), Some(e), true),
                Some(_) => Route::PutBack,
            },
            Finished::Exit => match self.own(Ghost(b0), Ghost(v), i, exit.0, kicked, bytes) {
                Some(r) => r,
                None => self.decoded(Ghost(b0), Ghost(v), caps, i, exit, bytes),
            },
        }
    }

    /// Takes in what the exit with code `code` and EXITINTINFO `events` left of the guest's events
    /// (`note_exit`), with the instruction at RIP where the exit interrupted the delivery of a
    /// software event of the guest's own, and returns the event whose delivery it interrupted, which
    /// EXITINTINFO's VMX form reports (`events::spec::exit_vectoring`), or None, changing nothing,
    /// where the bytes at RIP don't raise that event.
    fn take_events(&mut self, code: u64, events: u64, bytes: &[u8]) -> (i: Option<
        Option<Injection>,
    >)
        requires
            rip_defined(code),
            bytes.len() <= 15,
        ensures
            spec::kept(*old(self), *final(self)),
            i is Some ==> ran(old(self).guest(), final(self).guest()),
            i is Some ==> spec::left(old(self).guest(), final(self).guest()),
            i is Some ==> final(self).guest() == spec::noted(*old(self), events),
            final(self).efer_bits() == old(self).efer_bits(),
            i matches Some(x) ==> spec::vectors(
                exit_vectoring(
                    old(self).guest(),
                    old(self).entry_rip(),
                    old(self).page().save.rip,
                    events,
                ),
                x,
            ),
            i matches Some(x) ==> x == spec::cut(*old(self), events, bytes@),
            i is Some ==> spec::raised(*old(self), events, bytes@),
            i matches Some(x) ==> (len_fits(old(self).guest().injection) ==> len_fits(x)),
            i matches Some(x) ==> (spec::nmi_owed(old(self).guest())
                ==> final(self).guest().nmi_blocked || x == Some(Injection::Nmi)),
            final(self).spec_kicked() == old(self).spec_kicked(),
    {
        let insn = if self.needs_insn(events) {
            let mode = self.mode();
            let d = decode(&mode, bytes)?;
            proof {
                insn::proofs::lemma_found(mode, bytes@, d.insn, d.len as nat, d.lock);
            }
            if !insn_matches(events, &d) {
                return None;
            }
            Some(d)
        } else {
            None
        };
        let ghost (g, entry_rip, rip, rewind_rip) = (
            self.guest(),
            self.entry_rip(),
            self.page().save.rip,
            self.rewind_rip(),
        );
        let i = self.note_exit(events, code, insn);
        proof {
            proofs::lemma_noted(g, self.guest(), rewinds(g, entry_rip, rip, events), rewind_rip);
            lemma_exit_vectoring(g, entry_rip, rip, events, insn);
        }
        Some(i)
    }

    /// Takes the run path's own exits, with code `code`, after an entry that kicked its own CPU if
    /// `kicked`, where the exit interrupted the delivery of `i`: the kick's NMI, which reports the
    /// NMI window if it's open, and IRET's while hv tracks a blocked NMI, whose step it arms over
    /// the bytes `bytes` at RIP, after it delivers `i`. None for the others, which change nothing.
    /// A report holds the IDT-vectoring information and error code `v`, which report `i`.
    fn own(
        &mut self,
        Ghost(b0): Ghost<Block>,
        Ghost(v): Ghost<(u32, u32)>,
        i: Option<Injection>,
        code: u64,
        kicked: bool,
        bytes: &[u8],
    ) -> (r: Option<Route>)
        requires
            ran(b0.guest(), old(self).guest()),
            bytes.len() <= 15,
            spec::vectors(v, i),
            len_fits(b0.guest().injection) ==> len_fits(i),
        ensures
            spec::kept(*old(self), *final(self)),
            r matches Some(x) ==> spec::routed(b0.guest(), *final(self), x),
            r matches Some(x) ==> spec::holds_nmi(
                old(self).guest().nmi_blocked || i == Some(Injection::Nmi),
                *final(self),
                x,
            ),
            r matches Some(Route::Report(info)) ==> final(self).exit_report() == info.exit.encoded(
                spec::report(v, info.insn_len),
            ),
            r matches Some(Route::Report(info)) ==> info.interrupted == i,
            r matches Some(Route::Report(info)) ==> spec::reported(
                old(self).guest(),
                info.interrupted,
                final(self).guest(),
            ),
            r matches Some(Route::Report(info)) ==> {
                &&& code == VMEXIT_NMI && kicked
                &&& window_open(old(self).guest())
                &&& info.exit is NmiWindow && info.insn_len == 0
                &&& info.reason == code as u32
            },
            r matches Some(x) ==> spec::own(code, kicked) && (x is Again || x is Step
                ==> spec::own_back(old(self).guest(), code, i, bytes@, x, final(self).guest())),
            r is None ==> *final(self) == *old(self) && !spec::own(code, kicked),
    {
        if code == VMEXIT_NMI && kicked {
            let r = match i {
                Some(_) => self.again(Ghost(b0), i, false),
                None => if self.window_open() {
                    self.report(Ghost(b0), Ghost(v), Exit::NmiWindow, 0, None, code)
                } else {
                    Route::Again { kick: true }
                },
            };
            return Some(r);
        }
        if code != VMEXIT_IRET {
            return None;
        }
        if i.is_some() {
            return Some(self.again(Ghost(b0), i, true));
        }
        let ghost g1 = self.guest();
        let a = step::arm(self, bytes, true);
        proof {
            proofs::lemma_ran_trans(b0.guest(), g1, self.guest());
        }
        match a {
            Some(a) => Some(Route::Step(a)),
            None => Some(Route::PutBack),
        }
    }

    /// Takes the exit with code, EXITINFO1, and EXITINFO2 `exit`, which interrupted the delivery of
    /// `i`, as `exits::decode` decodes it, completing an intercepted instruction, whose bytes at RIP
    /// are `bytes`, on a processor with capabilities `caps` (`exits::insn`). A report holds the
    /// IDT-vectoring information and error code `v`, which report `i`.
    fn decoded(
        &mut self,
        Ghost(b0): Ghost<Block>,
        Ghost(v): Ghost<(u32, u32)>,
        caps: &SvmCaps,
        i: Option<Injection>,
        exit: (u64, u64, u64),
        bytes: &[u8],
    ) -> (r: Route)
        requires
            ran(b0.guest(), old(self).guest()),
            bytes.len() <= 15,
            spec::vectors(v, i),
            len_fits(b0.guest().injection) ==> len_fits(i),
        ensures
            spec::kept(*old(self), *final(self)),
            spec::routed(b0.guest(), *final(self), r),
            spec::holds_nmi(
                old(self).guest().nmi_blocked || i == Some(Injection::Nmi),
                *final(self),
                r,
            ),
            r matches Route::Report(info) ==> final(self).exit_report() == info.exit.encoded(
                spec::report(v, info.insn_len),
            ),
            r matches Route::Report(info) ==> info.interrupted == i,
            r matches Route::Report(info) ==> spec::found(
                spec::read(*old(self), exit, bytes@, *caps, false, r),
                info,
            ),
            r matches Route::Report(info) ==> spec::reported(
                old(self).guest(),
                info.interrupted,
                final(self).guest(),
            ),
            r is Again || r is Step ==> spec::decoded_back(
                *old(self),
                exit,
                i,
                bytes@,
                *caps,
                r,
                final(self).guest(),
            ),
    {
        let (code, info1, info2) = exit;
        match decode_exit(code, info1, info2, self.reg(Reg::Dr6)) {
            Decoded::Again => self.again(Ghost(b0), i, true),
            Decoded::Exit(e) => self.report(Ghost(b0), Ghost(v), e, cut_len(i), i, code),
            Decoded::Instruction => {
                if i.is_some() {
                    return Route::PutBack;
                }
                let ghost g1 = self.guest();
                let (h, len) = self.instruction(caps, exit, bytes);
                proof {
                    if h is Completed {
                        proofs::lemma_ran_trans(b0.guest(), g1, self.guest());
                    }
                }
                match h {
                    Handled::Completed => Route::Again { kick: true },
                    Handled::Exit(e) => self.report(Ghost(b0), Ghost(v), e, len, None, code),
                    Handled::Raise { vector, error_code } => {
                        // EVENTINJ skips the exception intercepts (§15.20), so a fault that the
                        // block intercepts is the interface's exception exit at the instruction,
                        // as VMX's would be, and only another goes to the guest.
                        let e = Exit::Exception { vector, error_code, payload: 0, software: false };
                        if vector < 32 && vector != 18 && self.allows(e) {
                            proof {
                                let c = hv_virt::reflect::DEBUG_CONDITIONS;
                                assert(0u64 & !c == 0) by (bit_vector);
                            }
                            self.report(
                                Ghost(b0),
                                Ghost(v),
                                e,
                                0,
                                None,
                                VMEXIT_EXCP0 + vector as u64,
                            )
                        } else {
                            self.again(
                                Ghost(b0),
                                Some(Injection::Exception { vector, error_code }),
                                true,
                            )
                        }
                    },
                    Handled::Deliver(e) => self.again(Ghost(b0), Some(e), true),
                    Handled::Unsupported => Route::PutBack,
                }
            },
        }
    }

    /// Completes the instruction that exited as `exit`, whose bytes at RIP are `bytes`, on a
    /// processor with capabilities `caps` (`exits::insn`): what hv made of it, which is never an NMI
    /// window, and its length. A report that gives that (`spec::gave`) is the exit that the
    /// processor took (`spec::found`). Where hv finishes the instruction itself, that gives the guest
    /// that goes back in (`spec::insn_back`): the one that its completion leaves, or the one with the
    /// event that it raises. Its own function, so that `decoded`'s proof doesn't look into the
    /// instructions' hooks.
    fn instruction(&mut self, caps: &SvmCaps, exit: (u64, u64, u64), bytes: &[u8]) -> (r: (
        Handled,
        u8,
    ))
        requires
            old(self).guest().injection is None,
            bytes.len() <= 15,
            decode_spec(exit.0, exit.1, exit.2, old(self).guest().reg(Reg::Dr6)) is Instruction,
        ensures
            handled(*old(self), *final(self), r.0),
            r.0 matches Handled::Exit(e) ==> !(e is NmiWindow),
            r.0 matches Handled::Deliver(e) ==> len_fits(Some(e)),
            r.0 matches Handled::Raise { vector, .. } ==> vector < 32 && vector != 18,
            r.0 is Completed ==> spec::insn_back(*old(self), exit, bytes@, *caps) == Some(
                final(self).guest(),
            ),
            r.0 is Raise || r.0 is Deliver ==> spec::insn_back(*old(self), exit, bytes@, *caps)
                == spec::planned(old(self).guest(), r.0),
            r.0 is Exit || r.0 is Unsupported ==> spec::insn_back(
                *old(self),
                exit,
                bytes@,
                *caps,
            ) is None,
            r.1 <= 15,
            forall|info: ExitInfo, route: Route|
                spec::gave(r.0, exit.0, r.1, info) ==> #[trigger] spec::found(
                    spec::read(*old(self), exit, bytes@, *caps, false, route),
                    info,
                ),
    {
        proof {
            reveal(spec::insn_back);
        }
        insn::complete(self, caps, exit.0, exit.1, exit.2, bytes)
    }

    /// Enters the guest again, with event `i` planned, where the exit interrupted its delivery or
    /// the backend raises it, and kicking for an NMI window only if `kick` (`Route::Again`).
    fn again(&mut self, Ghost(b0): Ghost<Block>, i: Option<Injection>, kick: bool) -> (r: Route)
        requires
            ran(b0.guest(), old(self).guest()),
            len_fits(b0.guest().injection) ==> len_fits(i),
        ensures
            r == (Route::Again { kick }),
            final(self).guest() == (Guest { injection: i, ..old(self).guest() }),
            spec::kept(*old(self), *final(self)),
            spec::routed(b0.guest(), *final(self), r),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.plan.inject = i;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
            assert(Guest { injection: None, ..self.guest() } == old(self).guest());
        }
        Route::Again { kick }
    }

    /// Reports exit `e`, of an instruction of `len` bytes, which interrupted the delivery of `i`,
    /// with exit code `code`, where the block allows it (`allows`), and asks for the state from
    /// before the entry back otherwise. An NMI window is reported only where it's open. Where `i` is a
    /// software event, `len` is its
    /// (`event::spec::cut_len`), as hv-spec's report of the exit gives it. Where `i` is an NMI,
    /// NMIs are unblocked, since its handler doesn't run yet. The block keeps hv-spec's report of
    /// the exit, with the IDT-vectoring information and error code `v`, which report `i`
    /// (`spec::vectors`), and the exit's own fields in VMX's form (hv-virt's `Exit::encoded`),
    /// which describe it (`Exit::described`, #2232).
    #[allow(clippy::too_many_arguments, reason = "the exit, its length, its delivery, and ghosts")]
    fn report(
        &mut self,
        Ghost(b0): Ghost<Block>,
        Ghost(v): Ghost<(u32, u32)>,
        e: Exit,
        len: u8,
        i: Option<Injection>,
        code: u64,
    ) -> (r: Route)
        requires
            ran(b0.guest(), old(self).guest()),
            e.wf(),
            old(self).guest().cr_exit_ok(e),
            len <= 15,
            i matches Some(Injection::Software { .. }) ==> len == cut_len_spec(i),
            spec::vectors(v, i),
            e is NmiWindow ==> window_open(old(self).guest()),
            len_fits(b0.guest().injection) ==> len_fits(i),
        ensures
            r is Report || r is PutBack,
            r matches Route::Report(info) ==> info.interrupted == i && (i != Some(Injection::Nmi)
                ==> final(self).guest().nmi_blocked == old(self).guest().nmi_blocked),
            r is Report ==> spec::reported(old(self).guest(), i, final(self).guest()),
            spec::kept(*old(self), *final(self)),
            spec::routed(b0.guest(), *final(self), r),
            r matches Route::Report(info) ==> final(self).exit_report() == info.exit.encoded(
                spec::report(v, info.insn_len),
            ),
            r matches Route::Report(info) ==> info.exit == e && info.insn_len == len && info.reason
                == code as u32,
    {
        proof {
            reveal(spec::reported);
            proofs::lemma_ran_allows(b0.guest(), self.guest());
        }
        if !self.allows(e) {
            return Route::PutBack;
        }
        if let Some(Injection::Nmi) = i {
            self.unblock_nmis();
        }
        proof {
            hv_virt::exit::proofs::lemma_encoded(e, spec::report(v, len));
        }
        self.set_exit_report(Ghost(e.encoded(spec::report(v, len))));
        Route::Report(ExitInfo { exit: e, insn_len: len, interrupted: i, reason: code as u32 })
    }

    /// Whether the block allows exit `e` (hv-virt's `Guest::allows_exit`).
    fn allows(&self, e: Exit) -> (r: bool)
        ensures
            r == self.guest().allows_exit(e),
    {
        let c = &self.controls;
        let x = &c.intercepts;
        match e {
            Exit::ExternalInterrupt => x.external_interrupt,
            Exit::Nmi => x.nmi,
            Exit::Hlt => x.hlt,
            Exit::Mwait => x.mwait,
            Exit::Monitor => x.monitor,
            Exit::Pause => x.pause,
            Exit::Wbinvd => x.wbinvd,
            Exit::Rdpmc => x.rdpmc,
            Exit::Exception { vector, .. } => vector < 32 && x.exceptions & (1u32 << vector) != 0,
            Exit::MachineCheck { entry } => entry || x.exceptions & (1u32 << 18u8) != 0,
            Exit::InterruptWindow => c.plan.interrupt_window,
            Exit::NmiWindow => c.plan.nmi_window,
            Exit::TimerExpired => c.timer.is_some(),
            Exit::Msr { msr, write } => c.filter.msr_exits(msr, write),
            Exit::PortIo { port, size, .. } => self.port_io_exits(port, size),
            Exit::CrAccess { cr, .. } => (cr == 8 && x.cr8) || (cr == 0 && c.cr0_owned.mask != 0)
                || (cr == 4 && c.cr4_owned.mask != 0),
            _ => true,
        }
    }

    /// Whether an access of `size` bytes to port `port` exits, as the block's filter says
    /// (hv-virt's `Filter::port_io_exits`).
    fn port_io_exits(&self, port: u16, size: u8) -> (r: bool)
        ensures
            r == self.guest().filter.port_io_exits(port, size),
    {
        let f = &self.controls.filter;
        if port as u32 + size as u32 > 0x1_0000 {
            true
        } else {
            f.port_exits(port) || (size >= 2 && f.port_exits(port + 1)) || (size >= 4 && (
            f.port_exits(port + 2) || f.port_exits(port + 3)))
        }
    }

    /// The guest's RIP as the VMCB holds it, which the run path reads at an exit for its record
    /// (`refused`). It promises nothing more, so that the run path's queries carry no fact of it.
    pub fn exit_rip(&self) -> u64 {
        proof {
            use_type_invariant(self);
        }
        ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save.rip
    }

    /// What the run path knows of the block's exit, with which it ends unsupported for `why`, after
    /// an entry that stepped the guest if `stepped`, where the guest's RIP at the exit was `rip`,
    /// with the bytes `fetched` at RIP, which the run fetched if the exit pipeline asked for them,
    /// `asked` (`Refused`): the exit's words, and the guest's registers as the exit pipeline left
    /// them.
    pub fn refused(
        &self,
        why: Refusal,
        stepped: bool,
        rip: u64,
        asked: bool,
        fetched: Fetched,
    ) -> Refused {
        proof {
            use_type_invariant(self);
        }
        let c = &ptr_ref(self.vmcb, Tracked(self.perm.borrow())).control;
        let (long, big) = match self.mode() {
            Mode::Long => (true, false),
            Mode::Legacy { d } => (false, d),
        };
        Refused {
            why,
            code: c.exit_code,
            info1: c.exit_info1,
            info2: c.exit_info2,
            events: c.exit_int_info,
            stepped,
            cs: self.reg(Reg::Selector(Segment::Cs)),
            rip,
            long,
            big,
            rip_after: self.reg(Reg::Rip),
            rflags: self.reg(Reg::Rflags),
            rax: self.reg(Reg::Gpr(0)),
            rcx: self.reg(Reg::Gpr(1)),
            rdx: self.reg(Reg::Gpr(2)),
            cr0: self.reg(Reg::Cr0),
            cr3: self.reg(Reg::Cr3),
            cr4: self.reg(Reg::Cr4),
            efer: self.reg(Reg::Efer),
            asked,
            fetched,
        }
    }
}

} // verus!
