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
//! - decodes the others (`exits::decode`), enters again after an SMI, and completes the
//!   instructions that VMX would have run natively, raising or delivering what they would have
//!   (`exits::insn`).
//!
//! An event whose delivery an exit that the interface doesn't see interrupted goes into the plan
//! again, so the next entry delivers it. The run path reports an exit only where the block allows
//! it (`Guest::allows_exit`), which it checks without trusting the processor to honor the block's
//! intercepts, and otherwise puts back the state from before the entry, as it does for what it
//! can't take in: a software event whose instruction doesn't raise it, an instruction that v0
//! doesn't support, or an exit that both interrupted a delivery and needs another.

use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::{VMEXIT_IRET, VMEXIT_NMI};
#[cfg(verus_keep_ghost)]
use hv_hwspec::svm::exit::save_defined;
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::guest::Reg;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::{Guest, ran};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

use super::Block;
#[cfg(verus_keep_ghost)]
use super::events::spec::rewinds;
use super::events::insn_matches;
use crate::decode::decode;
use crate::exits::decode::{Decoded, decode as decode_exit};
use crate::exits::{Handled, insn};
use crate::step::{self, Armed, Finished};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(test)]
mod tests;

verus! {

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

impl Block {
    /// Whether `route` reads the bytes at the guest's RIP after the block's exit, which the run
    /// path then fetches (`fetch::fetch`): for the instruction that raised a software event whose
    /// delivery the exit interrupted, the IRET that a step runs over, or an intercepted
    /// instruction, INT3's and INTO's exceptions among them. Otherwise it passes none.
    pub fn needs_bytes(&self) -> bool {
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
        let decoded = decode_exit(code, info1, info2, self.reg(Reg::Dr6));
        self.needs_insn(events) || code == VMEXIT_IRET || matches!(decoded, Decoded::Instruction)
    }

    /// Routes the block's exit, whose code the VMCB holds, with the bytes `bytes` at the guest's
    /// RIP where `needs_bytes` asks for them, on a processor with capabilities `caps`, after an entry
    /// that stepped the guest if `armed`. Every route but `PutBack` leaves the view as a run of the
    /// guest could (hv-virt's `ran`), but for what the plan injects next; and an exit that it
    /// reports is well formed, one that the block allows, and leaves no injection planned.
    pub fn route(&mut self, caps: &SvmCaps, armed: Option<Armed>, bytes: &[u8]) -> (r: Route)
        requires
            save_defined(old(self).page().control.exit_code),
            bytes.len() <= 15,
        ensures
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            !(r is PutBack) ==> ran(
                old(self).guest(),
                Guest { injection: None, ..final(self).guest() },
            ),
            r matches Route::Report(info) ==> {
                &&& info.wf()
                &&& old(self).guest().allows_exit(info.exit)
                &&& final(self).guest().injection is None
            },
            r is Step ==> final(self).guest().injection is None,
    {
        let ghost g0 = self.guest();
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
        let kicked = self.kicked();
        let insn = if self.needs_insn(events) {
            let mode = self.mode();
            match decode(&mode, bytes) {
                Some(d) => {
                    if !insn_matches(events, &d) {
                        return Route::PutBack;
                    }
                    Some(d)
                },
                None => return Route::PutBack,
            }
        } else {
            None
        };
        let ghost (entry_rip, rip, rewind_rip) = (
            self.entry_rip(),
            self.page().save.rip,
            self.rewind_rip(),
        );
        let i = self.note_exit(events, code, insn);
        proof {
            proofs::lemma_noted(g0, self.guest(), rewinds(g0, entry_rip, rip, events), rewind_rip);
            proofs::lemma_ran_allows(g0, self.guest());
        }
        if let Some(a) = armed {
            let ghost g1 = self.guest();
            let f = step::finish(self, a, code, info1, info2);
            proof {
                proofs::lemma_ran_trans(g0, g1, self.guest());
                proofs::lemma_ran_allows(g0, self.guest());
            }
            match f {
                Finished::Again => return self.again(i, true),
                Finished::Deliver(e) => return match i {
                    None => self.again(Some(e), true),
                    Some(_) => Route::PutBack,
                },
                Finished::Exit => {},
            }
        }
        if code == VMEXIT_NMI && kicked {
            return match i {
                Some(_) => self.again(i, false),
                None => if self.window_open() {
                    self.report(Exit::NmiWindow, 0, None, code)
                } else {
                    Route::Again { kick: true }
                },
            };
        }
        if code == VMEXIT_IRET {
            if i.is_some() {
                return self.again(i, true);
            }
            let ghost g1 = self.guest();
            let a = step::arm(self, bytes, true);
            proof {
                proofs::lemma_ran_trans(g0, g1, self.guest());
            }
            return match a {
                Some(a) => Route::Step(a),
                None => Route::PutBack,
            };
        }
        match decode_exit(code, info1, info2, self.reg(Reg::Dr6)) {
            Decoded::Again => self.again(i, true),
            Decoded::Exit(e) => self.report(e, 0, i, code),
            Decoded::Instruction => {
                if i.is_some() {
                    return Route::PutBack;
                }
                let ghost g1 = self.guest();
                let (h, len) = insn::complete(self, caps, code, info1, info2, bytes);
                proof {
                    if h is Completed {
                        proofs::lemma_ran_trans(g0, g1, self.guest());
                    }
                }
                match h {
                    Handled::Completed => Route::Again { kick: true },
                    Handled::Exit(e) => self.report(e, len, None, code),
                    Handled::Raise { vector, error_code } => self.again(
                        Some(Injection::Exception { vector, error_code }),
                        true,
                    ),
                    Handled::Deliver(e) => self.again(Some(e), true),
                    Handled::Unsupported => Route::PutBack,
                }
            },
        }
    }

    /// Enters the guest again, with event `i` planned, where the exit interrupted its delivery or
    /// the backend raises it, and kicking for an NMI window only if `kick` (`Route::Again`).
    fn again(&mut self, i: Option<Injection>, kick: bool) -> (r: Route)
        ensures
            r == (Route::Again { kick }),
            final(self).guest() == (Guest { injection: i, ..old(self).guest() }),
            final(self).page() == old(self).page(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    {
        self.controls.plan.inject = i;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
        Route::Again { kick }
    }

    /// Reports exit `e`, of an instruction of `len` bytes, which interrupted the delivery of `i`,
    /// with exit code `code`, where the block allows it (`allows`), and asks for the state from
    /// before the entry back otherwise.
    fn report(&self, e: Exit, len: u8, i: Option<Injection>, code: u64) -> (r: Route)
        requires
            e.wf(),
            len <= 15,
        ensures
            r is Report || r is PutBack,
            r matches Route::Report(info) ==> {
                &&& info == (ExitInfo {
                    exit: e,
                    insn_len: len,
                    interrupted: i,
                    reason: code as u32,
                })
                &&& self.guest().allows_exit(e)
            },
    {
        if self.allows(e) {
            Route::Report(ExitInfo { exit: e, insn_len: len, interrupted: i, reason: code as u32 })
        } else {
            Route::PutBack
        }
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
}

} // verus!
