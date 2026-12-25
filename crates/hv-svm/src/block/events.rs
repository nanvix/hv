// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events at a block's entries and exits (V9; docs/architecture/svm-events-and-paging.md,
//! "Events without virtual NMIs"):
//! - the delivery that an exit interrupted, as its EXITINTINFO says (`interrupted`), which the run
//!   path reports as hv-virt's `ExitInfo::interrupted`;
//! - what an exit changes of the interrupt shadow, NMI blocking, and the windows
//!   (`Block::note_exit`);
//! - the virtual-interrupt word and the intercepts with which an entry opens the windows that the
//!   block's plan asks for (`Block::virtual_interrupt`, `Block::window_intercepts`), which the
//!   entry checks take (`entry::spec::entered`);
//! - the exits that report a window open (`window_exit`);
//! - the step over an IRET that ends NMI blocking, which the run path makes, with IRET's intercept
//!   off until it ends (`Block::start_iret_step`, `Block::end_iret_step`); which instructions a
//!   step may run is `decode::step`'s;
//! - what the NMI window needs at an entry, and whether it's open after an exit
//!   (`Block::window_at_entry`, `Block::window_open`; V10).
//!
//! The run path records each entry (`Block::note_entry`) and, after its exit, fetches and decodes
//! the instruction at RIP where the interrupted event needs it (`Block::needs_insn`), before the
//! exit's events (`Block::note_exit`).

use hv_hwspec::insn::{Insn, Mode};
use hv_hwspec::svm::caps::SvmCaps;
#[cfg(verus_only)]
use hv_hwspec::svm::delivery::interrupt_shadow;
use hv_hwspec::svm::exit::VMEXIT_VINTR;
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::caps::Caps;
#[cfg(verus_only)]
use hv_virt::event::spec::debug_pending as debug_pending_spec;
use hv_virt::event::{Injection, Plan, debug_pending, enabled_breakpoints};
use hv_virt::exit::Exit;
use hv_virt::guest::Reg;
#[cfg(verus_only)]
use hv_virt::guest::proofs::lemma_regs;
#[cfg(verus_only)]
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

use super::entry::eventinj;
#[cfg(verus_only)]
use super::entry::spec::entered;
use super::{Block, page_mut};
use crate::bits::bit;
#[cfg(verus_only)]
use crate::block::complete::next_rip;
use crate::decode::Decoded;
use crate::intercepts::{IRET, VINTR};
#[cfg(verus_only)]
use crate::vmcb::{Control, Save, Vmcb};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// What the NMI window needs at an entry, for a block that asked for one (`spec::window_at_entry`;
/// svm-events-and-paging.md, "Events without virtual NMIs").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Window {
    /// The window is open: the run path reports it without running the guest, as VMX's exit comes
    /// before the guest's first instruction.
    Open,
    /// An interrupt shadow holds, with nothing planned and NMIs unblocked: the run path steps the
    /// guest over the one instruction that it covers, where a step may run that instruction.
    Shadow,
    /// An event other than an NMI is planned: the run path kicks its own CPU after the gate check,
    /// before VMRUN (`note_entry(true)`), so that the guest exits right after the delivery.
    Kick,
    /// Nothing at this entry: no window asked for, a blocked NMI, whose IRET the intercept and the
    /// step handle, or a planned NMI, whose delivery blocks NMIs.
    Wait,
}

/// What an entry does with the guest's pending debug exception (`spec::own_debug`;
/// svm-events-and-paging.md, "A pending debug exception").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OwnDebug {
    /// No bit is pending.
    Nothing,
    /// Nothing else is planned, no interrupt shadow holds, and the block doesn't intercept #DB:
    /// the entry injects the #DB.
    Injected,
    /// As `Injected`, but the block intercepts #DB: the run reports the #DB without an entry, as
    /// VMX's entry exits on it at once (`Exit::Exception`), with DR6 as the #DB's detection
    /// leaves it.
    Intercepted,
    /// Every pending bit is discarded: none is one that an entry delivers, or a delivery is
    /// planned, whose entry discards them all.
    Discarded,
    /// A #DB is pending under an interrupt shadow, with nothing planned or a software event
    /// planned, where the view can't tell whether the entry is to hold, deliver, keep, or discard
    /// the #DB: unsupported.
    Refused,
}

/// The virtual-interrupt word's V_IRQ (bit 8): a virtual interrupt is pending (APM Vol. 2 Table
/// B-1, 060h; §15.21.4).
pub const V_IRQ: u64 = 0x100;

/// The virtual-interrupt word's V_IGN_TPR (bit 20): the pending virtual interrupt ignores V_TPR.
pub const V_IGN_TPR: u64 = 0x10_0000;

/// The virtual-interrupt word's V_INTR_MASKING (bit 24): the guest's RFLAGS.IF masks only virtual
/// interrupts, hv's masks physical ones, and the guest's CR8 is V_TPR (§15.21.1).
pub const V_INTR_MASKING: u64 = 0x100_0000;

/// EXITINTINFO's and EVENTINJ's V (bit 31): the field holds an event (§15.7.2, §15.20; hv-hwspec's
/// `svm::event`).
const VALID: u64 = 0x8000_0000;

/// Their EV (bit 11): the exception pushes an error code.
const EV: u64 = 0x800;

/// TYPE (bits 10:8): an interrupt, an NMI, an exception, and a software interrupt (Table 15-1).
const TYPE_INTR: u64 = 0;

const TYPE_NMI: u64 = 2;

const TYPE_EXCEPTION: u64 = 3;

const TYPE_SOFTWARE_INT: u64 = 4;

/// DR6 value `dr6` as the delivery of the debug exceptions `pending` (`Reg::PendingDebug`) leaves
/// it, with DR7 `dr7` (`spec::debug_payload`).
fn debug_payload(dr6: u64, pending: u64, dr7: u64) -> (r: u64)
    ensures
        r == spec::debug_payload(dr6, pending, dr7),
{
    let hits = pending & enabled_breakpoints(dr7) & 0xf;
    let b = if hits != 0 {
        (dr6 & !0xfu64) | hits
    } else {
        dr6
    };
    if pending & 0x10 != 0 {
        b | 0x4000
    } else {
        b
    }
}

/// Whether EXITINTINFO `info` reports a software event (`spec::soft`).
fn soft(info: u64) -> (r: bool)
    ensures
        r == spec::soft(info),
{
    proof {
        proofs::lemma_fields(info);
    }
    let (kind, vector) = ((info >> 8) & 7, info & 0xff);
    kind == TYPE_SOFTWARE_INT || (kind == TYPE_EXCEPTION && (vector == 3 || vector == 4))
}

/// Whether EXITINTINFO `info` reports the delivery of EVENTINJ `inj` (`delivery::reports`).
fn reports(info: u64, inj: u64) -> (r: bool)
    ensures
        r == hv_hwspec::svm::delivery::reports(info, inj),
{
    proof {
        proofs::lemma_fields(info);
        proofs::lemma_fields(inj);
    }
    let kind = (inj >> 8) & 7;
    let ev = inj & EV != 0;
    let vector = kind == TYPE_NMI || info & 0xff == inj & 0xff;
    let code = !ev || info >> 32 == inj >> 32;
    info & VALID != 0 && (info >> 8) & 7 == kind && vector && (info & EV != 0) == ev && code
}

/// Whether decoded instruction `d` raises the software event that EXITINTINFO `exitintinfo`
/// reports (`spec::insn_matches`). The run path makes the exit unsupported if it doesn't.
pub fn insn_matches(exitintinfo: u64, d: &Decoded) -> (r: bool)
    ensures
        r == spec::insn_matches(exitintinfo, *d),
{
    proof {
        proofs::lemma_fields(exitintinfo);
    }
    let (kind, vector) = ((exitintinfo >> 8) & 7, exitintinfo & 0xff);
    let raises = match d.insn {
        Insn::IntN(n) => kind == TYPE_SOFTWARE_INT && n as u64 == vector,
        Insn::Int3 => kind == TYPE_EXCEPTION && vector == 3,
        Insn::Into => kind == TYPE_EXCEPTION && vector == 4,
        _ => false,
    };
    !d.lock && raises
}

/// The event whose delivery an exit interrupted, as its EXITINTINFO (088h) reports it, with the
/// length of `insn` for a software event (`spec::interrupted`): the event that VMX's IDT-vectoring
/// information would report (hv-virt's `event::spec::vectored`) in EXITINTINFO's VMX form
/// (`spec::idt_vectoring`), whose redelivery is hv-spec's `exit::cut_short` of a report with it
/// (hv-virt's `event::proofs::lemma_vectored`).
pub fn interrupted(exitintinfo: u64, insn: Option<Decoded>) -> (i: Option<Injection>)
    ensures
        i == spec::interrupted(exitintinfo, insn),
        i == hv_virt::event::spec::vectored(
            spec::idt_vectoring(exitintinfo),
            hv_hwspec::svm::event::event_error_code(exitintinfo) as u32,
            spec::soft_len(insn),
        ),
{
    proof {
        proofs::lemma_fields(exitintinfo);
        proofs::lemma_interrupted_vectored(exitintinfo, insn);
    }
    let vector = (exitintinfo & 0xff) as u8;
    let kind = (exitintinfo >> 8) & 7;
    if exitintinfo & VALID == 0 {
        None
    } else if kind == TYPE_INTR {
        Some(Injection::Interrupt { vector })
    } else if kind == TYPE_NMI {
        Some(Injection::Nmi)
    } else if soft(exitintinfo) {
        let insn_len = match insn {
            Some(d) => d.len,
            None => 0,
        };
        Some(Injection::Software { vector, insn_len, exception: kind == TYPE_EXCEPTION })
    } else {
        let error_code = if exitintinfo & EV != 0 {
            Some((exitintinfo >> 32) as u32)
        } else {
            None
        };
        Some(Injection::Exception { vector, error_code })
    }
}

/// The window that an exit with code `code` reports open (`spec::window_exit`).
pub fn window_exit(code: u64) -> (e: Option<Exit>)
    ensures
        e == spec::window_exit(code),
{
    if code == VMEXIT_VINTR {
        Some(Exit::InterruptWindow)
    } else {
        None
    }
}

/// RIP past an instruction of `len` bytes at `rip` in code `m` (`complete::next_rip`).
fn advanced(m: Mode, rip: u64, len: u8) -> (r: u64)
    ensures
        r == next_rip(m, rip, len),
{
    let wrapped = if rip <= u64::MAX - len as u64 {
        rip + len as u64
    } else {
        rip - (u64::MAX - len as u64) - 1
    };
    match m {
        Mode::Long => wrapped,
        Mode::Legacy { .. } => wrapped & 0xffff_ffff,
    }
}

impl Block {
    /// Records the entry that the run path is about to make, once it has written the VMCB and
    /// before VMRUN: the guest's RIP as VMRUN will load it, and whether the entry kicked its own
    /// CPU for an NMI window, which the exit's events read. Nothing that VMRUN or hv-virt sees
    /// changes.
    pub fn note_entry(&mut self, kicked: bool)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).spec_tag() == old(self).spec_tag(),
            final(self).page() == old(self).page(),
            final(self).guest() == old(self).guest(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).page().save.rip,
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_kicked() == kicked,
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let rip = ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save.rip;
        self.controls.entry_rip = rip;
        self.controls.kicked = kicked;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Whether the last entry kicked its own CPU for an NMI window, whose NMI exit is the window's.
    pub fn kicked(&self) -> (k: bool)
        ensures
            k == self.spec_kicked(),
    {
        self.controls.kicked
    }

    /// The RIP with which the block enters (`entry::spec::entered`): past the instruction of a
    /// software injection (`spec::injected_rip`), and the VMCB's otherwise.
    pub fn entered_rip(&self) -> (r: u64)
        ensures
            r == if spec::software(self.guest()) {
                spec::injected_rip(self.guest())
            } else {
                self.page().save.rip
            },
    {
        proof {
            use_type_invariant(self);
        }
        match self.controls.plan.inject {
            Some(Injection::Software { insn_len, .. }) => advanced(
                self.mode(),
                self.reg(Reg::Rip),
                insn_len,
            ),
            _ => ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save.rip,
        }
    }

    /// Writes the RIP and the next RIP with which the block enters (`entry::spec::entered`), which
    /// the run path calls as it composes the entry, before `note_entry`. RIP goes past the
    /// instruction of a software injection, and the RIP from before is recorded for an exit that
    /// cuts the delivery short (`rewind_rip`). On a processor with the next-RIP save, which pushes
    /// next RIP for an injected INT n, #BP, or #OF, next RIP is that same RIP for any injection.
    pub fn advance_for_injection(&mut self, caps: &SvmCaps)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).spec_tag() == old(self).spec_tag(),
            final(self).page() == (Vmcb {
                save: Save { rip: entered(*caps, *old(self)).save.rip, ..old(self).page().save },
                control: Control {
                    next_rip: entered(*caps, *old(self)).control.next_rip,
                    ..old(self).page().control
                },
                ..old(self).page()
            }),
            final(self).guest() == old(self).guest().with_reg(
                Reg::Rip,
                entered(*caps, *old(self)).save.rip,
            ),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            entered(*caps, *old(self)).save.rip == spec::injected_rip(old(self).guest()),
            final(self).rewind_rip() == old(self).guest().reg(Reg::Rip),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
    {
        proof {
            use_type_invariant(&*self);
            lemma_regs(Reg::Rip);
        }
        let before = ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save.rip;
        let rip = self.entered_rip();
        let injecting = self.controls.plan.inject.is_some();
        let software = matches!(self.controls.plan.inject, Some(Injection::Software { .. }));
        self.set_rewind_rip(before);
        if software {
            self.set_rip(rip);
        } else {
            proof {
                assert(old(self).guest().regs.insert(Reg::Rip, rip) =~= old(self).guest().regs);
            }
        }
        if injecting && bit(caps.features as u64, 3) {
            self.set_next_rip(rip);
        }
    }

    /// Records `rip` as the RIP to which an exit that cuts a software injection's delivery short
    /// rewinds (`advance_for_injection`).
    fn set_rewind_rip(&mut self, rip: u64)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).spec_tag() == old(self).spec_tag(),
            final(self).guest() == old(self).guest(),
            final(self).page() == old(self).page(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            final(self).rewind_rip() == rip,
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.rewind_rip = rip;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Sets the VMCB's RIP, and so the view's, to `rip` (`advance_for_injection`, `rewind`).
    fn set_rip(&mut self, rip: u64)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).spec_tag() == old(self).spec_tag(),
            final(self).page() == (Vmcb {
                save: Save { rip, ..old(self).page().save },
                ..old(self).page()
            }),
            final(self).guest() == old(self).guest().with_reg(Reg::Rip, rip),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).controls == old(self).controls,
    {
        self.set_state_field(Reg::Rip, rip);
        proof {
            reveal(super::spec::assigned);
            lemma_regs(Reg::Rip);
            assert(self.guest().regs =~= old(self).guest().regs.insert(Reg::Rip, rip));
        }
    }

    /// Sets the VMCB's next RIP (0C8h), which holds no register of the view.
    fn set_next_rip(&mut self, v: u64)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).spec_tag() == old(self).spec_tag(),
            final(self).page() == (Vmcb {
                control: Control { next_rip: v, ..old(self).page().control },
                ..old(self).page()
            }),
            final(self).guest() == old(self).guest(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).controls == old(self).controls,
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        page_mut(self.vmcb, &mut self.perm).control.next_rip = v;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Puts RIP back where the last entry advanced it from (`rewind_rip`) if `rewind`, as an exit
    /// that cut a software injection's delivery short asks (`spec::rewinds`).
    fn rewind(&mut self, rewind: bool)
        ensures
            final(self).page() == if rewind {
                Vmcb {
                    save: Save { rip: old(self).rewind_rip(), ..old(self).page().save },
                    ..old(self).page()
                }
            } else {
                old(self).page()
            },
            final(self).guest() == if rewind {
                old(self).guest().with_reg(Reg::Rip, old(self).rewind_rip())
            } else {
                old(self).guest()
            },
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).controls == old(self).controls,
    {
        if rewind {
            let rip = self.controls.rewind_rip;
            self.set_rip(rip);
        }
    }

    /// Whether the exit with EXITINTINFO `info` interrupted the delivery of the block's injection
    /// (`spec::untaken`).
    fn untaken(&self, info: u64) -> (r: bool)
        ensures
            r == spec::untaken(self.guest(), self.entry_rip(), self.page().save.rip, info),
    {
        proof {
            use_type_invariant(self);
            proofs::lemma_fields(info);
        }
        let rip = ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save.rip;
        let injection = self.controls.plan.inject;
        let kind = (info >> 8) & 7;
        let intercepted = kind == TYPE_NMI || (kind == TYPE_INTR
            && self.controls.intercepts.external_interrupt);
        let moved = !intercepted && rip != self.controls.entry_rip;
        injection.is_some() && reports(info, eventinj(injection)) && !moved
    }

    /// Whether the event whose delivery the exit with EXITINTINFO `info` interrupted needs the
    /// instruction at RIP (`spec::needs_insn`), which the run path then fetches and decodes for
    /// `note_exit`, making the exit unsupported if it can't or if `insn_matches` fails. As
    /// `note_exit`, it reads RIP, so the run path asks only after an exit that leaves RIP defined
    /// (`exit::rip_defined`).
    pub fn needs_insn(&self, info: u64) -> (r: bool)
        ensures
            r == spec::needs_insn(self.guest(), self.entry_rip(), self.page().save.rip, info),
    {
        proof {
            proofs::lemma_fields(info);
        }
        info & VALID != 0 && soft(info) && !self.untaken(info)
    }

    /// Takes in what an exit with code `code` and EXITINTINFO `info` left of the guest's events,
    /// given the instruction at RIP where the event `needs_insn`, and returns the event whose
    /// delivery it interrupted (`spec::exit_interrupted`). The run path calls it right after
    /// #VMEXIT, but not after a shutdown, VMEXIT_INVALID, or an intercepted #DF, whose saved RIP is
    /// undefined (`exit::rip_defined`). The shadow is
    /// the VMCB's (068h, bit 0), a taken NMI injection blocks NMIs (`spec::exit_nmi_blocked`), and
    /// the injection is spent, as hv-virt's `guest::spec::ran` asks; the windows stay. RIP goes
    /// back to where the entry advanced it from where the exit cut a software injection's
    /// delivery short (`spec::rewinds`).
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn note_exit(&mut self, info: u64, code: u64, insn: Option<Decoded>) -> (i: Option<
        Injection,
    >)
        requires
            hv_hwspec::svm::exit::rip_defined(code),
            spec::needs_insn(
                old(self).guest(),
                old(self).entry_rip(),
                old(self).page().save.rip,
                info,
            ) ==> (insn matches Some(d) && spec::insn_matches(info, d)),
        ensures
            i == spec::exit_interrupted(
                old(self).guest(),
                old(self).entry_rip(),
                old(self).page().save.rip,
                info,
                insn,
            ),
            final(self).guest() == (Guest {
                shadow: interrupt_shadow(old(self).page().control.interrupt_state),
                nmi_blocked: spec::exit_nmi_blocked(
                    old(self).guest(),
                    old(self).entry_rip(),
                    old(self).page().save.rip,
                    info,
                ),
                injection: None,
                ..spec::rewound(
                    old(self).guest(),
                    spec::rewinds(
                        old(self).guest(),
                        old(self).entry_rip(),
                        old(self).page().save.rip,
                        info,
                    ),
                    old(self).rewind_rip(),
                )
            }),
            final(self).page() == if spec::rewinds(
                old(self).guest(),
                old(self).entry_rip(),
                old(self).page().save.rip,
                info,
            ) {
                Vmcb {
                    save: Save { rip: old(self).rewind_rip(), ..old(self).page().save },
                    ..old(self).page()
                }
            } else {
                old(self).page()
            },
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).efer_bits() == old(self).efer_bits(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let untaken = self.untaken(info);
        let rewind = self.rewinds(info);
        let state = ptr_ref(self.vmcb, Tracked(self.perm.borrow())).control.interrupt_state;
        let injected = self.controls.plan.inject;
        let i = if untaken {
            injected
        } else {
            interrupted(info, insn)
        };
        let took_nmi = !untaken && matches!(injected, Some(Injection::Nmi));
        let nmi_blocked = self.controls.nmi_blocked || took_nmi;
        proof {
            proofs::lemma_shadow(state);
        }
        self.rewind(rewind);
        self.after_exit(state & 1 != 0, nmi_blocked);
        i
    }

    /// Whether the exit with EXITINTINFO `info` puts RIP back where the entry advanced it from
    /// (`spec::rewinds`).
    fn rewinds(&self, info: u64) -> (r: bool)
        ensures
            r == spec::rewinds(self.guest(), self.entry_rip(), self.page().save.rip, info),
    {
        proof {
            use_type_invariant(self);
            proofs::lemma_fields(info);
        }
        let rip = ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save.rip;
        let kind = (info >> 8) & 7;
        let software = matches!(self.controls.plan.inject, Some(Injection::Software { .. }));
        let delivery = kind == TYPE_EXCEPTION || kind == TYPE_SOFTWARE_INT;
        software && info & VALID != 0 && delivery && rip == self.controls.entry_rip
    }

    /// Sets the guest's interrupt shadow and NMI blocking as an exit leaves them, and spends the
    /// injection (`note_exit`).
    fn after_exit(&mut self, shadow: bool, nmi_blocked: bool)
        ensures
            final(self).guest() == (Guest {
                shadow,
                nmi_blocked,
                injection: None,
                ..old(self).guest()
            }),
            final(self).page() == old(self).page(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).efer_bits() == old(self).efer_bits(),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.shadow = shadow;
        self.controls.nmi_blocked = nmi_blocked;
        self.controls.plan.inject = None;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// The virtual-interrupt word (060h) with which the block enters (`spec::virtual_interrupt`).
    pub fn virtual_interrupt(&self) -> (v: u64)
        ensures
            v == spec::virtual_interrupt(self.guest()),
    {
        let masking = if self.controls.intercepts.external_interrupt {
            V_INTR_MASKING
        } else {
            0
        };
        let window = if self.controls.plan.interrupt_window {
            V_IRQ | V_IGN_TPR
        } else {
            0
        };
        masking | window
    }

    /// What the block's entry adds to the intercept vectors at 00Ch and 010h for the windows that
    /// its plan asks for (`spec::window_intercepts`).
    pub fn window_intercepts(&self) -> (w: (u32, u32))
        ensures
            w == spec::window_intercepts(self.guest(), self.spec_iret_step()),
    {
        let c = &self.controls;
        let vintr = if c.plan.interrupt_window {
            VINTR
        } else {
            0
        };
        let nmi = c.nmi_blocked || matches!(c.plan.inject, Some(Injection::Nmi));
        let iret = if nmi && !c.iret_step {
            IRET
        } else {
            0
        };
        (vintr | iret, 0)
    }

    /// What the NMI window needs at the block's entry (`spec::window_at_entry`), which the run path
    /// asks after the entry checks and before it composes the entry.
    pub fn window_at_entry(&self) -> (w: Window)
        ensures
            w == spec::window_at_entry(self.guest()),
    {
        let c = &self.controls;
        if !c.plan.nmi_window || c.nmi_blocked {
            Window::Wait
        } else {
            match c.plan.inject {
                Some(Injection::Nmi) => Window::Wait,
                Some(_) => Window::Kick,
                None => if c.shadow {
                    Window::Shadow
                } else {
                    Window::Open
                },
            }
        }
    }

    /// Takes the guest's pending debug exceptions for the block's next entry (`spec::own_debug`,
    /// `spec::debug_taken`), which the VMCB has no field for, so hv-svm delivers them itself:
    /// - with nothing planned, it plans the #DB where one is pending that an entry delivers, which
    ///   EVENTINJ delivers whatever the block intercepts, since injected events "are not subject
    ///   to intercept checks" (APM Vol. 2 §15.20), and it gives DR6 the bits that the #DB's
    ///   detection sets, since EVENTINJ writes none (`spec::debug_payload`). The #DB then leaves
    ///   `Reg::PendingDebug`, and an exit that cuts its delivery short reports it as interrupted,
    ///   so that hv redoes it as a delivery. Where the block intercepts #DB, it plans nothing, and
    ///   the run reports the #DB as the exit that VMX's entry takes on it at once
    ///   (`OwnDebug::Intercepted`). It refuses a #DB under an interrupt shadow, where VMX's entry
    ///   holds it for a shadow by MOV SS and delivers it under one by STI, which the view can't
    ///   tell apart;
    /// - with a delivery planned, it discards every pending bit, enabled or not, as VMX's vectoring
    ///   entry does (SDM Vol. 3C §29.7.3), but refuses a software event under an interrupt shadow
    ///   with a #DB pending, where VMX's entry keeps the #DB for a shadow by MOV SS and discards it
    ///   for one by STI;
    /// - with no pending bit that an entry delivers, only breakpoints that DR7 doesn't enable, it
    ///   discards them whatever is planned, as VMX's exit does (§30.3.4).
    ///
    /// So unless it refuses, nothing is pending after it. It injects, reports, or refuses only a
    /// #DB that an entry delivers, and with nothing planned, it discards none.
    ///
    /// The run path calls it before each entry that no step holds, so the #DB goes before the
    /// events that hv-virt's plan holds back for it (`event::debug_pending`; SDM Vol. 3A Table
    /// 7-2), and the NMI window's kick (`Window::Kick`) has the guest exit at the #DB handler's
    /// first instruction, as VMX's NMI-window exit does, which debug traps outrank (Vol. 3C §29.7,
    /// NMI-window exiting). An entry that a step holds skips it, which delays the #DB by at most
    /// the step's one instruction, and hv arms no step with a #DB pending: the window's step
    /// follows only an entry with nothing planned, and by then this has planned any pending #DB.
    pub fn take_debug(&mut self) -> (d: OwnDebug)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            d == spec::own_debug(old(self).guest()),
            final(self).guest() == spec::debug_taken(old(self).guest()),
            d is Nothing || d is Refused ==> *final(self) == *old(self),
            d is Refused || final(self).guest().reg(Reg::PendingDebug) == 0,
            ({
                let g = old(self).guest();
                let due = debug_pending_spec(g.reg(Reg::PendingDebug), g.reg(Reg::Dr7));
                &&& d is Injected || d is Intercepted ==> due && g.injection is None && !g.shadow
                &&& d is Refused ==> due && g.shadow
                &&& d is Discarded && g.injection is None ==> !due
            }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    {
        let (pending, dr7) = (self.reg(Reg::PendingDebug), self.reg(Reg::Dr7));
        if pending == 0 {
            return OwnDebug::Nothing;
        }
        if !debug_pending(pending, dr7) {
            // Not at the run's end: a run enters several times, and a guest that enabled the
            // breakpoint in between would take a #DB that never happened.
            self.put_reg(Reg::PendingDebug, 0);
            return OwnDebug::Discarded;
        }
        let plan = self.controls.plan;
        match plan.inject {
            None => {
                if self.controls.shadow {
                    return OwnDebug::Refused;
                }
                let dr6 = self.reg(Reg::Dr6);
                self.put_reg(Reg::Dr6, debug_payload(dr6, pending, dr7));
                self.put_reg(Reg::PendingDebug, 0);
                if self.controls.intercepts.exceptions & 2 != 0 {
                    return OwnDebug::Intercepted;
                }
                let inject = Some(Injection::Exception { vector: 1, error_code: None });
                self.put_plan(Plan { inject, ..plan });
                OwnDebug::Injected
            },
            Some(i) => {
                if matches!(i, Injection::Software { .. }) && self.controls.shadow {
                    OwnDebug::Refused
                } else {
                    self.put_reg(Reg::PendingDebug, 0);
                    OwnDebug::Discarded
                }
            },
        }
    }

    /// `ControlBlock::set_reg`, which keeps the exit pipeline's record too (`take_debug`).
    fn put_reg(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r.fits(v),
        ensures
            final(self).guest() == old(self).guest().with_reg(r, v),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).spec_routed() == old(self).spec_routed(),
    {
        self.write(r, v);
        proof {
            super::proofs::lemma_written(*old(self), *self, r, v);
        }
    }

    /// `ControlBlock::set_plan`, which keeps the exit pipeline's record too (`take_debug`).
    fn put_plan(&mut self, p: Plan)
        ensures
            final(self).guest() == old(self).guest().with_plan(p),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).spec_routed() == old(self).spec_routed(),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.plan = p;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Whether the block's NMI window is open (`spec::window_open`). `note_exit` spends the plan's
    /// injection, so after an exit the run path asks only where `note_exit` returned no interrupted
    /// event, or once it has planned that event again for the next entry.
    pub fn window_open(&self) -> (r: bool)
        ensures
            r == spec::window_open(self.guest()),
    {
        let c = &self.controls;
        c.plan.nmi_window && !c.nmi_blocked && !c.shadow && c.plan.inject.is_none()
    }

    /// Takes the planned injection out of the plan, and returns it, as `Processor::enter` does
    /// where it reports the injection as the interrupted event. Nothing else changes.
    pub fn take_injection(&mut self) -> (i: Option<Injection>)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            i == old(self).guest().injection,
            final(self).guest() == (Guest { injection: None, ..old(self).guest() }),
            final(self).page() == old(self).page(),
            final(self).placement() == old(self).placement(),
            final(self).canonical() == old(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    {
        proof {
            use_type_invariant(&*self);
        }
        let i = self.controls.plan.inject;
        self.controls.plan.inject = None;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
        i
    }

    /// Unblocks NMIs in the block's view, as `Processor::enter` does where it reports an NMI's
    /// delivery as interrupted: its handler doesn't run yet. Nothing else changes.
    pub fn unblock_nmis(&mut self)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).guest() == (Guest { nmi_blocked: false, ..old(self).guest() }),
            final(self).page() == old(self).page(),
            final(self).placement() == old(self).placement(),
            final(self).canonical() == old(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.nmi_blocked = false;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Whether the block steps its guest over an IRET (`start_iret_step`).
    pub fn iret_step(&self) -> (r: bool)
        ensures
            r == self.spec_iret_step(),
    {
        self.controls.iret_step
    }

    /// Starts the step over an IRET, which the run path calls as it composes the step's entry
    /// after the IRET's exit: that entry and those after it leave IRET's intercept off, so that
    /// the IRET runs, until the step ends (`end_iret_step`). Nothing that VMRUN or hv-virt sees
    /// changes.
    pub fn start_iret_step(&mut self)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).guest() == old(self).guest(),
            final(self).page() == old(self).page(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            final(self).efer_bits() == old(self).efer_bits(),
            final(self).spec_iret_step(),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.iret_step = true;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Ends the step over an IRET (`start_iret_step`): NMIs unblock if the IRET `completed`, and if
    /// it faulted, NMIs stay blocked, with IRET's intercept, so that the handler's IRET is caught
    /// too (svm-events-and-paging.md, "Events without virtual NMIs").
    pub fn end_iret_step(&mut self, completed: bool)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).guest() == (Guest {
                nmi_blocked: old(self).guest().nmi_blocked && !completed,
                ..old(self).guest()
            }),
            final(self).page() == old(self).page(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            final(self).efer_bits() == old(self).efer_bits(),
            !final(self).spec_iret_step(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let nmi_blocked = self.controls.nmi_blocked && !completed;
        self.controls.iret_step = false;
        self.controls.nmi_blocked = nmi_blocked;
        proof {
            super::proofs::lemma_controls_keep_regs(*old(self), *self);
        }
    }
}

} // verus!
