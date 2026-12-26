// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entry checks on a block (T8; docs/architecture/svm-control-blocks.md, "Entry and exit"):
//! VMRUN's consistency checks, as hv-hwspec models them (`hv_hwspec::svm::vmrun`), on the VMCB that
//! an entry composes from the block, and the refusals of view states that the VMCB and the block
//! can't hold, or that the processor doesn't load as the view gives them (`spec`). On a canonical
//! block with no injection, they split into the checks on the block's controls and those on its
//! view's guest state (`proofs::lemma_valid_splits`), as hv-virt's `Processor` asks, and the
//! controls that hv keeps well formed always pass (`proofs::lemma_controls_ok`). `Block::check`
//! computes them, and `Block::compose` writes what each entry writes in full before VMRUN
//! (`spec::composed`), which passes VMRUN's checks exactly when the block does
//! (`proofs::lemma_composed_checks`).

use hv_hwspec::svm::caps::SvmCaps;
#[cfg(verus_keep_ghost)]
use hv_hwspec::svm::caps::spec_ctrl_virt;
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::caps::Caps;
use hv_virt::event::{Injection, debug_pending};
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

use super::{Block, DEBUGCTL_BTF, RFLAGS_HELD, SVME, page_mut};
use crate::bits::bit;
use crate::intercepts::{INVLPGB, SMI, Vectors};
use crate::{checks, view};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// EVENTINJ for injection `i` (`spec::eventinj`).
pub fn eventinj(i: Option<Injection>) -> (e: u64)
    ensures
        e == spec::eventinj(i),
{
    match i {
        None => 0,
        Some(Injection::Interrupt { vector }) => 0x8000_0000 | vector as u64,
        Some(Injection::Nmi) => 0x8000_0202,
        Some(Injection::Exception { vector, error_code }) => match error_code {
            Some(code) => ((code as u64) << 32u64) | 0x8000_0b00 | vector as u64,
            None => 0x8000_0300 | vector as u64,
        },
        Some(Injection::Software { vector, exception, .. }) => if exception {
            0x8000_0300 | vector as u64
        } else {
            0x8000_0400 | vector as u64
        },
    }
}

/// Whether `addr` is canonical on a processor with capabilities `caps` (hv-hwspec's
/// `caps::canonical`).
fn canonical(caps: &SvmCaps, addr: u64) -> (r: bool)
    requires
        1 <= caps.linear_width <= 64,
    ensures
        r == hv_hwspec::svm::caps::canonical(*caps, addr),
{
    let shift = caps.linear_width - 1;
    let high = addr >> shift;
    high == 0 || high == u64::MAX >> shift
}

impl Block {
    /// Whether segment register `n` of the block's view is one that the VMCB and the block hold,
    /// and that an exit gives back (`spec::segment_holds`), for the view's CPL `cpl` and with
    /// `v86` telling whether the guest is in virtual-8086 mode.
    fn segment_holds(&self, caps: &SvmCaps, n: Name, cpl: u8, v86: bool) -> (ok: bool)
        requires
            1 <= caps.linear_width <= 64,
            cpl == spec::view_cpl(self.guest().state()),
            v86 == spec::v86(self.guest().state()),
        ensures
            ok == spec::segment_holds(*caps, self.guest().state(), n),
    {
        let (attributes, limit, base) = (
            self.reg(Reg::Attributes(n)),
            self.reg(Reg::Limit(n)),
            self.reg(Reg::Base(n)),
        );
        let a = view::vmcb_attributes(attributes);
        let normal = view::normalized(n, a, limit as u32, cpl, v86) == a;
        let base_ok = match n {
            Name::Es | Name::Cs | Name::Ss | Name::Ds => base >> 32 == 0,
            _ => canonical(caps, base),
        };
        let limit_ok = attributes & 0x80 == 0 || limit <= 0xf_ffff || limit & 0xfff == 0xfff;
        (attributes >> 8) & 0xf == 0 && normal && limit_ok && base_ok
    }

    /// Whether the block's view is one that the VMCB and the block hold, and that an exit gives
    /// back (`spec::holds`).
    fn holds(&self, caps: &SvmCaps) -> (ok: bool)
        requires
            1 <= caps.linear_width <= 64,
        ensures
            ok == spec::holds(*caps, self.guest().state()),
    {
        // SS's DPL is the CPL field, which VMRUN replaces in real and virtual-8086 mode.
        let cpl = ((self.reg(Reg::Attributes(Name::Ss)) >> 5) & 3) as u8;
        let (cr0, rflags, efer) = (self.reg(Reg::Cr0), self.reg(Reg::Rflags), self.reg(Reg::Efer));
        let v86 = bit(cr0, 0) && bit(rflags, 17) && !bit(efer, 10);
        let fixed = rflags & !RFLAGS_HELD == 2;
        // VM only where it selects virtual-8086 mode (`spec::vm_ok`).
        let vm = !bit(rflags, 17) || (bit(cr0, 0) && !bit(efer, 10));
        let flags = fixed && vm;
        proof {
            // The VMCB's EFER sets SVME (`spec::save_of`), which leaves LMA, which VMRUN's CPL reads.
            assert(((efer | 0x1000) & (1u64 << 10u64) != 0) == (efer & (1u64 << 10u64) != 0))
                by (bit_vector);
            assert((rflags & !0x3f_7fd5u64 == 2) == ((rflags & 0x3f_7fd5u64) | 2 == rflags))
                by (bit_vector);
        }
        let (es, cs, ss, ds) = (
            self.segment_holds(caps, Name::Es, cpl, v86),
            self.segment_holds(caps, Name::Cs, cpl, v86),
            self.segment_holds(caps, Name::Ss, cpl, v86),
            self.segment_holds(caps, Name::Ds, cpl, v86),
        );
        let (fs, gs, ldtr, tr) = (
            self.segment_holds(caps, Name::Fs, cpl, v86),
            self.segment_holds(caps, Name::Gs, cpl, v86),
            self.segment_holds(caps, Name::Ldtr, cpl, v86),
            self.segment_holds(caps, Name::Tr, cpl, v86),
        );
        let segments = es && cs && ss && ds && fs && gs && ldtr && tr;
        proof {
            let s = self.guest().state();
            if segments {
                assert forall|n: Name| #[trigger] spec::segment_holds(*caps, s, n) by {
                    match n {
                        Name::Es => {},
                        Name::Cs => {},
                        Name::Ss => {},
                        Name::Ds => {},
                        Name::Fs => {},
                        Name::Gs => {},
                        Name::Ldtr => {},
                        Name::Tr => {},
                    }
                }
            }
        }
        let sysenter = self.reg(Reg::SysenterCs) >> 16 == 0 && self.reg(Reg::SysenterEsp) >> 32 == 0
            && self.reg(Reg::SysenterEip) >> 32 == 0;
        let tables = canonical(caps, self.reg(Reg::GdtrBase)) && canonical(
            caps,
            self.reg(Reg::IdtrBase),
        );
        let forced = if !bit(cr0, 0) {
            0
        } else if bit(rflags, 17) && !bit(efer, 10) {
            3
        } else {
            cpl
        };
        let debugctl = self.reg(Reg::DebugCtl) & !DEBUGCTL_BTF == 0;
        flags && segments && sysenter && tables && cpl == forced && efer & SVME == 0 && debugctl
    }

    /// Whether an entry of the block on a processor with capabilities `caps` passes the entry
    /// checks (`spec::valid`): VMRUN's checks on copies of the VMCB's areas with what the entry
    /// writes there (`spec::entered`), the refusals (`spec::holds`, `spec::debug_in_shadow`), and the
    /// bound on the VP's IA32_SPEC_CTRL (`spec::spec_ctrl_ok`). It reads the VMCB but leaves it as it
    /// is.
    pub fn check(&self, caps: &SvmCaps) -> (ok: bool)
        requires
            caps.phys_width < 64,
            1 <= caps.linear_width <= 64,
        ensures
            ok == spec::valid(*caps, *self),
    {
        proof {
            use_type_invariant(self);
        }
        let spec_ctrl = self.spec_ctrl();
        let vi = self.virtual_interrupt();
        let x = self.entry_vectors();
        let (rip, injecting) = (self.entered_rip(), self.controls.plan.inject.is_some());
        let page = ptr_ref(self.vmcb, Tracked(self.perm.borrow()));
        let mut c = page.control;
        c.intercept_cr = x.cr;
        c.intercept_dr = x.dr;
        c.intercept_exceptions = x.exceptions;
        c.intercept_misc1 = x.misc1;
        c.intercept_misc2 = x.misc2;
        c.intercept_misc3 = x.misc3;
        c.guest_asid = 1;
        c.tlb_control = 0;
        c.virtual_interrupt = vi;
        c.interrupt_state = if self.controls.shadow {
            1
        } else {
            0
        };
        c.event_injection = eventinj(self.controls.plan.inject);
        if injecting && bit(caps.features as u64, 3) {
            c.next_rip = rip;
        }
        let mut s = page.save;
        s.rip = rip;
        s.s_cet = 0;
        s.spec_ctrl = if bit(caps.features as u64, 20) {
            spec_ctrl
        } else {
            0
        };
        proof {
            let v = spec::entered(*caps, *self);
            assert(c@ == v.control && s@ == v.save);
        }
        let debug_in_shadow = self.controls.shadow && debug_pending(
            self.reg(Reg::PendingDebug),
            self.reg(Reg::Dr7),
        );
        checks::vmrun_checks_pass(caps, &c, &s) && self.holds(caps) && !debug_in_shadow && spec_ctrl
            & !self.controls.spec_ctrl_bits == 0
    }

    /// The intercept vectors that each entry of the block writes in full, but for those that the
    /// processor and a step add (`spec::entry_vectors`).
    pub fn entry_vectors(&self) -> (x: Vectors)
        ensures
            x == spec::entry_vectors(*self),
    {
        let c = &self.controls;
        let v = Vectors::of(c.intercepts, false);
        let (cr0, cr4) = (self.reg(Reg::Cr0), self.reg(Reg::Cr4));
        let o = view::cr_intercepts(c.cr0_owned, c.cr4_owned, cr0, cr4);
        let w = self.window_intercepts();
        let smi: u32 = if c.child {
            SMI
        } else {
            0
        };
        Vectors {
            cr: v.cr | o.0,
            dr: v.dr,
            exceptions: v.exceptions,
            misc1: v.misc1 | o.1 | w.0 | smi,
            misc2: v.misc2 | 1 | w.1,
            misc3: v.misc3,
        }
    }

    /// Writes what each entry of the block on a processor with capabilities `caps` writes in full
    /// before VMRUN (`spec::composed`): the intercept vectors (`entry_vectors`), with INVLPGB's if
    /// `invlpgb` (Fn8000_0008_EBX[3]) and a step's `step` of exceptions and of vector 3; the
    /// virtual-interrupt word, the interrupt shadow, and the planned injection; ASID `asid` and
    /// TLB_CONTROL `tlb`, which the processor's ASIDs give; S_CET as 0; and SPEC_CTRL's field, the
    /// VP's value where the processor virtualizes IA32_SPEC_CTRL, as the block does, and 0
    /// elsewhere. The view, the entry checks, and what the events layer keeps stay as they were.
    pub fn compose(&mut self, caps: &SvmCaps, invlpgb: bool, step: (u32, u32), asid: u32, tlb: u8)
        requires
            old(self).virtualizes_spec_ctrl() == spec_ctrl_virt(*caps),
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).spec_tag() == old(self).spec_tag(),
            final(self).page()@ == spec::composed(*caps, *old(self), invlpgb, step, asid, tlb),
            spec::entered(*caps, *final(self)) == spec::entered(*caps, *old(self)),
            spec::valid(*caps, *final(self)) == spec::valid(*caps, *old(self)),
            spec::controls_ok(*caps, *final(self)) == spec::controls_ok(*caps, *old(self)),
            final(self).guest() == old(self).guest(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
    {
        let x = self.entry_vectors();
        let invlpgb_bit: u32 = if invlpgb {
            INVLPGB
        } else {
            0
        };
        let vectors = Vectors {
            exceptions: x.exceptions | step.0,
            misc1: x.misc1 | step.1,
            misc3: x.misc3 | invlpgb_bit,
            ..x
        };
        let vi = self.virtual_interrupt();
        let inject = eventinj(self.controls.plan.inject);
        let shadow: u64 = if self.controls.shadow {
            1
        } else {
            0
        };
        let spec_ctrl = if bit(caps.features as u64, 20) {
            self.spec_ctrl()
        } else {
            0
        };
        let words = Words {
            virtual_interrupt: vi,
            interrupt_state: shadow,
            event_injection: inject,
            asid,
            tlb,
            spec_ctrl,
        };
        self.set_entry_words(vectors, words);
    }

    /// Writes the words that each entry writes in full (`compose`): the intercept vectors `x`, and
    /// `w`'s, with S_CET as 0. SPEC_CTRL's field is the VP's value where the block virtualizes
    /// IA32_SPEC_CTRL.
    fn set_entry_words(&mut self, x: Vectors, w: Words)
        requires
            old(self).virtualizes_spec_ctrl() ==> w.spec_ctrl == old(self).spec_ctrl_view(),
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).spec_tag() == old(self).spec_tag(),
            final(self).page()@ == (hv_hwspec::svm::vmcb::Vmcb {
                control: hv_hwspec::svm::vmcb::Control {
                    intercept_cr: x.cr,
                    intercept_dr: x.dr,
                    intercept_exceptions: x.exceptions,
                    intercept_misc1: x.misc1,
                    intercept_misc2: x.misc2,
                    intercept_misc3: x.misc3,
                    guest_asid: w.asid,
                    tlb_control: w.tlb,
                    virtual_interrupt: w.virtual_interrupt,
                    interrupt_state: w.interrupt_state,
                    event_injection: w.event_injection,
                    ..old(self).page()@.control
                },
                save: hv_hwspec::svm::vmcb::Save {
                    s_cet: 0,
                    spec_ctrl: w.spec_ctrl,
                    ..old(self).page()@.save
                },
            }),
            final(self).guest() == old(self).guest(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let p = page_mut(self.vmcb, &mut self.perm);
        p.control.intercept_cr = x.cr;
        p.control.intercept_dr = x.dr;
        p.control.intercept_exceptions = x.exceptions;
        p.control.intercept_misc1 = x.misc1;
        p.control.intercept_misc2 = x.misc2;
        p.control.intercept_misc3 = x.misc3;
        p.control.guest_asid = w.asid;
        p.control.tlb_control = w.tlb;
        p.control.virtual_interrupt = w.virtual_interrupt;
        p.control.interrupt_state = w.interrupt_state;
        p.control.event_injection = w.event_injection;
        p.save.s_cet = 0;
        p.save.spec_ctrl = w.spec_ctrl;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }
}

/// What each entry writes in full beside the intercept vectors (`Block::compose`): the
/// virtual-interrupt word, the interrupt-state word, EVENTINJ, the ASID, TLB_CONTROL, and
/// SPEC_CTRL's field.
struct Words {
    virtual_interrupt: u64,
    interrupt_state: u64,
    event_injection: u64,
    asid: u32,
    tlb: u8,
    spec_ctrl: u64,
}

} // verus!
