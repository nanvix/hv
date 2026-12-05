// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entry checks on a block (T8; docs/architecture/svm-control-blocks.md, "Entry and exit"):
//! VMRUN's consistency checks, as hv-hwspec models them (`hv_hwspec::svm::vmrun`), on the VMCB that
//! an entry composes from the block, and the refusals of view states that the VMCB and the block
//! can't hold, or that the processor doesn't load as the view gives them (`spec`). On a canonical
//! block with no injection, they split into the checks on the block's controls and those on its
//! view's guest state (`proofs::lemma_valid_splits`), as hv-virt's `Processor` asks, and the
//! controls that hv keeps well formed always pass (`proofs::lemma_controls_ok`). `Block::check`
//! computes them.

use hv_hwspec::svm::caps::SvmCaps;
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

use super::{Block, DEBUGCTL_BTF, SVME};
use crate::bits::bit;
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
        proof {
            // The VMCB's EFER sets SVME (`spec::save_of`), which leaves LMA, which VMRUN's CPL reads.
            assert(((efer | 0x1000) & (1u64 << 10u64) != 0) == (efer & (1u64 << 10u64) != 0))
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
        segments && sysenter && tables && cpl == forced && efer & SVME == 0 && debugctl
    }

    /// Whether an entry of the block on a processor with capabilities `caps` passes the entry
    /// checks (`spec::valid`): VMRUN's checks on copies of the VMCB's areas with what the entry
    /// writes there (`spec::entered`), the refusals (`spec::holds`), and the bound on the VP's
    /// IA32_SPEC_CTRL (`spec::spec_ctrl_ok`). It reads the VMCB but leaves it as it is.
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
        let (vi, w) = (self.virtual_interrupt(), self.window_intercepts());
        let (rip, injecting) = (self.entered_rip(), self.controls.plan.inject.is_some());
        let page = ptr_ref(self.vmcb, Tracked(self.perm.borrow()));
        let mut c = page.control;
        c.intercept_misc1 |= w.0;
        c.intercept_misc2 |= 1;
        c.intercept_misc2 |= w.1;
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
        checks::vmrun_checks_pass(caps, &c, &s) && self.holds(caps) && spec_ctrl
            & !self.controls.spec_ctrl_bits == 0
    }
}

} // verus!
