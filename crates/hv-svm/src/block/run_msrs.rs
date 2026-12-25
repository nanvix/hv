// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers that hv switches in software around each VMRUN (V10; docs/architecture/
//! svm-control-blocks.md, "Entry and exit"): the VP's IA32_SPEC_CTRL, where the processor doesn't
//! virtualize it, and its IA32_DEBUGCTL, whose VMCB field VMRUN loads only under LBR
//! virtualization, which hv leaves off. hv-intrinsics' trampoline moves them, as its `Switch`
//! says: a block fills the switch before the run (`Block::prepare_switch`), and takes the VP's
//! values back after it (`Block::conclude_switch`).
//!
//! Every block's filter intercepts the guest's writes to IA32_DEBUGCTL (MSR 1D9h), whatever the
//! policy says (`filter::DEBUGCTL`): the root's AMD table completes BTF alone into the block, a
//! child's writes go through hv-vp's `write_debugctl`, which ignores LBR and BTF, and the exit
//! layer completes a write that a policy lets run natively (`exits::msr`). So in a run, only the
//! guest's #DBs change the MSR: a delivered #DB clears LBR and BTF (APM Vol. 2 §13.1.6.1,
//! §13.1.6.2), an injected one included, since VMRUN treats an injected event as one that occurred
//! in the guest (§15.20), and no VP's value sets LBR. §15.12.2 lets a #DB that hv intercepts write
//! DR6 and DR7 and is silent on the MSR, but none runs with BTF loaded: the root intercepts #DB
//! only while hv's own single step is armed, which loads BTF clear and so switches nothing, and a
//! child's value is 0. The trampoline reads the MSR back where it loaded the VP's value, and the
//! block takes BTF's clear from it, and no other bit. Reads run natively, and see the value that
//! the trampoline loaded: the block's, but with BTF clear while a single step is armed. The step's
//! one instruction can't read it, since a step never runs RDMSR or WRMSR
//! (`hv_hwspec::insn::step_skip`), and the step's run switches nothing, since the VP's value sets
//! no bit but BTF, so the block keeps the guest's own BTF: the run path carries the switch's flag
//! across the run into `Block::conclude_switch` (`Runner::enter_once`), which then takes nothing
//! back.

use hv_hwspec::svm::caps::SvmCaps;
use hv_intrinsics::svm::Switch;
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::caps as virt;
use hv_virt::guest::Reg;
#[cfg(verus_only)]
use hv_virt::guest::spec::Guest;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

#[cfg(verus_only)]
use super::Controls;
#[cfg(verus_only)]
use super::entry::spec::{controls_ok, entered, spec_ctrl_ok, valid};
use super::{Block, DEBUGCTL_BTF, page_mut};
#[cfg(verus_only)]
use crate::cpu::State;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// IA32_DEBUGCTL as the trampoline loads it for block `b`'s run, with a single step `armed` or not
/// (`spec::debugctl`).
pub fn debugctl(b: &Block, armed: bool) -> (v: u64)
    ensures
        v == spec::debugctl(b.guest(), armed),
{
    let d = b.reg(Reg::DebugCtl);
    if armed {
        d & !DEBUGCTL_BTF
    } else {
        d
    }
}

impl Block {
    /// Moves the VP's IA32_SPEC_CTRL to where a processor that virtualizes the MSR if `virtualized`
    /// keeps it (`virtualizes_spec_ctrl`): the VMCB's SPEC_CTRL field, which VMRUN loads, or beside
    /// the VMCB, where the trampoline switches it and the entry writes the field as 0. Every
    /// processor that runs guests has the bootstrap processor's capabilities, so a VP's block finds
    /// the same on each, and this changes nothing; the run path calls it before each entry so that
    /// it needn't trust that. Nothing else that hv-virt, the entry checks, or the run path read
    /// changes.
    pub fn adopt_spec_ctrl(&mut self, virtualized: bool)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).virtualizes_spec_ctrl() == virtualized,
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).guest() == old(self).guest(),
            final(self).placement() == old(self).placement(),
            final(self).canonical() == old(self).canonical(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            forall|c: SvmCaps| #[trigger] valid(c, *final(self)) == valid(c, *old(self)),
            forall|c: SvmCaps| #[trigger]
                controls_ok(c, *final(self)) == controls_ok(c, *old(self)),
            final(self).page().reserved_6e8 == old(self).page().reserved_6e8,
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).flush_due() == old(self).flush_due(),
            final(self).asid_given_up() == old(self).asid_given_up(),
            final(self).spec_tag() == old(self).spec_tag(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.controls.spec_ctrl_virtualized != virtualized {
            if virtualized {
                let v = self.controls.spec_ctrl;
                let p = page_mut(self.vmcb, &mut self.perm);
                p.save.spec_ctrl = v;
            } else {
                let p = ptr_ref(self.vmcb, Tracked(self.perm.borrow()));
                self.controls.spec_ctrl = p.save.spec_ctrl;
            }
            self.controls.spec_ctrl_virtualized = virtualized;
        }
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
            assert forall|c: SvmCaps| #[trigger] entered(c, *self) == entered(c, *old(self)) by {}
        }
    }

    /// Fills `s`, the run's trampoline switch, which the CPU's mitigations made, with the VP's
    /// values (`spec::guest_spec_ctrl`, `spec::debugctl`): its IA32_SPEC_CTRL for the trampoline's
    /// WRMSR, or hv's own where the processor virtualizes the MSR, since the VMCB's SPEC_CTRL field
    /// then holds the VP's, which VMRUN loads; and its IA32_DEBUGCTL, with BTF clear while a single
    /// step is `armed`, which the trampoline switches where it isn't hv's, 0. The entry checks on a
    /// processor with capabilities `caps` passed, so the value sets no bit but BTF, which a WRMSR
    /// takes on every processor (`entry::spec::holds`), and a step's run switches nothing, so that
    /// its exit takes nothing back (`conclude_switch`).
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    pub fn prepare_switch(&self, caps: &SvmCaps, armed: bool, s: &mut Switch)
        requires
            valid(*caps, *self),
        ensures
            *final(s) == (Switch {
                guest_spec_ctrl: spec::guest_spec_ctrl(*self, old(s).host_spec_ctrl),
                guest_debugctl: spec::debugctl(self.guest(), armed),
                debugctl: spec::debugctl(self.guest(), armed) != 0,
                ..*old(s)
            }),
            final(s).guest_debugctl & !DEBUGCTL_BTF == 0,
            armed ==> !final(s).debugctl,
    {
        proof {
            use_type_invariant(self);
        }
        let spec_ctrl = if self.controls.spec_ctrl_virtualized {
            s.host_spec_ctrl
        } else {
            self.controls.spec_ctrl
        };
        let d = debugctl(self, armed);
        proof {
            let r = self.guest().reg(Reg::DebugCtl);
            assert(r & !DEBUGCTL_BTF == 0);
            assert(r & !0x2u64 == 0 ==> (r & !0x2u64) & !0x2u64 == 0) by (bit_vector);
        }
        s.guest_spec_ctrl = spec_ctrl;
        s.guest_debugctl = d;
        s.debugctl = d != 0;
    }

    /// After a #VMEXIT that defined the VMCB's state-save area, so never after SHUTDOWN or a VMRUN
    /// that failed its checks (VMEXIT_INVALID), which the run loop reads in EXITCODE first, and for
    /// which it puts back the state from before the entry instead, through switch `s`: takes the
    /// VP's IA32_SPEC_CTRL back from where the run left it (`spec::taken`), and checks that it sets
    /// only the block's bits, as the guest's WRMSR, which faults on any other, should have left it;
    /// and, where the trampoline switched IA32_DEBUGCTL (`switched`), takes back the clear of BTF
    /// that a #DB in the guest made there, and no other change of the MSR, so the VP's value gains
    /// no bit (`spec::debugctl_taken`). Returns false, changing nothing, where IA32_SPEC_CTRL sets
    /// another bit, for the caller to put back the state from before the entry and to report the
    /// exit as unsupported. It changes nothing else of the block.
    ///
    /// `switched` is `s.debugctl` as `prepare_switch` set it before the run, which the caller
    /// carries across the run: the trampoline's contract (`vmrun_guest`) says nothing of the flag
    /// after it, and a run that switched nothing, a step's among them, takes nothing back.
    pub fn conclude_switch(&mut self, s: &Switch, switched: bool) -> (ok: bool)
        ensures
            ok == (spec::taken(*old(self), *s) & !old(self).spec_ctrl_bits() == 0),
            ok ==> final(self).spec_ctrl_view() == spec::taken(*old(self), *s),
            !ok ==> final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            ok ==> spec_ctrl_ok(*final(self)),
            final(self).page() == old(self).page(),
            ok && switched ==> final(self).guest() == (Guest {
                spec_ctrl: final(self).spec_ctrl_view(),
                ..old(self).guest().with_reg(Reg::DebugCtl, spec::debugctl_taken(*old(self), *s))
            }),
            !(ok && switched) ==> final(self).guest() == (Guest {
                spec_ctrl: final(self).spec_ctrl_view(),
                ..old(self).guest()
            }),
            final(self).placement() == old(self).placement(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).entry_rip() == old(self).entry_rip(),
            final(self).spec_kicked() == old(self).spec_kicked(),
            final(self).rewind_rip() == old(self).rewind_rip(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            old(self).exited() ==> final(self).exited(),
            ok ==> final(self).state() == (State {
                spec_ctrl: spec::taken(*old(self), *s),
                debugctl: final(self).state().debugctl,
                ..old(self).state()
            }),
            final(self).spec_routed() == old(self).spec_routed(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let taken = self.taken_spec_ctrl(s);
        let ok = taken & !self.controls.spec_ctrl_bits == 0;
        if ok && !self.controls.spec_ctrl_virtualized {
            self.take_spec_ctrl(taken);
        }
        if ok && switched {
            self.take_btf_clear(s.guest_debugctl);
        }
        ok
    }

    /// The VP's IA32_SPEC_CTRL as the block's run through switch `s` left it (`spec::taken`).
    fn taken_spec_ctrl(&self, s: &Switch) -> (v: u64)
        ensures
            v == spec::taken(*self, *s),
    {
        proof {
            use_type_invariant(self);
        }
        if self.controls.spec_ctrl_virtualized {
            self.spec_ctrl()
        } else if s.spec_ctrl {
            s.guest_spec_ctrl
        } else {
            self.controls.spec_ctrl
        }
    }

    /// Makes `v` the value beside the VMCB, which is the VP's IA32_SPEC_CTRL where the processor
    /// doesn't virtualize the MSR, and changes nothing else of the block.
    fn take_spec_ctrl(&mut self, v: u64)
        requires
            !old(self).virtualizes_spec_ctrl(),
        ensures
            *final(self) == (Block {
                controls: Controls { spec_ctrl: v, ..old(self).controls },
                ..*old(self)
            }),
            final(self).guest() == (Guest { spec_ctrl: v, ..old(self).guest() }),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.spec_ctrl = v;
        proof {
            super::proofs::lemma_controls_keep_regs(*old(self), *self);
        }
    }

    /// Clears BTF in the VP's IA32_DEBUGCTL where `read`, the value that the trampoline read back,
    /// has it clear, and changes nothing else of the block.
    fn take_btf_clear(&mut self, read: u64)
        ensures
            *final(self) == (Block { debugctl: final(self).debugctl, ..*old(self) }),
            final(self).guest() == old(self).guest().with_reg(
                Reg::DebugCtl,
                old(self).guest().reg(Reg::DebugCtl) & (read | !DEBUGCTL_BTF),
            ),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.debugctl &= read | !DEBUGCTL_BTF;
        proof {
            hv_virt::guest::proofs::lemma_regs(Reg::DebugCtl);
            let v = self.debugctl;
            assert(self.guest().regs =~= old(self).guest().regs.insert(Reg::DebugCtl, v));
        }
    }
}

} // verus!
