// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's completion of an intercepted instruction does to a block (V8;
//! docs/architecture/svm-control-blocks.md, "Exits"): the code mode that decoding the instruction
//! needs (`Block::mode`); its retirement, as the processor's own would have been
//! (`Block::complete_insn`); and a fresh ASID at the next entry, where the completion changed what
//! the guest's TLB may hold (`Block::flush_asid_on_entry`). The hooks also read what the block
//! holds for them: the filter's decision for an MSR access (`Block::msr_exits`), the bits of
//! IA32_EFER that the guest may set (`Block::efer_bits`), and its intercepts (`Block::intercepts`).

use hv_hwspec::insn::Mode;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
#[cfg(verus_only)]
use hv_virt::guest::spec::{Guest, ran};
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;

use super::{Block, SVME};
use crate::bits::bit;

verus! {

/// The code mode of guest `g`, which decoding its instructions needs: 64-bit code where IA32_EFER.LMA
/// and CS.L are set; 16-bit code in real and virtual-8086 mode; and otherwise legacy or
/// compatibility code, with CS.D's default operand size (hv-hwspec's `insn::Mode`).
pub open spec fn mode(g: Guest) -> Mode {
    let (cr0, rflags, efer) = (g.reg(Reg::Cr0), g.reg(Reg::Rflags), g.reg(Reg::Efer));
    let cs = g.reg(Reg::Attributes(Name::Cs));
    if hv_hwspec::bits::bit(efer, 10) && hv_hwspec::bits::bit(cs, 13) {
        Mode::Long
    } else if !hv_hwspec::bits::bit(cr0, 0) || (hv_hwspec::bits::bit(rflags, 17)
        && !hv_hwspec::bits::bit(efer, 10)) {
        Mode::Legacy { d: false }
    } else {
        Mode::Legacy { d: hv_hwspec::bits::bit(cs, 14) }
    }
}

/// RIP past an instruction of `len` bytes at `rip` in code `mode`: all 64 bits in 64-bit code, and
/// EIP's 32 bits elsewhere, whatever CS.D says, as the processor retires an instruction there, and
/// as hv-vp's shared completion does: in 16-bit code, RIP past FFFFh fails the next fetch's segment
/// limit check rather than wrapping.
pub open spec fn next_rip(mode: Mode, rip: u64, len: u8) -> u64 {
    let next = if rip + len <= u64::MAX {
        (rip + len) as u64
    } else {
        (rip + len - 0x1_0000_0000_0000_0000) as u64
    };
    match mode {
        Mode::Long => next,
        Mode::Legacy { .. } => next & 0xffff_ffff,
    }
}

/// Retiring an instruction in guest `g` raises a single-step trap: RFLAGS.TF is set, and
/// IA32_DEBUGCTL.BTF, which would keep it for branches, is clear.
pub open spec fn steps(g: Guest) -> bool {
    hv_hwspec::bits::bit(g.reg(Reg::Rflags), 8) && !hv_hwspec::bits::bit(g.reg(Reg::DebugCtl), 1)
}

/// Guest `g` once it retires an instruction of `len` bytes that hv completed, as the processor
/// would have: RIP past it; RFLAGS.RF clear, as after every instruction that completes; the
/// interrupt shadow over; and the single-step trap pending where `steps` says so, which hv
/// delivers itself (`Reg::PendingDebug`'s bit 4, V9).
pub open spec fn completed(g: Guest, len: u8) -> Guest {
    let pending = if steps(g) {
        g.reg(Reg::PendingDebug) | 0x10
    } else {
        g.reg(Reg::PendingDebug)
    };
    let rip = next_rip(mode(g), g.reg(Reg::Rip), len);
    let h = g.with_reg(Reg::Rip, rip).with_reg(Reg::Rflags, g.reg(Reg::Rflags) & !0x1_0000u64);
    Guest { shadow: false, ..h.with_reg(Reg::PendingDebug, pending) }
}

/// Retiring an instruction changes guest `g` only as a run of the guest may (hv-virt's `ran`).
pub proof fn lemma_completed_runs(g: Guest, len: u8)
    requires
        g.injection is None,
    ensures
        ran(g, completed(g, len)),
{
    let c = completed(g, len);
    assert(c.reg(Reg::Cr0) == g.reg(Reg::Cr0) && c.reg(Reg::Cr4) == g.reg(Reg::Cr4));
}

impl Block {
    /// The guest's code mode (`mode`).
    pub fn mode(&self) -> (m: Mode)
        ensures
            m == mode(self.guest()),
    {
        let (cr0, rflags, efer) = (self.reg(Reg::Cr0), self.reg(Reg::Rflags), self.reg(Reg::Efer));
        let cs = self.reg(Reg::Attributes(Name::Cs));
        if bit(efer, 10) && bit(cs, 13) {
            Mode::Long
        } else if !bit(cr0, 0) || (bit(rflags, 17) && !bit(efer, 10)) {
            Mode::Legacy { d: false }
        } else {
            Mode::Legacy { d: bit(cs, 14) }
        }
    }

    /// Retires the intercepted instruction, of `len` bytes, that hv completed (`completed`). Every
    /// completion that doesn't fault calls it, before it applies an access that changes the code
    /// mode (CR0.PE, EFER.LMA, or CS): the processor retires an instruction in the mode that it ran
    /// in, so RIP wraps at 64 bits in 64-bit code and at 32 bits elsewhere (`next_rip`).
    pub fn complete_insn(&mut self, len: u8)
        ensures
            final(self).guest() == completed(old(self).guest(), len),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: hv_virt::caps::Caps| #[trigger]
                final(self).filter_ok(c) == old(self).filter_ok(c),
    {
        let m = self.mode();
        let (rip, rflags) = (self.reg(Reg::Rip), self.reg(Reg::Rflags));
        let (before, debugctl) = (self.reg(Reg::PendingDebug), self.reg(Reg::DebugCtl));
        let wrapped = if rip <= u64::MAX - len as u64 {
            rip + len as u64
        } else {
            rip - (u64::MAX - len as u64) - 1
        };
        let next = match m {
            Mode::Long => wrapped,
            Mode::Legacy { .. } => wrapped & 0xffff_ffff,
        };
        assert(next == next_rip(m, rip, len));
        proof {
            assert((before | 0x10) < 0x20) by (bit_vector)
                requires
                    before < 0x20,
            ;
        }
        let pending = if bit(rflags, 8) && !bit(debugctl, 1) {
            before | 0x10
        } else {
            before
        };
        self.set_reg(Reg::Rip, next);
        self.set_reg(Reg::Rflags, rflags & !0x1_0000u64);
        self.set_reg(Reg::PendingDebug, pending);
        let nmi_blocked = self.interruptibility().nmi_blocked;
        self.set_blocking(false, nmi_blocked);
    }

    /// Makes the block's next entry use a fresh ASID, which drops every translation that the
    /// guest's TLB may hold, global ones included, where an instruction that hv completed would
    /// have flushed them (hv-hwspec's `svm::cr::flushes_all`), or where the VMM must flush them
    /// after it changes the guest's paging in the VMCB (`svm::cr::vmm_must_flush`). The run path
    /// (V10) takes the request.
    pub fn flush_asid_on_entry(&mut self)
        ensures
            final(self).guest() == old(self).guest(),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: hv_virt::caps::Caps| #[trigger]
                final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).asid_flush_requested(),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.fresh_asid = true;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Whether the block's next entry is to use a fresh ASID (`flush_asid_on_entry`).
    pub fn asid_flush(&self) -> (r: bool)
        ensures
            r == self.asid_flush_requested(),
    {
        self.controls.fresh_asid
    }

    /// Whether the block is a child VP's (`Block::new`): a child's run sets no bit of its
    /// IA32_DEBUGCTL (hv-virt's `Processor::enter`), which the completion of a write to that MSR
    /// keeps.
    pub fn child(&self) -> (c: bool)
        ensures
            c == self.placement().child,
    {
        self.controls.child
    }

    /// Whether an access to MSR `msr`, a write if `write`, exits to hv's interface, as the block's
    /// filter decides. The MSRPM intercepts IA32_EFER, and IA32_DEBUGCTL's writes, whatever the
    /// filter decides, so hv completes their accesses that this says don't exit.
    pub fn msr_exits(&self, msr: u32, write: bool) -> (r: bool)
        ensures
            r == (self.guest().filter.msr)(msr, write),
    {
        self.controls.filter.msr_exits(msr, write)
    }

    /// What the block intercepts (hv-virt's `Intercepts`), which the completion of ICEBP reads:
    /// its #DB exits only where the block intercepts #DB.
    pub fn intercepts(&self) -> (x: Intercepts)
        ensures
            x == self.guest().intercepts,
    {
        self.controls.intercepts
    }

    /// The bits of IA32_EFER that the VP's guest may set, as `Block::new` was told: never SVME,
    /// which the mask keeps out without an invariant.
    pub open(super) spec fn spec_efer_bits(&self) -> u64 {
        self.controls.efer_bits & !SVME
    }

    /// The bits of IA32_EFER that the guest may set (`GuestBits::efer`), which never include SVME.
    #[verifier::when_used_as_spec(spec_efer_bits)]
    pub fn efer_bits(&self) -> (v: u64)
        ensures
            v == self.spec_efer_bits(),
            v & SVME == 0,
    {
        let bits = self.controls.efer_bits;
        assert((bits & !0x1000u64) & 0x1000 == 0) by (bit_vector);
        bits & !SVME
    }
}

} // verus!
