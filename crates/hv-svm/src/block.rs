// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The SVM control block (hv-virt's `ControlBlock`): a VP's VMCB, hv's typed shadow of the VP's
//! guest state, in a frame of hv's that VMRUN reads in place, with the guest registers that the
//! VMCB lacks beside it (docs/architecture/svm-control-blocks.md, "Control blocks").
//!
//! hv-virt's view of the block's registers decodes the VMCB's fields with the block's own
//! (`spec`, with `view::spec`), and `Block::read` reads each register so. The block reaches its
//! VMCB through a permission, which its type invariant ties to the VMCB's address, so no block
//! method needs a precondition to reach it.
//!
//! Beside the VMCB, the block holds the general registers but RAX and RSP; DR0 to DR3;
//! IA32_DEBUGCTL, whose VMCB field VMRUN loads only under LBR virtualization, which hv leaves off;
//! the pending debug exceptions, which hv delivers itself at entry (V9); the bits of the SYSENTER
//! MSRs that VMLOAD and VMSAVE don't move, SYSENTER_CS's bits 31:16 and SYSENTER_ESP's and
//! SYSENTER_EIP's bits 63:32; and each segment's attribute bits 11:8 in hv-virt's view, which VMX
//! reserves and the VMCB has no room for. VMRUN's checks (V7) refuse a guest that sets any of those
//! bits, as VMX's checks do for the attributes. hv-virt's SS.DPL, which is VMX's CPL, is the VMCB's
//! CPL field, which the processor reads instead of SS's DPL (§15.5.1).

use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_ref};

use crate::view;
use crate::vmcb::{Save, Segment, Vmcb};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A VP's control block.
pub struct Block {
    /// The physical address of the VMCB, which names it to the processor.
    pa: u64,
    /// The VMCB where hv reaches it, and the permission to reach it.
    vmcb: *mut Vmcb,
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    perm: Tracked<PointsTo<Vmcb>>,
    /// The general registers by number, but RAX (0) and RSP (4), which the VMCB holds.
    gprs: [u64; 16],
    /// DR0 to DR3.
    dr: [u64; 4],
    debugctl: u64,
    /// The pending debug exceptions, in bits 4:0 (`Reg::PendingDebug`).
    pending_debug: u8,
    /// SYSENTER_CS's bits 31:16, and SYSENTER_ESP's and SYSENTER_EIP's bits 63:32.
    sysenter_cs_high: u16,
    sysenter_esp_high: u32,
    sysenter_eip_high: u32,
    /// Each segment's attribute bits 11:8 in hv-virt's view, by `spec::number`.
    reserved: [u8; 8],
}

/// The number of segment register `n` (`spec::number`).
fn number(n: Name) -> (i: usize)
    ensures
        i == spec::number(n),
    no_unwind
{
    match n {
        Name::Es => 0,
        Name::Cs => 1,
        Name::Ss => 2,
        Name::Ds => 3,
        Name::Fs => 4,
        Name::Gs => 5,
        Name::Ldtr => 6,
        Name::Tr => 7,
    }
}

/// Segment register `n` of `s`.
fn segment(s: &Save, n: Name) -> (d: &Segment)
    ensures
        *d == spec::segment(*s, n),
    no_unwind
{
    match n {
        Name::Es => &s.es,
        Name::Cs => &s.cs,
        Name::Ss => &s.ss,
        Name::Ds => &s.ds,
        Name::Fs => &s.fs,
        Name::Gs => &s.gs,
        Name::Ldtr => &s.ldtr,
        Name::Tr => &s.tr,
    }
}

impl Block {
    /// A block whose VMCB is the frame at physical address `pa`, which hv reaches at `vmcb` through
    /// `perm`, with the registers beside it 0.
    pub fn new(pa: u64, vmcb: *mut Vmcb, perm: Tracked<PointsTo<Vmcb>>) -> (b: Block)
        requires
            perm@.ptr() == vmcb,
            perm@.is_init(),
        ensures
            b.spec_pa() == pa,
            b.page() == perm@.value(),
            b.beside_clear(),
    {
        Block {
            pa,
            vmcb,
            perm,
            gprs: [0;16],
            dr: [0;4],
            debugctl: 0,
            pending_debug: 0,
            sysenter_cs_high: 0,
            sysenter_esp_high: 0,
            sysenter_eip_high: 0,
            reserved: [0;8],
        }
    }

    /// The VMCB's physical address, which VMRUN, VMLOAD, and VMSAVE take.
    pub fn pa(&self) -> (pa: u64)
        ensures
            pa == self.spec_pa(),
    {
        self.pa
    }

    /// Guest register `r` (`spec::Block::reg_view`).
    pub fn read(&self, r: Reg) -> (v: u64)
        requires
            r.wf(),
        ensures
            v == self.reg_view(r),
            r.fits(v),
    {
        proof {
            use_type_invariant(self);
            proofs::lemma_fits(*self, r);
        }
        let s = &ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save;
        match r {
            Reg::Gpr(n) => if n == 0 {
                s.rax
            } else if n == 4 {
                s.rsp
            } else {
                self.gprs[n as usize]
            },
            Reg::Rip => s.rip,
            Reg::Rflags => s.rflags,
            Reg::Cr0 => s.cr0,
            Reg::Cr2 => s.cr2,
            Reg::Cr3 => s.cr3,
            Reg::Cr4 => s.cr4,
            Reg::Dr(n) => self.dr[n as usize],
            Reg::Dr6 => s.dr6,
            Reg::Dr7 => s.dr7,
            Reg::PendingDebug => (self.pending_debug & 0x1f) as u64,
            Reg::Efer => s.efer,
            Reg::Pat => s.g_pat,
            Reg::DebugCtl => self.debugctl,
            Reg::SysenterCs => ((self.sysenter_cs_high as u64) << 16) | (s.sysenter_cs & 0xffff),
            Reg::SysenterEsp => ((self.sysenter_esp_high as u64) << 32) | (s.sysenter_esp
                & 0xffff_ffff),
            Reg::SysenterEip => ((self.sysenter_eip_high as u64) << 32) | (s.sysenter_eip
                & 0xffff_ffff),
            Reg::Selector(n) => segment(s, n).selector as u64,
            Reg::Base(n) => segment(s, n).base,
            Reg::Limit(n) => segment(s, n).limit as u64,
            Reg::Attributes(n) => {
                let a = view::attributes(segment(s, n).attributes, self.reserved[number(n)]);
                match n {
                    Name::Ss => (a & !0x60u64) | (((s.cpl as u64) & 3) << 5),
                    _ => a,
                }
            },
            Reg::GdtrBase => s.gdtr.base,
            Reg::GdtrLimit => (s.gdtr.limit & 0xffff) as u64,
            Reg::IdtrBase => s.idtr.base,
            Reg::IdtrLimit => (s.idtr.limit & 0xffff) as u64,
        }
    }
}

} // verus!
