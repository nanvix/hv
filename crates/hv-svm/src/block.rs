// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The SVM control block (hv-virt's `ControlBlock`): a VP's VMCB, hv's typed shadow of the VP's
//! guest state, in a frame of hv's that VMRUN reads in place, with the guest registers that the
//! VMCB lacks beside it (docs/architecture/svm-control-blocks.md, "Control blocks").
//!
//! hv-virt's view of the block's registers decodes the VMCB's fields with the block's own
//! (`spec`, with `view::spec`), and `Block::read` reads each register so. `Block::write` changes
//! exactly the register that it writes in the view, and keeps the VMCB's fields that hold
//! registers in the forms that the view decodes (`spec::assigned`). Writing doesn't keep the block
//! valid for an entry: VMRUN's checks (V7) decide that before each entry. The block reaches its
//! VMCB through a permission, which its type invariant ties to the VMCB's address, so no block
//! method needs a precondition to reach it; a setter that hands the permission to a call is
//! `no_unwind`, as Verus asks of such a call.
//!
//! Beside the VMCB, the block holds the general registers but RAX and RSP; DR0 to DR3;
//! IA32_DEBUGCTL, whose VMCB field VMRUN loads only under LBR virtualization, which hv leaves off;
//! the pending debug exceptions, which hv delivers itself at entry (V9); the bits of the SYSENTER
//! MSRs that VMLOAD and VMSAVE don't move, SYSENTER_CS's bits 31:16 and SYSENTER_ESP's and
//! SYSENTER_EIP's bits 63:32; and each segment's attribute bits 11:8 in hv-virt's view, which VMX
//! reserves and the VMCB has no room for. VMRUN's checks refuse a guest that sets any of those
//! bits, as VMX's checks do for the attributes. hv-virt's SS.DPL, which is VMX's CPL, is the VMCB's
//! CPL field, which the processor reads instead of SS's DPL (§15.5.1).

use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_mut_ref, ptr_ref};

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

/// A part of a segment register, as hv-virt names it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Part {
    Selector,
    Base,
    Limit,
    Attributes,
}

/// The VMCB that `perm` reaches at `vmcb`, for changing it.
// Only ghost code reads `perm`, and plain builds erase ghost code.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn page_mut(vmcb: *mut Vmcb, perm: &mut Tracked<PointsTo<Vmcb>>) -> (p: &mut Vmcb)
    requires
        old(perm)@.ptr() == vmcb,
        old(perm)@.is_init(),
    ensures
        final(perm)@.ptr() == vmcb,
        final(perm)@.is_init(),
        *p == old(perm)@.value(),
        *final(p) == final(perm)@.value(),
    no_unwind
{
    ptr_mut_ref(vmcb, Tracked(perm.borrow_mut()))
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

/// Sets part `p` of segment register `d` to `v`, which fits it, the attributes in the VMCB's form.
fn set_part(d: &mut Segment, p: Part, v: u64)
    requires
        p == Part::Selector || p == Part::Attributes ==> v <= 0xffff,
        p == Part::Limit ==> v <= 0xffff_ffff,
    ensures
        *final(d) == spec::with_part(*old(d), p, v),
    no_unwind
{
    match p {
        Part::Selector => d.selector = v as u16,
        Part::Base => d.base = v,
        Part::Limit => d.limit = v as u32,
        Part::Attributes => d.attributes = view::vmcb_attributes(v),
    }
}

/// Sets part `p` of segment register `n` of `s` to `v`, which fits it, and the CPL with SS's
/// attributes: the processor reads the CPL instead of SS's DPL.
fn set_segment_part(s: &mut Save, n: Name, p: Part, v: u64)
    requires
        p == Part::Selector || p == Part::Attributes ==> v <= 0xffff,
        p == Part::Limit ==> v <= 0xffff_ffff,
    ensures
        spec::without_segments(*final(s)) == spec::without_segments(
            spec::with_cpl(*old(s), n, p, v),
        ),
        forall|t: Name|
            t != n ==> #[trigger] spec::segment(*final(s), t) == spec::segment(*old(s), t),
        spec::segment(*final(s), n) == spec::with_part(spec::segment(*old(s), n), p, v),
    no_unwind
{
    match n {
        Name::Es => set_part(&mut s.es, p, v),
        Name::Cs => set_part(&mut s.cs, p, v),
        Name::Ss => set_part(&mut s.ss, p, v),
        Name::Ds => set_part(&mut s.ds, p, v),
        Name::Fs => set_part(&mut s.fs, p, v),
        Name::Gs => set_part(&mut s.gs, p, v),
        Name::Ldtr => set_part(&mut s.ldtr, p, v),
        Name::Tr => set_part(&mut s.tr, p, v),
    }
    if let (Part::Attributes, Name::Ss) = (p, n) {
        s.cpl = ((v >> 5) & 3) as u8;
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

    /// Sets guest register `r` to `v`, which fits it (`spec::assigned`).
    pub fn write(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r.fits(v),
        ensures
            spec::assigned(*old(self), *final(self), r, v),
    {
        match r {
            Reg::Gpr(_) | Reg::Dr(_) | Reg::DebugCtl | Reg::PendingDebug => self.set_beside(r, v),
            Reg::SysenterCs => self.set_sysenter_cs(v),
            Reg::SysenterEsp => self.set_sysenter_stack(false, v),
            Reg::SysenterEip => self.set_sysenter_stack(true, v),
            Reg::Selector(_) | Reg::Base(_) | Reg::Limit(_) | Reg::Attributes(_) => {
                self.set_segment(r, v)
            },
            Reg::GdtrLimit => self.set_table_limit(false, v),
            Reg::IdtrLimit => self.set_table_limit(true, v),
            _ => self.set_field(r, v),
        }
    }

    /// Sets register `r`, a general register, a debug-address register, IA32_DEBUGCTL, or the
    /// pending debug exceptions. RAX and RSP go into the VMCB, and the others beside it.
    fn set_beside(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r.fits(v),
            r is Gpr || r is Dr || r is DebugCtl || r is PendingDebug,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        match r {
            Reg::Gpr(n) => if n == 0 || n == 4 {
                let p = page_mut(self.vmcb, &mut self.perm);
                if n == 0 {
                    p.save.rax = v;
                } else {
                    p.save.rsp = v;
                }
            } else {
                let mut gprs = self.gprs;
                gprs[n as usize] = v;
                self.gprs = gprs;
            },
            Reg::Dr(n) => {
                let mut dr = self.dr;
                dr[n as usize] = v;
                self.dr = dr;
            },
            Reg::DebugCtl => self.debugctl = v,
            _ => {
                self.pending_debug = v as u8;
                assert(((v as u8) & 0x1f) as u64 == v) by (bit_vector)
                    requires
                        v < 0x20,
                ;
            },
        }
        proof {
            reveal(spec::assigned);
        }
    }

    /// Sets register `r`, which a 64-bit field of the VMCB's state-save area holds whole.
    fn set_field(&mut self, r: Reg, v: u64)
        requires
            r is Rip || r is Rflags || r is Cr0 || r is Cr2 || r is Cr3 || r is Cr4 || r is Dr6
                || r is Dr7 || r is Efer || r is Pat || r is GdtrBase || r is IdtrBase,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let s = &mut page_mut(self.vmcb, &mut self.perm).save;
        match r {
            Reg::Rip => s.rip = v,
            Reg::Rflags => s.rflags = v,
            Reg::Cr0 => s.cr0 = v,
            Reg::Cr2 => s.cr2 = v,
            Reg::Cr3 => s.cr3 = v,
            Reg::Cr4 => s.cr4 = v,
            Reg::Dr6 => s.dr6 = v,
            Reg::Dr7 => s.dr7 = v,
            Reg::Efer => s.efer = v,
            Reg::Pat => s.g_pat = v,
            Reg::GdtrBase => s.gdtr.base = v,
            _ => s.idtr.base = v,
        }
        proof {
            reveal(spec::assigned);
        }
    }

    /// SYSENTER_CS: bits 15:0 in the VMCB, and bits 31:16 beside it.
    fn set_sysenter_cs(&mut self, v: u64)
        requires
            v <= 0xffff_ffff,
        ensures
            spec::assigned(*old(self), *final(self), Reg::SysenterCs, v),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        self.sysenter_cs_high = (v >> 16) as u16;
        let p = page_mut(self.vmcb, &mut self.perm);
        p.save.sysenter_cs = v & 0xffff;
        proof {
            assert(((((v >> 16) as u16) as u64) << 16) | ((v & 0xffff) & 0xffff) == v && v & 0xffff
                <= 0xffff) by (bit_vector)
                requires
                    v <= 0xffff_ffff,
            ;
            reveal(spec::assigned);
        }
    }

    /// SYSENTER_EIP if `eip`, else SYSENTER_ESP: bits 31:0 in the VMCB, and bits 63:32 beside it.
    fn set_sysenter_stack(&mut self, eip: bool, v: u64)
        ensures
            spec::assigned(
                *old(self),
                *final(self),
                if eip {
                    Reg::SysenterEip
                } else {
                    Reg::SysenterEsp
                },
                v,
            ),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let high = (v >> 32) as u32;
        if eip {
            self.sysenter_eip_high = high;
        } else {
            self.sysenter_esp_high = high;
        }
        let p = page_mut(self.vmcb, &mut self.perm);
        if eip {
            p.save.sysenter_eip = v & 0xffff_ffff;
        } else {
            p.save.sysenter_esp = v & 0xffff_ffff;
        }
        proof {
            assert(((((v >> 32) as u32) as u64) << 32) | ((v & 0xffff_ffff) & 0xffff_ffff) == v && v
                & 0xffff_ffff <= 0xffff_ffff) by (bit_vector);
            reveal(spec::assigned);
        }
    }

    /// IDTR's limit if `idt`, else GDTR's: bits 15:0 of the VMCB's field, whose other bits stay 0.
    fn set_table_limit(&mut self, idt: bool, v: u64)
        requires
            v <= 0xffff,
        ensures
            spec::assigned(
                *old(self),
                *final(self),
                if idt {
                    Reg::IdtrLimit
                } else {
                    Reg::GdtrLimit
                },
                v,
            ),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let p = page_mut(self.vmcb, &mut self.perm);
        if idt {
            p.save.idtr.limit = v as u32;
        } else {
            p.save.gdtr.limit = v as u32;
        }
        proof {
            assert(((v as u32) & 0xffff) as u64 == v && v as u32 <= 0xffff) by (bit_vector)
                requires
                    v <= 0xffff,
            ;
            reveal(spec::assigned);
        }
    }

    /// Sets register `r`, a part of a segment register. A segment's attributes go into the VMCB in
    /// its form, with bits 11:8 beside it, and SS's DPL is the CPL too.
    fn set_segment(&mut self, r: Reg, v: u64)
        requires
            r.fits(v),
            r is Selector || r is Base || r is Limit || r is Attributes,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let (n, part) = match r {
            Reg::Selector(n) => (n, Part::Selector),
            Reg::Base(n) => (n, Part::Base),
            Reg::Limit(n) => (n, Part::Limit),
            Reg::Attributes(n) => (n, Part::Attributes),
            _ => (Name::Es, Part::Base),
        };
        let ghost before = *self;
        if let Part::Attributes = part {
            let mut reserved = self.reserved;
            reserved[number(n)] = view::reserved(v);
            self.reserved = reserved;
        }
        let p = page_mut(self.vmcb, &mut self.perm);
        set_segment_part(&mut p.save, n, part, v);
        proof {
            proofs::lemma_set_segment(before, *self, r, n, part, v);
        }
    }
}

} // verus!
