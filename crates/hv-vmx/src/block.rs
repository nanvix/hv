// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX control block (hv-virt's `ControlBlock`): hv's VMCS shadow, with the guest registers
//! that the VMCS lacks (CR2, DR0 to DR3, and DR6) beside it.
//!
//! hv-virt's view of the block decodes the shadow's fields (`spec`, with `view::spec`), so the
//! shadow that an entry writes to the VMCS is the state that the view describes. Writing a
//! register changes exactly that register in the view (`spec::assigned`); it doesn't keep the
//! block valid for an entry, which the processor checks before it enters a changed block (T8).

use hv_hwspec::vmx::guest::{Segment as Descriptor, VmcsGuest};
use hv_hwspec::vmx::host::VmcsHost;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

use crate::caps::Caps;
use crate::filter::Filter;
use crate::view;
use crate::vmcs::{self, Checked, Choice, Unchecked, Vmcs};

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A VP's control block.
pub struct Block {
    /// The VMCS shadow: the controls, the guest state, the general registers, and the launch
    /// state that the processor last left the VMCS in. Its host state is the entering processor's.
    pub(crate) vmcs: Vmcs,
    pub(crate) cr2: u64,
    pub(crate) dr: [u64; 4],
    pub(crate) dr6: u64,
}

/// A part of a segment register, as hv-virt names it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Part {
    Selector,
    Base,
    Limit,
    Attributes,
}

impl Block {
    /// A VP's block, with its VMCS in the frame at `region`: clear, with the controls that hv
    /// always sets on `caps`'s processor and the bitmaps of `filter`, and a real-mode guest at
    /// address 0 with its other registers 0. Its EPT pointer and VPID are 0, which fail the entry
    /// checks until hv sets the VP's translation. `host` is a placeholder: every entry writes the
    /// entering processor's host state.
    ///
    /// # Safety
    ///
    /// `region` is a 4-KByte frame of hv's that starts with the VMCS revision identifier
    /// (`Caps::revision`), and no other block uses it.
    pub unsafe fn new(caps: &Caps, host: VmcsHost, region: u64, filter: &Filter) -> Block {
        let pa = filter.pa();
        let choice = Choice {
            external_interrupts: false,
            idle_exits: false,
            ia32e: false,
            eptp: 0,
            vpid: 0,
            io_bitmap_a: pa,
            io_bitmap_b: pa + 0x1000,
            msr_bitmap: pa + 0x2000,
        };
        let checked = Checked {
            controls: vmcs::controls(caps, &choice),
            host,
            guest: vmcs::real_mode_guest(caps, 0, 0),
        };
        let unchecked = Unchecked {
            rsp: 0,
            guest_sysenter_cs: 0,
            host_sysenter_cs: 0,
            exception_bitmap: 0,
            pf_error_code_mask: 0,
            pf_error_code_match: 0,
            cr0_mask: 0,
            cr0_read_shadow: 0,
            cr4_mask: 0,
            cr4_read_shadow: 0,
            tsc_offset: 0,
        };
        Block { vmcs: Vmcs::new(region, checked, unchecked), cr2: 0, dr: [0;4], dr6: 0 }
    }

    /// Guest register `r` (`spec::reg_view`).
    pub fn read(&self, r: Reg) -> (v: u64)
        requires
            r.wf(),
        ensures
            v == self.reg_view(r),
            r.fits(v),
    {
        proof {
            assert(forall|x: u32| x & 0xffff <= 0xffff) by (bit_vector);
        }
        let g = &self.vmcs.checked.guest;
        let u = &self.vmcs.unchecked;
        match r {
            Reg::Gpr(n) => if n == 4 {
                u.rsp
            } else {
                self.vmcs.gprs[n as usize]
            },
            Reg::Rip => g.rip,
            Reg::Rflags => g.rflags,
            Reg::Cr0 => g.cr0,
            Reg::Cr2 => self.cr2,
            Reg::Cr3 => g.cr3,
            Reg::Cr4 => g.cr4,
            Reg::Dr(n) => self.dr[n as usize],
            Reg::Dr6 => self.dr6,
            Reg::Dr7 => g.dr7,
            Reg::PendingDebug => view::pending_debug(g.pending_debug),
            Reg::Efer => g.efer,
            Reg::Pat => g.pat,
            Reg::DebugCtl => g.debugctl,
            Reg::SysenterCs => u.guest_sysenter_cs as u64,
            Reg::SysenterEsp => g.sysenter_esp,
            Reg::SysenterEip => g.sysenter_eip,
            Reg::Selector(s) => segment_part(g, s, Part::Selector),
            Reg::Base(s) => segment_part(g, s, Part::Base),
            Reg::Limit(s) => segment_part(g, s, Part::Limit),
            Reg::Attributes(s) => segment_part(g, s, Part::Attributes),
            Reg::GdtrBase => g.gdtr_base,
            Reg::GdtrLimit => (g.gdtr_limit & 0xffff) as u64,
            Reg::IdtrBase => g.idtr_base,
            Reg::IdtrLimit => (g.idtr_limit & 0xffff) as u64,
        }
    }

    /// Sets guest register `r` to `v`, which fits it (`spec::assigned`). A segment that isn't
    /// present becomes unusable, and the pending debug exceptions and DR7 together decide whether
    /// a pending breakpoint is enabled. No write changes another register, so a single-step trap
    /// that blocking holds back is SingleStep in `PendingDebug`, which hv sets where the processor
    /// would raise it.
    pub fn write(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r.fits(v),
        ensures
            spec::assigned(*old(self), *final(self), r, v),
    {
        match r {
            Reg::Gpr(_) | Reg::Cr2 | Reg::Dr(_) | Reg::Dr6 => self.set_beside(r, v),
            Reg::Selector(_) | Reg::Base(_) | Reg::Limit(_) | Reg::Attributes(_) => {
                self.set_segment(r, v)
            },
            Reg::Rip => self.set_rip(v),
            Reg::Rflags => self.set_rflags(v),
            Reg::Cr0 => self.set_cr0(v),
            Reg::Cr3 => self.set_cr3(v),
            Reg::Cr4 => self.set_cr4(v),
            Reg::Dr7 => self.set_dr7(v),
            Reg::PendingDebug => self.set_pending_debug(v),
            Reg::Efer => self.set_efer(v),
            Reg::Pat => self.set_pat(v),
            Reg::DebugCtl => self.set_debugctl(v),
            Reg::SysenterCs => self.set_sysenter_cs(v),
            Reg::SysenterEsp => self.set_sysenter_esp(v),
            Reg::SysenterEip => self.set_sysenter_eip(v),
            Reg::GdtrBase => self.set_gdtr_base(v),
            Reg::GdtrLimit => self.set_gdtr_limit(v),
            Reg::IdtrBase => self.set_idtr_base(v),
            Reg::IdtrLimit => self.set_idtr_limit(v),
        }
    }

    /// Sets register `r`, a general register or one that the VMCS lacks: CR2, DR0 to DR3, or
    /// DR6.
    fn set_beside(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r is Gpr || r is Cr2 || r is Dr || r is Dr6,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
    {
        match r {
            Reg::Gpr(n) => if n == 4 {
                self.vmcs.unchecked.rsp = v;
            } else {
                self.vmcs.gprs[n as usize] = v;
            },
            Reg::Cr2 => self.cr2 = v,
            Reg::Dr(n) => self.dr[n as usize] = v,
            _ => self.dr6 = v,
        }
        proof {
            reveal(spec::assigned);
        }
    }

    /// Sets register `r`, a part of a segment register.
    fn set_segment(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r.fits(v),
            r is Selector || r is Base || r is Limit || r is Attributes,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
    {
        let (s, p) = match r {
            Reg::Selector(s) => (s, Part::Selector),
            Reg::Base(s) => (s, Part::Base),
            Reg::Limit(s) => (s, Part::Limit),
            Reg::Attributes(s) => (s, Part::Attributes),
            _ => (Segment::Es, Part::Base),
        };
        set_segment_part(&mut self.vmcs.checked.guest, s, p, v);
        proof {
            reveal(spec::assigned);
        }
    }

    // The registers that their own VMCS fields hold, one setter each: the solver frames a
    // register in a function of its own far more cheaply than a case of a larger one.
    fn set_rip(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Rip, v),
    {
        self.vmcs.checked.guest.rip = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_rflags(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Rflags, v),
    {
        self.vmcs.checked.guest.rflags = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_cr0(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Cr0, v),
    {
        self.vmcs.checked.guest.cr0 = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_cr3(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Cr3, v),
    {
        self.vmcs.checked.guest.cr3 = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_cr4(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Cr4, v),
    {
        self.vmcs.checked.guest.cr4 = v;
        proof {
            reveal(spec::assigned);
        }
    }

    /// DR7. A pending breakpoint's enabled-breakpoint bit follows it (`view::breakpoints_under`).
    fn set_dr7(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Dr7, v),
    {
        self.vmcs.checked.guest.dr7 = v;
        let pending = self.vmcs.checked.guest.pending_debug;
        self.vmcs.checked.guest.pending_debug = view::breakpoints_under(pending, v);
        proof {
            reveal(spec::assigned);
        }
    }

    /// The pending debug exceptions in the ABI's layout (`view::pending_field`), under the
    /// block's DR7.
    fn set_pending_debug(&mut self, v: u64)
        requires
            v < 0x20,
        ensures
            spec::assigned(*old(self), *final(self), Reg::PendingDebug, v),
    {
        let dr7 = self.vmcs.checked.guest.dr7;
        self.vmcs.checked.guest.pending_debug = view::pending_field(v, dr7);
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_efer(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Efer, v),
    {
        self.vmcs.checked.guest.efer = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_pat(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Pat, v),
    {
        self.vmcs.checked.guest.pat = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_debugctl(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::DebugCtl, v),
    {
        self.vmcs.checked.guest.debugctl = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_sysenter_cs(&mut self, v: u64)
        requires
            v <= 0xffff_ffff,
        ensures
            spec::assigned(*old(self), *final(self), Reg::SysenterCs, v),
    {
        self.vmcs.unchecked.guest_sysenter_cs = v as u32;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_sysenter_esp(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::SysenterEsp, v),
    {
        self.vmcs.checked.guest.sysenter_esp = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_sysenter_eip(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::SysenterEip, v),
    {
        self.vmcs.checked.guest.sysenter_eip = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_gdtr_base(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::GdtrBase, v),
    {
        self.vmcs.checked.guest.gdtr_base = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_gdtr_limit(&mut self, v: u64)
        requires
            v <= 0xffff,
        ensures
            spec::assigned(*old(self), *final(self), Reg::GdtrLimit, v),
    {
        self.vmcs.checked.guest.gdtr_limit = v as u32;
        proof {
            assert(v <= 0xffff ==> ((v as u32) & 0xffff) as u64 == v) by (bit_vector);
            reveal(spec::assigned);
        }
    }

    fn set_idtr_base(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::IdtrBase, v),
    {
        self.vmcs.checked.guest.idtr_base = v;
        proof {
            reveal(spec::assigned);
        }
    }

    fn set_idtr_limit(&mut self, v: u64)
        requires
            v <= 0xffff,
        ensures
            spec::assigned(*old(self), *final(self), Reg::IdtrLimit, v),
    {
        self.vmcs.checked.guest.idtr_limit = v as u32;
        proof {
            assert(v <= 0xffff ==> ((v as u32) & 0xffff) as u64 == v) by (bit_vector);
            reveal(spec::assigned);
        }
    }
}

/// Part `p` of segment register `d` (`spec::part`).
fn part(d: &Descriptor, p: Part) -> (v: u64)
    ensures
        v == spec::part(*d, p),
        p == Part::Selector || p == Part::Attributes ==> v <= 0xffff,
        p == Part::Limit ==> v <= 0xffff_ffff,
{
    match p {
        Part::Selector => d.selector as u64,
        Part::Base => d.base,
        Part::Limit => d.limit as u64,
        Part::Attributes => view::attributes(d.access_rights),
    }
}

/// Part `p` of segment register `s` of `g`.
fn segment_part(g: &VmcsGuest, s: Segment, p: Part) -> (v: u64)
    ensures
        v == spec::part(spec::descriptor(*g, s), p),
        p == Part::Selector || p == Part::Attributes ==> v <= 0xffff,
        p == Part::Limit ==> v <= 0xffff_ffff,
{
    match s {
        Segment::Es => part(&g.es, p),
        Segment::Cs => part(&g.cs, p),
        Segment::Ss => part(&g.ss, p),
        Segment::Ds => part(&g.ds, p),
        Segment::Fs => part(&g.fs, p),
        Segment::Gs => part(&g.gs, p),
        Segment::Ldtr => part(&g.ldtr, p),
        Segment::Tr => part(&g.tr, p),
    }
}

/// Sets part `p` of segment register `d` to `v`, which fits it.
fn set_part(d: &mut Descriptor, p: Part, v: u64)
    requires
        p == Part::Selector || p == Part::Attributes ==> v <= 0xffff,
        p == Part::Limit ==> v <= 0xffff_ffff,
    ensures
        spec::part(*final(d), p) == v,
        forall|q: Part| q != p ==> spec::part(*final(d), q) == spec::part(*old(d), q),
{
    match p {
        Part::Selector => d.selector = v as u16,
        Part::Base => d.base = v,
        Part::Limit => d.limit = v as u32,
        Part::Attributes => d.access_rights = view::access_rights(v),
    }
}

/// Sets part `p` of segment register `s` of `g` to `v`, which fits it, and changes nothing else
/// that hv-virt sees. The frame names the other segment registers and the rest of `g` directly,
/// so `assigned`'s callers needn't unfold a replacement of `s` for every register they frame.
fn set_segment_part(g: &mut VmcsGuest, s: Segment, p: Part, v: u64)
    requires
        p == Part::Selector || p == Part::Attributes ==> v <= 0xffff,
        p == Part::Limit ==> v <= 0xffff_ffff,
    ensures
        spec::without_segments(*final(g)) == spec::without_segments(*old(g)),
        forall|t: Segment|
            t != s ==> #[trigger] spec::descriptor(*final(g), t) == spec::descriptor(*old(g), t),
        spec::part(spec::descriptor(*final(g), s), p) == v,
        forall|q: Part|
            q != p ==> spec::part(spec::descriptor(*final(g), s), q) == spec::part(
                spec::descriptor(*old(g), s),
                q,
            ),
{
    match s {
        Segment::Es => set_part(&mut g.es, p, v),
        Segment::Cs => set_part(&mut g.cs, p, v),
        Segment::Ss => set_part(&mut g.ss, p, v),
        Segment::Ds => set_part(&mut g.ds, p, v),
        Segment::Fs => set_part(&mut g.fs, p, v),
        Segment::Gs => set_part(&mut g.gs, p, v),
        Segment::Ldtr => set_part(&mut g.ldtr, p, v),
        Segment::Tr => set_part(&mut g.tr, p, v),
    }
}

} // verus!
