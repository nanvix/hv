// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX control block (hv-virt's `ControlBlock`): hv's VMCS shadow, with the guest registers
//! that the VMCS lacks (CR2, DR0 to DR3, and DR6) beside it.
//!
//! hv-virt's view of the block decodes the shadow's fields (`spec`, with `view::spec`), so the
//! shadow that an entry writes to the VMCS is the state that the view describes.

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

} // verus!
