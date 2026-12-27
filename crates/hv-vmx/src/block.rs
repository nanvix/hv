// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX control block (hv-virt's `ControlBlock`): hv's VMCS shadow, with the guest registers
//! that the VMCS lacks (CR2, DR0 to DR3, and DR6), the VP's intercept filter, its timer deadline,
//! and its translation tags beside it.
//!
//! hv-virt's view of the block decodes the shadow's fields (`spec`, with `view::spec`), so the
//! shadow that an entry writes to the VMCS is the state that the view describes. Writing a
//! register changes exactly that register in the view (`spec::assigned`); it doesn't keep the
//! block valid for an entry, which the processor checks before it enters a changed block (T8).
//! Each of hv-virt's setters encodes its change in the shadow (`view`) likewise. An activity that
//! hv never enters, such as wait-for-SIPI, changes only the shadow, never a VMCS.

#[cfg(verus_only)]
use hv_hwspec::regs::Reg as HwReg;
use hv_hwspec::vmx::guest::{Segment as Descriptor, VmcsGuest};
use hv_hwspec::vmx::host::VmcsHost;
use hv_intrinsics::hardware::machine::Handle;
#[cfg(verus_only)]
use hv_intrinsics::hardware::{PAGE, physical};
use hv_virt::block::ControlBlock;
#[cfg(verus_only)]
use hv_virt::block::spec::Placement;
#[cfg(verus_only)]
use hv_virt::caps as virt;
use hv_virt::caps::Intercepts;
use hv_virt::event::{Interruptibility, Plan};
#[cfg(verus_only)]
use hv_virt::filter::spec::Filter as Intercepted;
#[cfg(verus_only)]
use hv_virt::guest::proofs::{lemma_regs, lemma_regs_wf};
#[cfg(verus_only)]
use hv_virt::guest::spec::{Guest, regs};
use hv_virt::guest::{Activity, Fixed, Owned, Reg, Segment};
use vstd::prelude::*;
use vstd::raw_ptr::PointsToRaw;

use crate::caps::Caps;
use crate::filter::Filter;
use crate::view;
use crate::vmcs::{self, Checked, Choice, SOFT_CR2, SOFT_DR6, Unchecked, Vmcs, VmcsRegion};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A VP's control block.
pub struct Block {
    /// The VMCS shadow: the controls, the guest state, the general registers and the soft ones
    /// (CR2, DR0 to DR3, and DR6), and the launch state that the processor last left the VMCS in.
    /// Its host state is the entering processor's.
    pub(crate) vmcs: Vmcs,
    /// The filter whose bitmaps the controls point at.
    pub(crate) filter: Filter,
    pub(crate) timer: Option<u64>,
    pub(crate) nested_root: u64,
    pub(crate) vp_tag: u64,
    /// The VMCS region, which names the block, with the CPU on which the VMCS is active.
    pub(crate) region: VmcsRegion,
    /// hv-virt's launch state. It follows the processor's (`vmcs.launched`) except after an entry
    /// that failed, after which hv-virt counts the block as launched while the processor still
    /// launches it.
    pub(crate) launched: bool,
    /// The block holds a child's VP, as fixed when it was created (`Placement::child`).
    pub(crate) child: bool,
    /// The guest's IA32_SPEC_CTRL, which the trampoline loads before each entry and saves after
    /// each exit, where the processor switches it (`cpu::Mitigations::spec_ctrl`).
    pub(crate) spec_ctrl: u64,
    /// hv-spec's report of the last exit (`ControlBlock::exit_report`), which `Cpu::enter` sets.
    pub(crate) exit_report: Ghost<hv_spec::exit::ExitInfo>,
    /// Why `Cpu::enter` ended the last entry on an unsupported exit (`processor::spec::gave`),
    /// which it sets with `exit_report`.
    pub(crate) gave: Ghost<crate::processor::Gave>,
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
    /// A VP's block, with its VMCS in `region`: inactive and clear, with the controls
    /// that hv always sets on `caps`'s processor, `filter`, a real-mode guest at address 0 with
    /// its other registers 0, and no injection, window, timer, translation, or TSC offset. Its EPT
    /// pointer and VPID are 0, which fail the entry checks until `set_translation`. `host` is a
    /// placeholder: every entry writes the entering processor's host state. `child` tells whether
    /// the VP is a child's, for good: hv-virt then enters it only with the exits that every child
    /// needs, and its VMCS keeps TPAUSE, UMONITOR, and UMWAIT from running natively
    /// (`caps::PROC2_USER_WAIT`), and its XSAVES and XRSTORS from reaching the supervisor state
    /// that IA32_XSS enables (`Unchecked::xss_exiting`).
    pub fn new(caps: &Caps, host: VmcsHost, region: VmcsRegion, filter: &Filter, child: bool) -> (b:
        Block)
        requires
            region.spec_cpu() is None,
        ensures
            b.placement() == (Placement {
                id: region.spec_base(),
                cpu: None,
                launched: false,
                child,
            }),
            b.guest().filter == filter@,
            b.guest().injection is None,
            !b.guest().interrupt_window && !b.guest().nmi_window,
            b.guest().timer is None,
            b.guest().tsc_offset == 0,
            b.guest().nested_root == 0 && b.guest().vp_tag == 0,
            b.nothing_set(),
            b.is_canonical(),
            forall|c: virt::Caps| #[trigger]
                b.filter_ok(c) == spec::filter_frames_ok(
                    filter.io_pa(),
                    filter.msr_pa(),
                    c.phys_width,
                ),
    {
        let (io, msr) = (filter.io_pa(), filter.msr_pa());
        let choice = Choice {
            external_interrupts: false,
            idle_exits: false,
            ia32e: false,
            root_vp: !child,
            eptp: 0,
            vpid: 0,
            io_bitmap_a: io,
            io_bitmap_b: io + 0x1000,
            msr_bitmap: msr,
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
            xss_exiting: if child {
                0xffff_ffff_ffff_ffff
            } else {
                0
            },
        };
        let mut b = Block {
            vmcs: Vmcs::new(checked, unchecked),
            filter: *filter,
            timer: None,
            nested_root: 0,
            vp_tag: 0,
            region,
            launched: false,
            child,
            spec_ctrl: 0,
            exit_report: Ghost(arbitrary()),
            gave: Ghost(arbitrary()),
        };
        proof {
            assert(forall|x: u32| x & 0x28 == 0x28 ==> (x & 0x20 != 0) == (x & 8 != 0))
                by (bit_vector);
            assert(0u32 & 0x8000_0000 == 0) by (bit_vector);
        }
        b.set_translation(0, 0);
        b.set_plan(Plan { inject: None, interrupt_window: false, nmi_window: false });
        b
    }

    /// Guest register `r` (`spec::reg_view`). A root's CR2, DR0 to DR3, and DR6 read as hv last
    /// set them: the root's own stay in the processor (`Vmcs::soft`).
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
            Reg::Cr2 => self.vmcs.soft.cr2,
            Reg::Cr3 => g.cr3,
            Reg::Cr4 => g.cr4,
            Reg::Dr(n) => self.vmcs.soft.dr[n as usize],
            Reg::Dr6 => self.vmcs.soft.dr6,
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
    /// present becomes unusable, the pending debug exceptions and DR7 together decide whether a
    /// pending breakpoint is enabled, and a shadow by STI without RFLAGS.IF becomes one by MOV SS,
    /// so the block stays canonical (`spec::keeps_canonical`). No write changes another register,
    /// so a single-step trap that blocking holds back is SingleStep in `PendingDebug`, which hv
    /// sets where the processor would raise it.
    pub fn write(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r.fits(v),
        ensures
            spec::assigned(*old(self), *final(self), r, v),
            spec::keeps_canonical(*old(self), *final(self)),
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

    /// The CPU on which the block's VMCS is active, if any (`Placement::cpu`): the one that must
    /// clear it before another loads it (§4.4's VMCS migration).
    pub fn active_on(&self) -> (cpu: Option<u32>)
        ensures
            match cpu {
                Some(c) => self.placement().cpu == Some(c as nat),
                None => self.placement().cpu is None,
            },
    {
        self.region.cpu
    }

    /// The block's VMCS region, which hv may give to another block once the VMCS is inactive
    /// (`active_on`), clearing the VMCS first if not.
    pub fn release(self) -> (r: VmcsRegion)
        ensures
            r.spec_base() == self.placement().id,
            match r.spec_cpu() {
                Some(c) => self.placement().cpu == Some(c as nat),
                None => self.placement().cpu is None,
            },
    {
        self.region
    }

    /// Retires the block, whose VMCS is active nowhere, and takes its region back from the
    /// hardware, through `handle`: returns the permission to the region's frame
    /// (`VmcsRegion::reclaim`), which hv may then use for anything.
    pub fn retire(self, handle: &Handle) -> (perm: Tracked<PointsToRaw>)
        requires
            self.placement().cpu is None,
        ensures
            perm@.is_range(self.placement().id as int, PAGE as int),
            perm@.provenance() == physical(),
    {
        self.region.reclaim(handle)
    }

    /// An entry ran since the block was last cleared (`Placement::launched`).
    pub fn launched(&self) -> (launched: bool)
        ensures
            launched == self.placement().launched,
    {
        self.launched
    }

    /// The block holds a child's VP (`Placement::child`).
    pub fn child(&self) -> (child: bool)
        ensures
            child == self.placement().child,
    {
        self.child
    }

    /// Sets register `r`, a general register or one that the VMCS lacks: CR2, DR0 to DR3, or
    /// DR6. A soft register that hv sets goes into the processor at the next entry, even the
    /// root's (`Vmcs::soft_set`).
    fn set_beside(&mut self, r: Reg, v: u64)
        requires
            r.wf(),
            r is Gpr || r is Cr2 || r is Dr || r is Dr6,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        match r {
            Reg::Gpr(n) => if n == 4 {
                self.vmcs.unchecked.rsp = v;
            } else {
                self.vmcs.gprs[n as usize] = v;
            },
            Reg::Cr2 => {
                self.vmcs.soft.cr2 = v;
                self.vmcs.soft_set |= SOFT_CR2;
            },
            Reg::Dr(n) => {
                self.vmcs.soft.dr[n as usize] = v;
                self.vmcs.soft_set |= vmcs::soft_dr(n);
            },
            _ => {
                self.vmcs.soft.dr6 = v;
                self.vmcs.soft_set |= SOFT_DR6;
            },
        }
        proof {
            reveal(spec::canonical_guest);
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
            spec::keeps_canonical(*old(self), *final(self)),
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
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    // The registers that their own VMCS fields hold, one setter each: the solver frames a
    // register in a function of its own far more cheaply than a case of a larger one.
    fn set_rip(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Rip, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.rip = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    /// RFLAGS. A shadow by STI needs IF (§29.3.1.5), so without IF it becomes one by MOV SS, which
    /// blocks at least as much (`view::blocking` likewise).
    fn set_rflags(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Rflags, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.rflags = v;
        let intr = self.vmcs.checked.guest.interruptibility;
        if intr & 1 != 0 && v & 0x200 == 0 {
            proof {
                assert(intr & 3 != 0 && ((intr & !1) | 2) & 3 != 0 && ((intr & !1) | 2) & 8 == intr
                    & 8 && ((intr & !1) | 2) & !3 == intr & !3 && ((intr & !1) | 2) & !0xb == intr
                    & !0xb && ((intr & !1) | 2) & 1 == 0 && ((intr & !1) | 2) & 3 != 3)
                    by (bit_vector)
                    requires
                        intr & 1 != 0,
                ;
            }
            self.vmcs.checked.guest.interruptibility = (intr & !1) | 2;
        }
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_cr0(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Cr0, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.cr0 = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_cr3(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Cr3, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.cr3 = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_cr4(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Cr4, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.cr4 = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    /// DR7. A pending breakpoint's enabled-breakpoint bit follows it (`view::breakpoints_under`).
    fn set_dr7(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Dr7, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.dr7 = v;
        let pending = self.vmcs.checked.guest.pending_debug;
        self.vmcs.checked.guest.pending_debug = view::breakpoints_under(pending, v);
        proof {
            let r = self.vmcs.checked.guest.pending_debug;
            assert((r & !0x500f == 0) == (pending & !0x500f == 0)) by (bit_vector)
                requires
                    r & !0x1000 == pending & !0x1000,
            ;
            reveal(spec::canonical_guest);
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
            spec::keeps_canonical(*old(self), *final(self)),
    {
        let dr7 = self.vmcs.checked.guest.dr7;
        self.vmcs.checked.guest.pending_debug = view::pending_field(v, dr7);
        proof {
            let p = self.vmcs.checked.guest.pending_debug;
            assert(p & !0x500f == 0) by (bit_vector)
                requires
                    p & !0x400f == 0 || p & !0x400f == 0x1000,
            ;
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_efer(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Efer, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.efer = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_pat(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Pat, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.pat = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_debugctl(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::DebugCtl, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.debugctl = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_sysenter_cs(&mut self, v: u64)
        requires
            v <= 0xffff_ffff,
        ensures
            spec::assigned(*old(self), *final(self), Reg::SysenterCs, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.unchecked.guest_sysenter_cs = v as u32;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_sysenter_esp(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::SysenterEsp, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.sysenter_esp = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_sysenter_eip(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::SysenterEip, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.sysenter_eip = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_gdtr_base(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::GdtrBase, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.gdtr_base = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_gdtr_limit(&mut self, v: u64)
        requires
            v <= 0xffff,
        ensures
            spec::assigned(*old(self), *final(self), Reg::GdtrLimit, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.gdtr_limit = v as u32;
        proof {
            assert(v <= 0xffff ==> ((v as u32) & 0xffff) as u64 == v) by (bit_vector);
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_idtr_base(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::IdtrBase, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.idtr_base = v;
        proof {
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
        }
    }

    fn set_idtr_limit(&mut self, v: u64)
        requires
            v <= 0xffff,
        ensures
            spec::assigned(*old(self), *final(self), Reg::IdtrLimit, v),
            spec::keeps_canonical(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.idtr_limit = v as u32;
        proof {
            assert(v <= 0xffff ==> ((v as u32) & 0xffff) as u64 == v) by (bit_vector);
            reveal(spec::canonical_guest);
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
        if p == Part::Attributes {
            spec::canonical_rights(final(d).access_rights)
        } else {
            final(d).access_rights == old(d).access_rights
        },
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
        spec::canonical_guest(*old(g)) ==> spec::canonical_guest(*final(g)),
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
    proof {
        reveal(spec::canonical_guest);
    }
}

/// Access rights `ar` that a VM exit saved, with an unusable segment's P bit (7) clear: the
/// processor may leave it set, and the view reads it as clear (`view::spec::attributes`).
fn usable_form(ar: u32) -> (r: u32)
    ensures
        view::spec::attributes(r) == view::spec::attributes(ar),
        r & !0x80 == ar & !0x80,
        r & 0x1_0000 != 0 ==> r & 0x80 == 0,
{
    if ar & 0x1_0000 != 0 {
        assert((ar & !0x80) & 0x1_0000 != 0 && (ar & !0x80) & 0xff7f == ar & 0xff7f && (ar & !0x80)
            & !0x80 == ar & !0x80 && (ar & !0x80) & 0x80 == 0) by (bit_vector)
            requires
                ar & 0x1_0000 != 0,
        ;
        ar & !0x80
    } else {
        ar
    }
}

/// Access rights `ar` are canonical (`spec::canonical_rights`).
fn rights_ok(ar: u32) -> (r: bool)
    ensures
        r == spec::canonical_rights(ar),
{
    ar < 0x2_0000 && (ar & 0x1_0000 != 0) == (ar & 0x80 == 0)
}

/// Puts guest state `g`, which a VM exit saved, in the form that hv-virt's view reads: an unusable
/// segment's P bit clear, which leaves the view as it was. Returns whether the result is canonical
/// (`spec::canonical_guest`), which it is unless the guest reached a state that the view can't
/// express.
pub fn canonicalize(g: &mut VmcsGuest) -> (ok: bool)
    ensures
        ok == spec::canonical_guest(*final(g)),
        spec::without_segments(*final(g)) == spec::without_segments(*old(g)),
        forall|s: Segment|
            #![trigger spec::descriptor(*final(g), s)]
            {
                let (n, o) = (spec::descriptor(*final(g), s), spec::descriptor(*old(g), s));
                &&& n.selector == o.selector && n.base == o.base && n.limit == o.limit
                &&& view::spec::attributes(n.access_rights) == view::spec::attributes(
                    o.access_rights,
                )
            },
{
    g.es.access_rights = usable_form(g.es.access_rights);
    g.cs.access_rights = usable_form(g.cs.access_rights);
    g.ss.access_rights = usable_form(g.ss.access_rights);
    g.ds.access_rights = usable_form(g.ds.access_rights);
    g.fs.access_rights = usable_form(g.fs.access_rights);
    g.gs.access_rights = usable_form(g.gs.access_rights);
    g.ldtr.access_rights = usable_form(g.ldtr.access_rights);
    g.tr.access_rights = usable_form(g.tr.access_rights);
    let intr = g.interruptibility;
    let ok = g.link_pointer == u64::MAX && g.activity <= 3 && intr & !0xb == 0 && intr & 3 != 3 && (
    intr & 1 == 0 || g.rflags & 0x200 != 0) && g.pending_debug & !0x500f == 0 && rights_ok(
        g.es.access_rights,
    ) && rights_ok(g.cs.access_rights) && rights_ok(g.ss.access_rights) && rights_ok(
        g.ds.access_rights,
    ) && rights_ok(g.fs.access_rights) && rights_ok(g.gs.access_rights) && rights_ok(
        g.ldtr.access_rights,
    ) && rights_ok(g.tr.access_rights) && g.gdtr_limit <= 0xffff && g.idtr_limit <= 0xffff;
    proof {
        reveal(spec::canonical_guest);
    }
    ok
}

impl ControlBlock for Block {
    type Filter = Filter;

    open spec fn guest(&self) -> Guest {
        self.guest_view()
    }

    open spec fn placement(&self) -> Placement {
        self.placed()
    }

    open spec fn exit_report(&self) -> hv_spec::exit::ExitInfo {
        self.last_report()
    }

    open spec fn filter_view(filter: &Filter) -> Intercepted {
        filter@
    }

    open spec fn msr_covered(msr: u32) -> bool {
        crate::filter::spec::covered(msr)
    }

    /// NE and VMXE, which VMX operation fixes to 1 even with unrestricted guest (`vmx_fixed`).
    open spec fn spec_fixed() -> Fixed {
        proofs::vmx_fixed()
    }

    proof fn lemma_fixed() {
        assert(0x20u64 & !0x20u64 == 0 && 0x2000u64 & !0x2000u64 == 0) by (bit_vector);
    }

    fn fixed() -> (f: Fixed) {
        Fixed { cr0: 0x20, cr4: 0x2000, efer: 0 }
    }

    /// VMX's transitions do, with any controls that hv enters with, or hv-vmx's own code.
    open spec fn switches(r: HwReg, spec_ctrl: bool) -> bool {
        vmcs::spec::transitions_switch(r) || vmcs::spec::code_switches(r, spec_ctrl)
    }

    open spec fn held(g: Guest, r: HwReg) -> int {
        crate::run::fields::child_due(g, r)
    }

    open spec fn untouched(r: HwReg) -> bool {
        vmcs::spec::transitions_spare(r) && !vmcs::spec::code_switches(r, true)
    }

    open spec fn switches_syscall() -> bool {
        false
    }

    fn syscall_in_block() -> (r: bool) {
        false
    }

    proof fn lemma_syscall(&self) {
    }

    proof fn lemma_switches(r: HwReg, spec_ctrl: bool) {
        vmcs::proofs::lemma_switches(r, spec_ctrl);
    }

    /// The bitmaps' three frames, the I/O bitmaps' two from `Filter::io_pa` and the MSR bitmap's at
    /// `Filter::msr_pa`, are 4-KByte aligned and lie below 2^`caps.phys_width`.
    open spec fn filter_wf(filter: &Filter, caps: virt::Caps) -> bool {
        spec::filter_frames_ok(filter.io_pa(), filter.msr_pa(), caps.phys_width)
    }

    /// The bitmaps that the controls name do (`Block::bitmaps_ok`).
    open spec fn filter_ok(&self, caps: virt::Caps) -> bool {
        self.bitmaps_ok(caps.phys_width)
    }

    /// The state beyond the view follows from it and from whether the VP is a child's, and the
    /// controls name the filter's bitmaps (`Block::is_canonical`).
    open spec fn canonical(&self) -> bool {
        self.is_canonical()
    }

    proof fn lemma_regs_fit(&self) {
        assert(forall|x: u32| x & 0xffff <= 0xffff) by (bit_vector);
        assert(forall|x: u32| x & 0xff7f <= 0xffff) by (bit_vector);
        assert(forall|p: u64| ((p & 0xf) | (p >> 14 & 1) << 4) < 0x20) by (bit_vector);
        assert forall|r: Reg| r.wf() implies #[trigger] r.fits(self.guest().reg(r)) by {
            lemma_regs(r);
        }
    }

    proof fn lemma_absent(&self) {
        assert forall|r: Reg| !r.wf() implies #[trigger] self.guest().reg(r) == 0 by {
            if regs().contains(r) {
                lemma_regs_wf(r);
            }
        }
    }

    fn reg(&self, r: Reg) -> (v: u64) {
        proof {
            lemma_regs(r);
        }
        self.read(r)
    }

    fn set_reg(&mut self, r: Reg, v: u64)
        ensures
            spec::soft_assigned(*old(self), *final(self), r, v),
    {
        self.write(r, v);
        proof {
            proofs::lemma_soft_assigned(*old(self), *self, r, v);
            reveal(spec::canonical_guest);
            reveal(spec::assigned);
            lemma_regs(r);
            assert(self.guest().regs =~= old(self).guest().regs.insert(r, v));
        }
    }

    fn activity(&self) -> (a: Activity) {
        view::activity(self.vmcs.checked.guest.activity)
    }

    /// Wait-for-SIPI also clears what INIT discards beyond the view: blocking by SMI and by enclave
    /// interruption, and the pending debug exceptions that `PendingDebug` doesn't hold. hv clears
    /// that register itself, with INIT's other registers.
    fn set_activity(&mut self, a: Activity)
        ensures
            spec::soft_same(*old(self), *final(self)),
    {
        self.vmcs.checked.guest.activity = view::activity_state(a);
        if let Activity::WaitForSipi = a {
            // Only INIT leads to wait-for-SIPI. INIT acts outside SMM and enclave mode, so it
            // leaves no blocking by SMI or by enclave interruption, and the interruptibility
            // state's bits above those are reserved. It discards the pending debug exceptions
            // (SDM Vol. 3A, the processor state after INIT: DR6 = FFFF0FF0H), and the enabled-
            // breakpoint (12) and RTM (16) bits go with them here.
            let intr = self.vmcs.checked.guest.interruptibility;
            let pending = self.vmcs.checked.guest.pending_debug;
            proof {
                assert((intr & 0xb) & 3 == intr & 3 && (intr & 0xb) & 8 == intr & 8 && (intr & 0xb)
                    & !0xb == 0 && (intr & 0xb) & 1 == intr & 1) by (bit_vector);
                assert(((pending & 0x400f) & 0xf) | ((pending & 0x400f) >> 14 & 1) << 4 == (pending
                    & 0xf) | (pending >> 14 & 1) << 4 && (pending & 0x400f) & !0x400f == 0 && (
                pending & 0x400f) & !0x500f == 0) by (bit_vector);
            }
            self.vmcs.checked.guest.interruptibility = intr & 0xb;
            self.vmcs.checked.guest.pending_debug = pending & 0x400f;
        }
        proof {
            reveal(spec::canonical_guest);
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn interruptibility(&self) -> (i: Interruptibility) {
        let g = &self.vmcs.checked.guest;
        proof {
            lemma_regs(Reg::Rflags);
        }
        Interruptibility {
            interrupt_flag: g.rflags & 0x200 != 0,
            shadow: g.interruptibility & 3 != 0,
            nmi_blocked: g.interruptibility & 8 != 0,
        }
    }

    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool)
        ensures
            spec::soft_same(*old(self), *final(self)),
    {
        let g = &self.vmcs.checked.guest;
        let intr = view::blocking(g.interruptibility, g.rflags & 0x200 != 0, shadow, nmi_blocked);
        self.vmcs.checked.guest.interruptibility = intr;
        proof {
            reveal(spec::canonical_guest);
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn set_plan(&mut self, p: Plan)
        ensures
            spec::soft_same(*old(self), *final(self)),
    {
        let (event, error_code, length) = view::injection_fields(p.inject);
        let proc1 = view::window_controls(
            self.vmcs.checked.controls.proc1,
            p.interrupt_window,
            p.nmi_window,
        );
        self.vmcs.checked.controls.event = event;
        self.vmcs.checked.controls.event_error_code = error_code;
        self.vmcs.checked.controls.entry_instruction_length = length;
        self.vmcs.checked.controls.proc1 = proc1;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn set_intercepts(&mut self, x: Intercepts)
        ensures
            spec::soft_same(*old(self), *final(self)),
    {
        let c = &self.vmcs.checked.controls;
        let (pin, proc1, proc2) = view::intercept_controls(c.pin, c.proc1, c.proc2, x);
        self.vmcs.checked.controls.pin = pin;
        self.vmcs.checked.controls.proc1 = proc1;
        self.vmcs.checked.controls.proc2 = proc2;
        self.vmcs.unchecked.exception_bitmap = x.exceptions;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn set_filter(&mut self, filter: &Filter)
        ensures
            spec::soft_same(*old(self), *final(self)),
    {
        let (io, msr) = (filter.io_pa(), filter.msr_pa());
        self.filter = *filter;
        self.vmcs.checked.controls.io_bitmap_a = io;
        self.vmcs.checked.controls.io_bitmap_b = io + 0x1000;
        self.vmcs.checked.controls.msr_bitmap = msr;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn cr_ownership(&self) -> (r: (Owned, Owned)) {
        let u = &self.vmcs.unchecked;
        (
            Owned { mask: u.cr0_mask, shadow: u.cr0_read_shadow },
            Owned { mask: u.cr4_mask, shadow: u.cr4_read_shadow },
        )
    }

    fn set_cr_ownership(&mut self, cr0: Owned, cr4: Owned)
        ensures
            spec::soft_same(*old(self), *final(self)),
    {
        self.vmcs.unchecked.cr0_mask = cr0.mask;
        self.vmcs.unchecked.cr0_read_shadow = cr0.shadow;
        self.vmcs.unchecked.cr4_mask = cr4.mask;
        self.vmcs.unchecked.cr4_read_shadow = cr4.shadow;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// The deadline stays in the view only: the backend offers no guest timer, so no entry arms
    /// one.
    fn set_timer(&mut self, deadline: Option<u64>)
        ensures
            spec::soft_same(*old(self), *final(self)),
    {
        self.timer = deadline;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// The TSC-offset field (`Unchecked::tsc_offset`), which every entry writes: "use TSC
    /// offsetting" is always on.
    fn set_tsc_offset(&mut self, offset: u64)
        ensures
            spec::soft_same(*old(self), *final(self)),
    {
        self.vmcs.unchecked.tsc_offset = offset;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn nested_root(&self) -> (r: u64) {
        self.nested_root
    }

    fn vp_tag(&self) -> (t: u64) {
        self.vp_tag
    }

    /// The EPT pointer is a write-back 4-level walk from `nested_root`, and the VPID is `vp_tag`.
    /// A root that isn't page-aligned, or a tag beyond 16 bits, gives 0 instead, which fails the
    /// entry checks rather than tagging the VP's translations as another's.
    fn set_translation(&mut self, nested_root: u64, vp_tag: u64)
        ensures
            spec::soft_same(*old(self), *final(self)),
    {
        self.nested_root = nested_root;
        self.vp_tag = vp_tag;
        self.vmcs.checked.controls.eptp = if nested_root & 0xfff == 0 {
            nested_root | 0x1e
        } else {
            0
        };
        self.vmcs.checked.controls.vpid = if vp_tag <= 0xffff {
            vp_tag as u16
        } else {
            0
        };
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }
}

} // verus!
