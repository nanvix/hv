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
//! valid for an entry: the entry checks (`entry`) decide that before each entry. The block reaches
//! its VMCB through a permission, which its type invariant ties to the VMCB's address, so no block
//! method needs a precondition to reach it; a setter that hands the permission to a call is
//! `no_unwind`, as Verus asks of such a call. It also holds the claim on its VMCB's physical
//! address (hv-intrinsics' `machine::Claim`), which its runs hand the processor
//! (`Cpu::vmrun_guest`), until the block retires (`Block::retire`).
//!
//! The rest of the view lives where the entries need it:
//! - in the VMCB, which the setters write and nothing else changes: the TSC offset, the addresses
//!   of the filter's maps, and nCR3, which is the nested root;
//! - beside it: the activity, which the VMCB doesn't hold; the interrupt shadow, whose word (068h)
//!   #VMEXIT rewrites beyond its bit 0; NMI blocking, which only hv tracks without vNMI; and the
//!   plan, the intercepts, and CR0 and CR4 ownership. Each entry writes the intercept vectors,
//!   the virtual-interrupt and interrupt-state words, and EVENTINJ in full from those, with the
//!   intercepts that the windows add (V9, V10).
//!
//! The VP's IA32_SPEC_CTRL lives in the VMCB's SPEC_CTRL field where the processor virtualizes it,
//! and beside the VMCB otherwise (`Block::spec_ctrl`). It sets only the bits that `Block::new` was
//! told the VP may set, the controls that the CPUs that run the VP enumerate.
//!
//! Beside the VMCB, the block holds the general registers but RAX and RSP; DR0 to DR3;
//! IA32_DEBUGCTL, whose VMCB field VMRUN loads only under LBR virtualization, which hv leaves off,
//! so that the trampoline loads it around each run instead (`run_msrs`), and whose bits but BTF the
//! entry checks refuse;
//! the pending debug exceptions, which hv delivers itself at entry (V9); the bits of the SYSENTER
//! MSRs that VMLOAD and VMSAVE don't move, SYSENTER_CS's bits 31:16 and SYSENTER_ESP's and
//! SYSENTER_EIP's bits 63:32; each segment's attribute bits 11:8 in hv-virt's view, which VMX
//! reserves and the VMCB has no room for; and EFER.SVME in the view, the guest's own, since the
//! VMCB's is always set, as VMRUN requires (§15.4). The entry checks refuse a guest that sets any
//! of those bits (`entry::spec::holds`), as VMX's checks do for the attributes, and since no guest
//! is offered SVM. hv-virt's SS.DPL, which is VMX's CPL, is the VMCB's CPL field, which the
//! processor reads instead of SS's DPL (§15.5.1).

#[cfg(verus_only)]
use hv_hwspec::regs::Reg as HwReg;
#[cfg(verus_only)]
use hv_hwspec::svm::caps::SvmCaps;
#[cfg(verus_only)]
use hv_hwspec::svm::regs::vmload_loads;
use hv_intrinsics::hardware::machine::{Claim, Handle};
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
use hv_virt::guest::{Activity, Fixed, Owned, Reg, Segment as Name};
use vstd::prelude::*;
use vstd::raw_ptr::{PointsTo, ptr_mut_ref, ptr_ref};

use crate::asid::{PagingRegs, Tag, must_flush};
use crate::filter::Filter;
use crate::view;
use crate::vmcb::{Save, Segment, Vmcb};

pub mod complete;
pub mod entry;
pub mod events;
pub mod exit;
#[cfg(verus_keep_ghost)]
pub mod proofs;
pub mod run;
pub mod run_msrs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

// SAFETY: a block owns its VMCB through its permission (`perm`), which no other value holds, and
// `vmcb` is the VMCB's address in hv's address space, which every CPU shares, so the block can
// move to another CPU with its VMCB. The processor writes the VMCB only in a run, which takes the
// block mutably (`run::Block::run_raw`).
#[verifier::external]
unsafe impl Send for Block {

}

// SAFETY: as for `Send`. A shared block only reads its VMCB, since every write through `vmcb` takes
// the permission mutably, so CPUs may share one.
#[verifier::external]
unsafe impl Sync for Block {

}

/// A VP's control block.
pub struct Block {
    /// The physical address of the VMCB, which names it to the processor.
    pa: u64,
    /// The VMCB where hv reaches it, and the permission to reach it.
    vmcb: *mut Vmcb,
    perm: Tracked<PointsTo<Vmcb>>,
    /// The claim on the VMCB, which says that it's one of hv's (hv-intrinsics' `machine::Claim`),
    /// for its runs (`Cpu::vmrun_guest`).
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    claim: Tracked<Claim>,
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
    /// EFER.SVME in hv-virt's view, the guest's own: the VMCB's is always set.
    svme: bool,
    controls: Controls,
    /// The block's ASID on the processor that ran it last, which that processor's pool takes as
    /// valid while it is (`asid::Pool::assign`).
    asid: Tag,
    /// hv-spec's report of the last exit (`ControlBlock::exit_report`), which `Cpu::enter` sets.
    exit_report: Ghost<hv_spec::exit::ExitInfo>,
    /// What `exit::route` read of the last exit that it routed, and the route (`exit::Routed`).
    routed: Ghost<exit::Routed>,
}

/// What a block holds of hv-virt's view beside the VMCB but the registers, and where it stands.
#[derive(Clone, Copy)]
struct Controls {
    /// The filter whose maps the VMCB names.
    filter: Filter,
    activity: Activity,
    shadow: bool,
    nmi_blocked: bool,
    plan: Plan,
    intercepts: Intercepts,
    cr0_owned: Owned,
    cr4_owned: Owned,
    /// The guest timer's deadline, which stays in the view: SVM has none, so no entry arms it.
    timer: Option<u64>,
    vp_tag: u64,
    // Only ghost code reads these, and plain builds erase ghost code.
    /// The CPU on which the block ran since it was last cleared.
    #[allow(dead_code)]
    cpu: Option<u32>,
    #[allow(dead_code)]
    launched: bool,
    /// The VP is a child's, for good (`Block::new`).
    child: bool,
    /// The processor virtualizes IA32_SPEC_CTRL (GuestSpecCtrl, Fn8000_000A_EDX[20]), as every CPU
    /// that runs guests does or none does: VMRUN loads the VP's value from the VMCB's SPEC_CTRL
    /// field, and #VMEXIT saves it there. Otherwise the VP's value is `spec_ctrl`, which the
    /// trampoline switches, and the field must be 0 at each VMRUN, since such a processor doesn't
    /// define it (§15.15.1; hv-hwspec's `vmcb_modeled`): the run path (V10) writes it so.
    spec_ctrl_virtualized: bool,
    spec_ctrl: u64,
    /// The bits of IA32_SPEC_CTRL that the VP's value may set: the controls that the CPUs that run
    /// the VP enumerate, which the glue picks for the block, the boot CPU's for a child's, whose
    /// VPs migrate, and the root's own CPU's for its VP's. The VP's value sets no other bit, as
    /// the canonical form says, and the entry checks check it again.
    spec_ctrl_bits: u64,
    /// The bits of IA32_EFER that the VP's guest may set (`GuestBits::efer`): a WRMSR that hv
    /// completes and that sets another raises #GP, as a processor without the feature would.
    efer_bits: u64,
    /// The guest's RIP as the block's last entry loaded it, and whether that entry kicked its own
    /// CPU for an NMI window (`Block::note_entry`), which the exit's events read.
    entry_rip: u64,
    kicked: bool,
    /// The guest's RIP before its last entry advanced it past a software injection's instruction
    /// (`Block::advance_for_injection`), to which an exit that cut the delivery short rewinds it.
    rewind_rip: u64,
    /// The block steps its guest over an IRET (`Block::start_iret_step`), with IRET's intercept
    /// off, until the step ends (`Block::end_iret_step`). It survives gated entries.
    iret_step: bool,
}

/// Bit 0 of the VMCB's nested-paging and SEV enables (090h): nested paging, which every block has
/// on, alone.
pub const NP_ENABLE: u64 = 1;

/// EFER.SVME (bit 12), which every VMCB's EFER sets, as VMRUN requires (§15.4), and no guest's own
/// EFER does, since no guest is offered SVM.
pub const SVME: u64 = 0x1000;

/// IA32_DEBUGCTL.BTF (bit 1), branch single step: the only bit of the MSR that a VP's value may set
/// (`entry::spec::holds`), since no block virtualizes the LBR records (§13.1.1.6).
pub const DEBUGCTL_BTF: u64 = 0x2;

/// RFLAGS' bits that the register holds (hv-hwspec's `svm::state::rflags_held`): all but bit 1,
/// which reads as 1, and bits 3, 5, 15, and 63:22, which read as 0 (Figure 3-8).
pub const RFLAGS_HELD: u64 = 0x3f_7fd5;

/// The bits of the MSRs that a VP's guest may set, which the glue picks for its block:
/// IA32_SPEC_CTRL's controls that the CPUs that run the VP enumerate, and IA32_EFER's bits whose
/// features the guest's CPUID view shows, never SVME.
#[derive(Clone, Copy, Debug)]
pub struct GuestBits {
    pub spec_ctrl: u64,
    pub efer: u64,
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
    /// A VP's block, whose VMCB is the frame at physical address `pa`, which hv reaches at `vmcb`
    /// through `perm` and which is in the form that a frame of zeros is in (`spec::fresh`):
    /// inactive and never launched, with nested paging on and `filter`'s maps. Its guest is
    /// active, with no blocking, injection, window, intercept, owned bit, timer, TSC offset, or
    /// translation; its registers are what the frame holds, 0 in a frame of zeros, and 0 beside
    /// it, but for EFER.SVME, which the VMCB's EFER sets and the view's doesn't. `child` tells
    /// whether the VP is a child's, for good, `spec_ctrl_virtualized` whether the processor
    /// virtualizes IA32_SPEC_CTRL, and `bits` the bits of IA32_SPEC_CTRL and IA32_EFER that the
    /// VP's guest may set (`spec::Block::spec_ctrl_bits`, `Block::efer_bits`). The VP's value of
    /// IA32_SPEC_CTRL starts at 0. The block claims its VMCB's page as one of hv's VMCBs through
    /// `handle`, hv's handle on the hardware (`Handle::claim`), whose premise its caller keeps:
    /// the page holds no frame of hv's guests' tables, and won't until the claim ends (`retire`).
    #[allow(clippy::too_many_arguments, reason = "the VMCB's, the claim's, and the VP's")]
    pub fn new(
        pa: u64,
        vmcb: *mut Vmcb,
        perm: Tracked<PointsTo<Vmcb>>,
        handle: Handle,
        filter: &Filter,
        child: bool,
        spec_ctrl_virtualized: bool,
        bits: GuestBits,
    ) -> (b: Block)
        requires
            perm@.ptr() == vmcb,
            perm@.is_init(),
            spec::fresh(perm@.value()),
            bits.efer & SVME == 0,
        ensures
            b.placement() == (Placement { id: pa, cpu: None, launched: false, child }),
            b.guest().activity == Activity::Active,
            !b.guest().shadow && !b.guest().nmi_blocked,
            b.guest().injection is None,
            !b.guest().interrupt_window && !b.guest().nmi_window,
            b.guest().filter == filter@,
            b.guest().timer is None,
            b.guest().tsc_offset == 0,
            b.guest().nested_root == 0 && b.guest().vp_tag == 0,
            b.canonical(),
            forall|c: virt::Caps| #[trigger] b.filter_ok(c) == Block::filter_wf(filter, c),
            b.virtualizes_spec_ctrl() == spec_ctrl_virtualized,
            b.spec_ctrl_bits() == bits.spec_ctrl,
            b.efer_bits() == bits.efer,
            b.spec_ctrl_view() == 0,
    {
        let (spec_ctrl_bits, efer_bits) = (bits.spec_ctrl, bits.efer);
        let (io, msr) = (filter.io_pa(), filter.msr_pa());
        let claim = handle.claim(Ghost(pa));
        let mut perm = perm;
        let p = page_mut(vmcb, &mut perm);
        p.save.spec_ctrl = 0;
        p.save.efer |= SVME;
        p.control.iopm_base_pa = io;
        p.control.msrpm_base_pa = msr;
        p.control.tsc_offset = 0;
        p.control.nested_control = NP_ENABLE;
        p.control.nested_cr3 = 0;
        p.control.virtualization_extensions = 0;
        p.control.vmcb_clean = 0;
        let none = Intercepts {
            external_interrupt: false,
            nmi: false,
            hlt: false,
            mwait: false,
            monitor: false,
            pause: false,
            wbinvd: false,
            rdpmc: false,
            cr8: false,
            exceptions: 0,
        };
        let unowned = Owned { mask: 0, shadow: 0 };
        // The VP's value starts at 0, which sets none of the bits that the block may not.
        assert(0u64 & !spec_ctrl_bits == 0) by (bit_vector);
        assert(efer_bits & !0x1000u64 == efer_bits) by (bit_vector)
            requires
                efer_bits & 0x1000 == 0,
        ;
        Block {
            pa,
            vmcb,
            perm,
            claim,
            gprs: [0;16],
            dr: [0;4],
            debugctl: 0,
            pending_debug: 0,
            sysenter_cs_high: 0,
            sysenter_esp_high: 0,
            sysenter_eip_high: 0,
            reserved: [0;8],
            svme: false,
            controls: Controls {
                filter: *filter,
                activity: Activity::Active,
                shadow: false,
                nmi_blocked: false,
                plan: Plan { inject: None, interrupt_window: false, nmi_window: false },
                intercepts: none,
                cr0_owned: unowned,
                cr4_owned: unowned,
                timer: None,
                vp_tag: 0,
                cpu: None,
                launched: false,
                child,
                spec_ctrl_virtualized,
                spec_ctrl: 0,
                spec_ctrl_bits,
                efer_bits,
                entry_rip: 0,
                kicked: false,
                rewind_rip: 0,
                iret_step: false,
            },
            asid: Tag::stale(),
            exit_report: Ghost(arbitrary()),
            routed: Ghost(arbitrary()),
        }
    }

    /// Lets go of the block, as its VP goes, through `handle`, hv's handle on the hardware: the
    /// claim on its VMCB ends (`Handle::unclaim`), so its page may go back to hv's pool, and then
    /// hold a frame of hv's guests' tables. No CPU runs the block.
    pub fn retire(self, handle: Handle)
        requires
            self.placement().cpu is None,
    {
        let Block { claim: vmcb, .. } = self;
        handle.unclaim(vmcb);
    }

    /// The VMCB's physical address, which VMRUN, VMLOAD, and VMSAVE take, and which names the block
    /// (`ControlBlock::placement`).
    pub fn pa(&self) -> (pa: u64)
        ensures
            pa == self.spec_pa(),
            pa == self.placement().id,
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
            Reg::Efer => (s.efer & !SVME) | if self.svme {
                SVME
            } else {
                0
            },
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
            Reg::SysenterEsp | Reg::SysenterEip => self.set_sysenter_stack(r, v),
            Reg::Selector(_) | Reg::Base(_) | Reg::Limit(_) | Reg::Attributes(_) => {
                self.set_segment(r, v)
            },
            Reg::GdtrLimit | Reg::IdtrLimit => self.set_table_limit(r, v),
            Reg::Cr0 | Reg::Cr3 | Reg::Cr4 => self.set_paging(r, v),
            Reg::Cr2 | Reg::Dr6 | Reg::Dr7 => self.set_field(r, v),
            Reg::Efer => self.set_efer(v),
            _ => self.set_state_field(r, v),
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

    /// The guest's paging registers, as the VMCB holds them.
    fn paging(&self) -> (p: PagingRegs)
        ensures
            p == self.spec_paging(),
        no_unwind
    {
        proof {
            use_type_invariant(self);
        }
        let s = &ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save;
        PagingRegs { cr0: s.cr0, cr3: s.cr3, cr4: s.cr4, efer: s.efer }
    }

    /// Gives up the block's ASID if hv must flush what the TLB caches of the guest, whose paging
    /// registers were `was` before hv changed them (`asid::spec::must_flush`). So where the block
    /// keeps it, what the processor caches under it still suits the guest (`asid_suits`).
    fn flush_since(&mut self, was: &PagingRegs)
        ensures
            *final(self) == (Block { asid: final(self).asid, ..*old(self) }),
            old(self).asid_given_up() ==> final(self).asid_given_up(),
            old(self).asid_given_up() || !crate::asid::spec::must_flush(
                old(self).asid.spec_suits(),
                *was,
            ) ==> final(self).asid_suits(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let now = self.paging();
        if must_flush(was, &now) {
            self.asid = Tag::stale();
        }
        proof {
            crate::asid::proofs::lemma_must_flush(self.asid.spec_suits(), *was, now);
        }
    }

    /// Sets register `r`, a control register that says how the guest translates its addresses, and
    /// that a 64-bit field of the VMCB's state-save area holds whole, and flushes what the TLB caches
    /// of the guest where the change asks for it (`flush_since`). Its proof runs in a prover of its
    /// own, as `set_field`'s does.
    #[verifier::spinoff_prover]
    fn set_paging(&mut self, r: Reg, v: u64)
        requires
            r is Cr0 || r is Cr3 || r is Cr4,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let was = self.paging();
        let s = &mut page_mut(self.vmcb, &mut self.perm).save;
        match r {
            Reg::Cr0 => s.cr0 = v,
            Reg::Cr3 => s.cr3 = v,
            _ => s.cr4 = v,
        }
        self.flush_since(&was);
        proof {
            proofs::lemma_same_segments(old(self).page().save, self.page().save);
            reveal(spec::assigned);
        }
    }

    /// Sets register `r`, a control or debug register that a 64-bit field of the VMCB's state-save
    /// area holds whole. Its proof runs in a prover of its own, whose context holds nothing of the
    /// block's other functions, so that it stays well within the resource limit as the block grows.
    #[verifier::spinoff_prover]
    fn set_field(&mut self, r: Reg, v: u64)
        requires
            r is Cr2 || r is Dr6 || r is Dr7,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let s = &mut page_mut(self.vmcb, &mut self.perm).save;
        match r {
            Reg::Cr2 => s.cr2 = v,
            Reg::Dr6 => s.dr6 = v,
            _ => s.dr7 = v,
        }
        proof {
            assert(self.routed == old(self).routed);
            proofs::lemma_same_segments(old(self).page().save, self.page().save);
            reveal(spec::assigned);
        }
    }

    /// Sets register `r`, RIP, RFLAGS, IA32_PAT, or a descriptor table's base, which a 64-bit field
    /// of the VMCB's state-save area holds whole. Its proof runs in a prover of its own, as
    /// `set_field`'s does.
    #[verifier::spinoff_prover]
    fn set_state_field(&mut self, r: Reg, v: u64)
        requires
            r is Rip || r is Rflags || r is Pat || r is GdtrBase || r is IdtrBase,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
            r is Rip ==> final(self).page() == (Vmcb {
                save: Save { rip: v, ..old(self).page().save },
                ..old(self).page()
            }),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let s = &mut page_mut(self.vmcb, &mut self.perm).save;
        match r {
            Reg::Rip => s.rip = v,
            Reg::Rflags => s.rflags = v,
            Reg::Pat => s.g_pat = v,
            Reg::GdtrBase => s.gdtr.base = v,
            _ => s.idtr.base = v,
        }
        proof {
            proofs::lemma_same_segments(old(self).page().save, self.page().save);
            reveal(spec::assigned);
        }
    }

    /// IA32_EFER: the VMCB's with SVME set, which VMRUN requires, and the guest's own SVME bit
    /// beside it. It flushes what the TLB caches of the guest where the change asks for it
    /// (`flush_since`). Its proof runs in a prover of its own, as `set_state_field`'s does.
    #[verifier::spinoff_prover]
    fn set_efer(&mut self, v: u64)
        ensures
            spec::assigned(*old(self), *final(self), Reg::Efer, v),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let was = self.paging();
        self.svme = v & SVME != 0;
        let p = page_mut(self.vmcb, &mut self.perm);
        p.save.efer = v | SVME;
        self.flush_since(&was);
        proof {
            if v & 0x1000 != 0 {
                assert(((v | 0x1000) & !0x1000u64) | 0x1000 == v) by (bit_vector)
                    requires
                        v & 0x1000 != 0,
                ;
            } else {
                assert(((v | 0x1000) & !0x1000u64) | 0 == v) by (bit_vector)
                    requires
                        v & 0x1000 == 0,
                ;
            }
            assert((v | 0x1000) & 0x1000 != 0) by (bit_vector);
            proofs::lemma_same_segments(old(self).page().save, self.page().save);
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

    /// Sets register `r`, SYSENTER_ESP or SYSENTER_EIP: bits 31:0 in the VMCB, and bits 63:32 beside
    /// it. Its proof runs in a prover of its own, as `set_field`'s does.
    #[verifier::spinoff_prover]
    fn set_sysenter_stack(&mut self, r: Reg, v: u64)
        requires
            r is SysenterEsp || r is SysenterEip,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let high = (v >> 32) as u32;
        match r {
            Reg::SysenterEsp => self.sysenter_esp_high = high,
            _ => self.sysenter_eip_high = high,
        }
        let s = &mut page_mut(self.vmcb, &mut self.perm).save;
        match r {
            Reg::SysenterEsp => s.sysenter_esp = v & 0xffff_ffff,
            _ => s.sysenter_eip = v & 0xffff_ffff,
        }
        proof {
            assert(((((v >> 32) as u32) as u64) << 32) | ((v & 0xffff_ffff) & 0xffff_ffff) == v && v
                & 0xffff_ffff <= 0xffff_ffff) by (bit_vector);
            proofs::lemma_same_segments(old(self).page().save, self.page().save);
            reveal(spec::assigned);
        }
    }

    /// Sets register `r`, a descriptor table's limit: bits 15:0 of the VMCB's field, whose other bits
    /// stay 0. Its proof runs in a prover of its own, as `set_field`'s does.
    #[verifier::spinoff_prover]
    fn set_table_limit(&mut self, r: Reg, v: u64)
        requires
            r is GdtrLimit || r is IdtrLimit,
            v <= 0xffff,
        ensures
            spec::assigned(*old(self), *final(self), r, v),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let s = &mut page_mut(self.vmcb, &mut self.perm).save;
        match r {
            Reg::GdtrLimit => s.gdtr.limit = v as u32,
            _ => s.idtr.limit = v as u32,
        }
        proof {
            assert(((v as u32) & 0xffff) as u64 == v && v as u32 <= 0xffff) by (bit_vector)
                requires
                    v <= 0xffff,
            ;
            proofs::lemma_same_segments(old(self).page().save, self.page().save);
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

    /// The VP's IA32_SPEC_CTRL (`spec::Block::spec_ctrl_view`): the VMCB's SPEC_CTRL field, which
    /// VMRUN loads and #VMEXIT saves, where the processor virtualizes the MSR, and the value beside
    /// the VMCB, which the trampoline switches, elsewhere (docs/architecture/svm-control-blocks.md,
    /// "Entry and exit"). No guest call reaches it: only the guest itself changes it, and VP reset.
    pub fn spec_ctrl(&self) -> (v: u64)
        ensures
            v == self.spec_ctrl_view(),
    {
        proof {
            use_type_invariant(self);
        }
        if self.controls.spec_ctrl_virtualized {
            ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save.spec_ctrl
        } else {
            self.controls.spec_ctrl
        }
    }

    /// Sets the VP's IA32_SPEC_CTRL to `v`, where `spec_ctrl` reads it, which sets only the bits
    /// that the block's VP may set: VP reset's 0, or what the guest wrote.
    pub fn set_spec_ctrl(&mut self, v: u64)
        requires
            v & !old(self).spec_ctrl_bits() == 0,
        ensures
            final(self).spec_ctrl_view() == v,
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
            final(self).guest() == (Guest { spec_ctrl: v, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.controls.spec_ctrl_virtualized {
            let p = page_mut(self.vmcb, &mut self.perm);
            p.save.spec_ctrl = v;
        } else {
            self.controls.spec_ctrl = v;
        }
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// The VP's SYSCALL MSRs (`spec::Block::syscall_view`): STAR, LSTAR, CSTAR, SFMASK, and
    /// KernelGsBase, in hv-vp's `switch::SWITCHED_MSRS` order. VMLOAD loads them from the VMCB and
    /// VMSAVE saves them there around each run (§15.5.2), so hv switches none of them in software
    /// under SVM: DispatchVp's host reads them into the VP's record after a run. SFMASK's are its
    /// bits 31:0 alone: the register has no others, and VMSAVE keeps no others (hv-hwspec's
    /// `svm::state::vmsave_agree`), so the record's FMASK stays one that hv-vp's dispatch takes
    /// (`exits::msrs_loadable`).
    pub fn syscall_msrs(&self) -> (m: [u64; 5])
        ensures
            Some(spec::syscall_named(m@)) == self.guest().syscall,
    {
        proof {
            use_type_invariant(self);
        }
        let s = &ptr_ref(self.vmcb, Tracked(self.perm.borrow())).save;
        [s.star, s.lstar, s.cstar, s.sfmask & 0xffff_ffff, s.kernel_gs_base]
    }

    /// Sets the VP's SYSCALL MSRs to `m` (`syscall_msrs`), which the block's next run loads through
    /// VMLOAD: DispatchVp's host writes the VP's record's values before a run, ones that hv-vp's
    /// dispatch checked (`exits::msrs_loadable`), since VMLOAD loads LSTAR, CSTAR, and KernelGsBase
    /// as written only where they're canonical (hv-hwspec's `svm::state::vmload_loaded`). The view
    /// holds SFMASK's bits 31:0, which are all of a checked record's. Everything else that the
    /// block holds stays as it was.
    pub fn set_syscall_msrs(&mut self, m: [u64; 5])
        ensures
            final(self).guest() == (Guest {
                syscall: Some(spec::syscall_named(m@.update(3, m@[3] & 0xffff_ffff))),
                ..old(self).guest()
            }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            final(self).spec_ctrl_view() == old(self).spec_ctrl_view(),
            final(self).virtualizes_spec_ctrl() == old(self).virtualizes_spec_ctrl(),
            final(self).spec_ctrl_bits() == old(self).spec_ctrl_bits(),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let p = page_mut(self.vmcb, &mut self.perm);
        p.save.star = m[0];
        p.save.lstar = m[1];
        p.save.cstar = m[2];
        p.save.sfmask = m[3];
        p.save.kernel_gs_base = m[4];
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Holds `filter`, whose maps are at `io` and `msr`, and names them in the VMCB (`set_filter`).
    fn set_maps(&mut self, filter: &Filter, io: u64, msr: u64)
        requires
            io == filter.io_pa(),
            msr == filter.msr_pa(),
        ensures
            final(self).guest() == (Guest { filter: filter@, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: virt::Caps| #[trigger]
                final(self).filter_ok(c) == Block::filter_wf(filter, c),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.filter = *filter;
        let p = page_mut(self.vmcb, &mut self.perm);
        p.control.iopm_base_pa = io;
        p.control.msrpm_base_pa = msr;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Sets the VMCB's TSC offset to `offset` (`set_tsc_offset`).
    fn set_tsc(&mut self, offset: u64)
        ensures
            final(self).guest() == (Guest { tsc_offset: offset, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        let p = page_mut(self.vmcb, &mut self.perm);
        p.control.tsc_offset = offset;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Sets nCR3 to `nested_root`, and the VP tag to `vp_tag` (`set_translation`).
    fn set_root(&mut self, nested_root: u64, vp_tag: u64)
        ensures
            final(self).guest() == (Guest { nested_root, vp_tag, ..old(self).guest() }),
            final(self).placement() == old(self).placement(),
            old(self).canonical() ==> final(self).canonical(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
        no_unwind
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.vp_tag = vp_tag;
        let p = page_mut(self.vmcb, &mut self.perm);
        p.control.nested_cr3 = nested_root;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Records where the block runs (`ControlBlock::placement`): on CPU `cpu`, or nowhere, which
    /// also leaves it unlaunched. A processor holds nothing of a block between its runs but the
    /// block's ASID, which each entry takes again (`asid::Pool::assign`), since hv sets no VMCB
    /// clean bit (`spec::Block::is_canonical`). So nothing else of the block changes, nor do the
    /// entry checks on it.
    pub(crate) fn place(&mut self, cpu: Option<u32>)
        ensures
            final(self).placement() == (Placement {
                cpu: match cpu {
                    Some(c) => Some(c as nat),
                    None => None,
                },
                launched: cpu is Some && old(self).placement().launched,
                ..old(self).placement()
            }),
            final(self).guest() == old(self).guest(),
            final(self).canonical() == old(self).canonical(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            forall|c: SvmCaps| #[trigger]
                entry::spec::valid(c, *final(self)) == entry::spec::valid(c, *old(self)),
            forall|c: SvmCaps| #[trigger]
                entry::spec::controls_ok(c, *final(self)) == entry::spec::controls_ok(
                    c,
                    *old(self),
                ),
    {
        proof {
            use_type_invariant(&*self);
        }
        let launched = cpu.is_some() && self.controls.launched;
        self.controls.cpu = cpu;
        self.controls.launched = launched;
        proof {
            proofs::lemma_placed(*old(self), *self);
        }
    }

    /// Records that the block's guest ran (`ControlBlock::placement`'s launch state), as
    /// `Processor::enter` does after every exit but one that ran nothing. Nothing else changes.
    pub(crate) fn set_launched(&mut self)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).placement() == (Placement { launched: true, ..old(self).placement() }),
            final(self).guest() == old(self).guest(),
            final(self).exit_report() == old(self).exit_report(),
            final(self).canonical() == old(self).canonical(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            forall|c: SvmCaps| #[trigger]
                entry::spec::valid(c, *final(self)) == entry::spec::valid(c, *old(self)),
            forall|c: SvmCaps| #[trigger]
                entry::spec::controls_ok(c, *final(self)) == entry::spec::controls_ok(
                    c,
                    *old(self),
                ),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.launched = true;
        proof {
            proofs::lemma_placed(*old(self), *self);
        }
    }

    /// Keeps hv-spec's report `m` of the block's last exit (`ControlBlock::exit_report`), which
    /// changes nothing else.
    pub(crate) fn set_exit_report(&mut self, Ghost(m): Ghost<hv_spec::exit::ExitInfo>)
        ensures
            final(self).spec_routed() == old(self).spec_routed(),
            final(self).exit_report() == m,
            final(self).placement() == old(self).placement(),
            final(self).guest() == old(self).guest(),
            final(self).canonical() == old(self).canonical(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            forall|c: SvmCaps| #[trigger]
                entry::spec::valid(c, *final(self)) == entry::spec::valid(c, *old(self)),
            forall|c: SvmCaps| #[trigger]
                entry::spec::controls_ok(c, *final(self)) == entry::spec::controls_ok(
                    c,
                    *old(self),
                ),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.exit_report = Ghost(m);
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Keeps `t`, what `exit::route` read of the exit that it routed, or what the run starts with,
    /// which changes nothing else.
    pub(crate) fn set_routed(&mut self, Ghost(t): Ghost<exit::Routed>)
        ensures
            final(self).spec_routed() == t,
            final(self).exit_report() == old(self).exit_report(),
            final(self).placement() == old(self).placement(),
            final(self).guest() == old(self).guest(),
            final(self).canonical() == old(self).canonical(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            forall|c: SvmCaps| #[trigger]
                entry::spec::valid(c, *final(self)) == entry::spec::valid(c, *old(self)),
            forall|c: SvmCaps| #[trigger]
                entry::spec::controls_ok(c, *final(self)) == entry::spec::controls_ok(
                    c,
                    *old(self),
                ),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.routed = Ghost(t);
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    /// Records how far the run got (`exit::Routed::end`), which changes nothing else.
    pub(crate) fn set_end(&mut self, Ghost(e): Ghost<exit::End>)
        ensures
            final(self).spec_routed() == (exit::Routed { end: e, ..old(self).spec_routed() }),
            final(self).exit_report() == old(self).exit_report(),
            final(self).placement() == old(self).placement(),
            final(self).guest() == old(self).guest(),
            final(self).canonical() == old(self).canonical(),
            final(self).exited() == old(self).exited(),
            final(self).page() == old(self).page(),
            final(self).spec_iret_step() == old(self).spec_iret_step(),
            final(self).asid_given_up() == old(self).asid_given_up(),
            forall|c: virt::Caps| #[trigger] final(self).filter_ok(c) == old(self).filter_ok(c),
            forall|c: SvmCaps| #[trigger]
                entry::spec::valid(c, *final(self)) == entry::spec::valid(c, *old(self)),
            forall|c: SvmCaps| #[trigger]
                entry::spec::controls_ok(c, *final(self)) == entry::spec::controls_ok(
                    c,
                    *old(self),
                ),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.routed = Ghost(exit::Routed { end: e, ..self.routed@ });
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }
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

    /// SVM fixes no bit of CR0, CR4, or IA32_EFER in the view: EFER.SVME, which VMRUN needs, stays
    /// in the VMCB, outside the view, which shows the guest's own SVME (`svme`).
    open spec fn spec_fixed() -> Fixed {
        Fixed { cr0: 0, cr4: 0, efer: 0 }
    }

    proof fn lemma_fixed() {
        assert(0u64 & !0x20u64 == 0 && 0u64 & !0x2000u64 == 0) by (bit_vector);
    }

    fn fixed() -> (f: Fixed) {
        Fixed { cr0: 0, cr4: 0, efer: 0 }
    }

    /// VMRUN and #VMEXIT do, or the trampoline's VMLOAD and VMSAVE, or hv-svm's own code.
    open spec fn switches(r: HwReg, spec_ctrl: bool) -> bool {
        spec::vmrun_switches(r) || vmload_loads(r) || spec::code_switches(r, spec_ctrl)
    }

    open spec fn held(g: Guest, r: HwReg) -> int {
        run::regs::due(g, r)
    }

    open spec fn untouched(r: HwReg) -> bool {
        spec::transitions_spare(r) && !spec::code_switches(r, true)
    }

    /// The VMCB holds them (`syscall_view`), for VMLOAD to load and VMSAVE to save.
    open spec fn switches_syscall() -> bool {
        true
    }

    fn syscall_in_block() -> (r: bool) {
        true
    }

    proof fn lemma_syscall(&self) {
    }

    proof fn lemma_switches(r: HwReg, spec_ctrl: bool) {
        proofs::lemma_switches(r, spec_ctrl);
    }

    /// The IOPM's three frames from `Filter::io_pa` and the MSRPM's two from `Filter::msr_pa` lie
    /// below 2^`caps.phys_width`, and so do the frames right after them, as VMRUN needs (§15.10.1,
    /// §15.11).
    open spec fn filter_wf(filter: &Filter, caps: virt::Caps) -> bool {
        spec::maps_ok(filter.io_pa(), filter.msr_pa(), caps.phys_width)
    }

    /// The maps that the VMCB names do.
    open spec fn filter_ok(&self, caps: virt::Caps) -> bool {
        self.maps_named_ok(caps.phys_width)
    }

    open spec fn msr_covered(msr: u32) -> bool {
        crate::filter::spec::covered(msr)
    }

    /// The VMCB's fields beyond the view are in hv's form (`spec::Block::is_canonical`).
    open spec fn canonical(&self) -> bool {
        self.is_canonical()
    }

    proof fn lemma_regs_fit(&self) {
        assert forall|r: Reg| r.wf() implies #[trigger] r.fits(self.guest().reg(r)) by {
            lemma_regs(r);
            proofs::lemma_fits(*self, r);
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

    fn set_reg(&mut self, r: Reg, v: u64) {
        self.write(r, v);
        proof {
            reveal(spec::assigned);
            lemma_regs(r);
            assert(self.guest().regs =~= old(self).guest().regs.insert(r, v));
        }
    }

    fn activity(&self) -> (a: Activity) {
        self.controls.activity
    }

    /// The block holds nothing beyond the view that INIT discards, so a wait for a SIPI changes
    /// only the activity.
    fn set_activity(&mut self, a: Activity) {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.activity = a;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn interruptibility(&self) -> (i: Interruptibility) {
        let rflags = self.read(Reg::Rflags);
        proof {
            lemma_regs(Reg::Rflags);
        }
        Interruptibility {
            interrupt_flag: rflags & 0x200 != 0,
            shadow: self.controls.shadow,
            nmi_blocked: self.controls.nmi_blocked,
        }
    }

    fn set_blocking(&mut self, shadow: bool, nmi_blocked: bool) {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.shadow = shadow;
        self.controls.nmi_blocked = nmi_blocked;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn set_plan(&mut self, p: Plan) {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.plan = p;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn set_intercepts(&mut self, x: Intercepts) {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.intercepts = x;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn set_filter(&mut self, filter: &Filter) {
        let (io, msr) = (filter.io_pa(), filter.msr_pa());
        self.set_maps(filter, io, msr);
    }

    fn cr_ownership(&self) -> (r: (Owned, Owned)) {
        (self.controls.cr0_owned, self.controls.cr4_owned)
    }

    fn set_cr_ownership(&mut self, cr0: Owned, cr4: Owned) {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.cr0_owned = cr0;
        self.controls.cr4_owned = cr4;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn set_timer(&mut self, deadline: Option<u64>) {
        proof {
            use_type_invariant(&*self);
        }
        self.controls.timer = deadline;
        proof {
            assert(self.guest().regs =~= old(self).guest().regs);
        }
    }

    fn set_tsc_offset(&mut self, offset: u64) {
        self.set_tsc(offset);
    }

    fn nested_root(&self) -> (r: u64) {
        proof {
            use_type_invariant(self);
        }
        ptr_ref(self.vmcb, Tracked(self.perm.borrow())).control.nested_cr3
    }

    fn vp_tag(&self) -> (t: u64) {
        self.controls.vp_tag
    }

    /// nCR3 is `nested_root` itself. hv enters a block only with controls that hv-virt's
    /// `controls_wf` accepts, whose root is 4-KByte aligned and addressable, so nCR3's bits 11:0,
    /// PWT and PCD among them, are 0, and the root is the tag under which the processor caches the
    /// partition's translations.
    fn set_translation(&mut self, nested_root: u64, vp_tag: u64) {
        self.set_root(nested_root, vp_tag);
    }
}

} // verus!
