// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX control block's view: what hv-virt sees of the VMCS shadow and the state beside it.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::regs::Reg as HwReg;
use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::exits::ExceptionControls;
use hv_hwspec::vmx::guest::{Segment as Descriptor, VmcsGuest};
use hv_virt::block::spec::Placement;
use hv_virt::guest::spec::{Guest, regs};
use hv_virt::guest::{Owned, Reg, Segment};
use vstd::prelude::*;

use super::{Block, Part};
use crate::run::soft_spec::{bit, covered, due, own};
use crate::run::{CpuRegFile, SoftSwitch};
use crate::view::spec as view;

verus! {

/// Segment register `s` of guest state `g`.
pub open spec fn descriptor(g: VmcsGuest, s: Segment) -> Descriptor {
    match s {
        Segment::Es => g.es,
        Segment::Cs => g.cs,
        Segment::Ss => g.ss,
        Segment::Ds => g.ds,
        Segment::Fs => g.fs,
        Segment::Gs => g.gs,
        Segment::Ldtr => g.ldtr,
        Segment::Tr => g.tr,
    }
}

/// Guest state `g` with its segment registers zeroed: what a write to a segment register leaves
/// as it was.
pub open spec fn without_segments(g: VmcsGuest) -> VmcsGuest {
    let z = Descriptor { selector: 0, base: 0, limit: 0, access_rights: 0 };
    VmcsGuest { es: z, cs: z, ss: z, ds: z, fs: z, gs: z, ldtr: z, tr: z, ..g }
}

/// What hv-virt sees of part `p` of segment register `d`.
pub open spec fn part(d: Descriptor, p: Part) -> u64 {
    match p {
        Part::Selector => d.selector as u64,
        Part::Base => d.base,
        Part::Limit => d.limit as u64,
        Part::Attributes => view::attributes(d.access_rights),
    }
}

/// Block `new` is `old` with register `r` set to `v`: `r` reads `v`, the other registers read as
/// before, and the rest of the shadow that hv-virt sees is unchanged; only the interrupt shadow's
/// kind may change (`same_blocking`). Opaque, so that callers frame a register by name rather
/// than by the view's cases.
#[verifier::opaque]
pub open(crate) spec fn assigned(old: Block, new: Block, r: Reg, v: u64) -> bool {
    &&& forall|k: Reg| #[trigger]
        new.reg_view(k) == if k == r {
            v
        } else {
            old.reg_view(k)
        }
    &&& new.vmcs.region == old.vmcs.region && new.vmcs.launched == old.vmcs.launched
    &&& new.vmcs.checked.controls == old.vmcs.checked.controls
    &&& new.vmcs.checked.guest.activity == old.vmcs.checked.guest.activity
    &&& same_blocking(
        old.vmcs.checked.guest.interruptibility,
        new.vmcs.checked.guest.interruptibility,
    )
    &&& new.vmcs.unchecked.exception_bitmap == old.vmcs.unchecked.exception_bitmap
    &&& new.vmcs.unchecked.cr0_mask == old.vmcs.unchecked.cr0_mask
    &&& new.vmcs.unchecked.cr0_read_shadow == old.vmcs.unchecked.cr0_read_shadow
    &&& new.vmcs.unchecked.cr4_mask == old.vmcs.unchecked.cr4_mask
    &&& new.vmcs.unchecked.cr4_read_shadow == old.vmcs.unchecked.cr4_read_shadow
    &&& new.vmcs.unchecked.tsc_offset == old.vmcs.unchecked.tsc_offset
    &&& new.filter == old.filter && new.timer == old.timer && new.spec_ctrl == old.spec_ctrl
    &&& new.nested_root == old.nested_root && new.vp_tag == old.vp_tag
    &&& new.cpu == old.cpu && new.launched == old.launched && new.child == old.child
    &&& new.vmcs.soft_set == match soft_name(r) {
        Some(q) => old.vmcs.soft_set | bit(q),
        None => old.vmcs.soft_set,
    }
}

/// hv-hwspec's name of register `r`, if it's a soft one (`run::soft_spec::soft`).
pub open spec fn soft_name(r: Reg) -> Option<HwReg> {
    match r {
        Reg::Cr2 => Some(HwReg::Cr2),
        Reg::Dr(n) => Some(HwReg::Dr(n)),
        Reg::Dr6 => Some(HwReg::Dr(6)),
        _ => None,
    }
}

/// hv-hwspec's name of register `r`, if hv-vmx's code switches it: a soft one, or a general one
/// but RSP (`run::soft_spec::covered`).
pub open spec fn switched_name(r: Reg) -> Option<HwReg> {
    match r {
        Reg::Gpr(n) => if n != 4 {
            Some(HwReg::Gpr(n))
        } else {
            None
        },
        _ => soft_name(r),
    }
}

/// From block `old` to `new`, hv set none of the registers that hv-vmx's code switches, so what's
/// due to the guest in each of them is as it was (`run::soft_spec::due`, T6), as after each of the
/// block's setters but `set_reg`.
pub open(crate) spec fn soft_same(old: Block, new: Block) -> bool {
    own(new.vmcs, new.child) == own(old.vmcs, old.child)
}

/// After hv set register `r` of block `old` to `v`, which gave `new`: `v` is due to the guest in
/// `r` at its next entry, if hv-vmx's code switches `r`, and in every other such register, what was
/// due before (`run::soft_spec::due`, T6). That holds on whatever processor the guest enters next
/// (`s`).
pub open(crate) spec fn soft_assigned(old: Block, new: Block, r: Reg, v: u64) -> bool {
    forall|s: SoftSwitch<CpuRegFile>, q: HwReg|
        covered(q) ==> #[trigger] due(s, own(new.vmcs, new.child), q) == if switched_name(r)
            == Some(q) {
            s.loaded(q, v) as int
        } else {
            due(s, own(old.vmcs, old.child), q)
        }
}

impl Block {
    /// hv has set none of the block's soft registers since its guest last ran, as in a new block.
    /// So the root finds what it left there, and not the new block's zeros (`run::soft_spec::due`,
    /// T6).
    pub open(crate) spec fn nothing_set(&self) -> bool {
        self.vmcs.soft_set == 0
    }
}

/// Interruptibility states `old` and `new` block alike what hv-virt sees, the shadow and NMIs, and
/// differ at most in the shadow's kind: blocking by STI (bit 0) or by MOV SS (bit 1).
pub open spec fn same_blocking(old: u32, new: u32) -> bool {
    &&& view::shadow(new) == view::shadow(old) && view::nmi_blocked(new) == view::nmi_blocked(old)
    &&& new & !3 == old & !3
}

/// What the VM-entry checks read of guest state `g` beyond hv-virt's view follows from the view,
/// so that the checks read only the view (`ControlBlock::canonical`): no shadow VMCS linked; an
/// activity state that the view names; blocking by STI only with RFLAGS.IF and never with
/// blocking by MOV SS, and none by SMI or by enclave interruption; no pending debug exception but
/// the view's and the enabled-breakpoint bit (12), which the checks read only with RTM's (bit 16);
/// access rights that `canonical_rights` describes; and no descriptor-table limit bit above bit
/// 15. Opaque, so that only the proofs that read its parts carry them.
#[verifier::opaque]
pub open spec fn canonical_guest(g: VmcsGuest) -> bool {
    &&& g.link_pointer == u64::MAX
    &&& g.activity <= 3
    &&& g.interruptibility & !0xb == 0 && g.interruptibility & 3 != 3
    &&& g.interruptibility & 1 != 0 ==> g.rflags & 0x200 != 0
    &&& g.pending_debug & !0x500f == 0
    &&& canonical_rights(g.es.access_rights) && canonical_rights(g.cs.access_rights)
    &&& canonical_rights(g.ss.access_rights) && canonical_rights(g.ds.access_rights)
    &&& canonical_rights(g.fs.access_rights) && canonical_rights(g.gs.access_rights)
    &&& canonical_rights(g.ldtr.access_rights) && canonical_rights(g.tr.access_rights)
    &&& g.gdtr_limit <= 0xffff && g.idtr_limit <= 0xffff
}

/// Access rights `ar` are what `view::access_rights` makes of the attributes that the view reads:
/// no bit above the unusable bit (16), which is set exactly when P (bit 7) isn't.
pub open spec fn canonical_rights(ar: u32) -> bool {
    ar < 0x2_0000 && (ar & 0x1_0000 != 0) == (ar & 0x80 == 0)
}

/// What the guest-state checks read of controls `c` beyond hv-virt's view is what hv sets
/// (`canonical_guest` for the guest state): unrestricted guest; loading the debug controls,
/// IA32_PAT, and IA32_EFER at entries; virtual NMIs exactly with NMI exiting; and no injected
/// event that the view doesn't name (`view::injection`).
pub open spec fn canonical_controls(c: VmcsControls) -> bool {
    &&& c.proc1 & 0x8000_0000 != 0 && c.proc2 & 0x80 != 0
    &&& c.entry & 0xc004 == 0xc004
    &&& (c.pin & 0x20 != 0) == (c.pin & 8 != 0)
    &&& view::injection(c.event, c.event_error_code, c.entry_instruction_length) is None ==> c.event
        & 0x8000_0000 == 0
}

/// The XSS-exiting bitmap of a block, a child's if `child` (`Unchecked::xss_exiting`): a child's
/// names every state component, and the root's none.
pub open spec fn xss_exiting(child: bool) -> u64 {
    if child {
        u64::MAX
    } else {
        0
    }
}

/// Block `new`, which a setter made of `old`, is canonical if `old` was (`Block::is_canonical`).
pub open(crate) spec fn keeps_canonical(old: Block, new: Block) -> bool {
    old.is_canonical() ==> new.is_canonical()
}

/// Physical address `a` starts a 4-KByte frame below 2^`width`, as the VM-entry checks want a
/// bitmap's (`hv_hwspec::vmx::controls::page_addr_ok`, for that physical-address width).
pub open spec fn frame_ok(a: u64, width: u64) -> bool {
    a & 0xfff == 0 && a >> width == 0
}

/// The bitmaps of a filter whose I/O bitmaps A and B are the two frames from `io_pa` and whose MSR
/// bitmap is the frame at `msr_pa` lie below 2^`width` (`ControlBlock::filter_wf`).
pub open spec fn filter_frames_ok(io_pa: u64, msr_pa: u64, width: u64) -> bool {
    &&& frame_ok(io_pa, width)
    &&& frame_ok((io_pa + 0x1000) as u64, width)
    &&& frame_ok(msr_pa, width)
}

impl Block {
    /// Guest register `r`, for a well-formed `r`: the general registers but RSP in the shadow's
    /// array, CR2, DR0 to DR3, and DR6 in its soft registers, and the others in their VMCS
    /// fields. The descriptor-table limits have 16 bits.
    pub open(crate) spec fn reg_view(&self, r: Reg) -> u64 {
        let g = self.vmcs.checked.guest;
        let u = self.vmcs.unchecked;
        match r {
            Reg::Gpr(n) => if n == 4 {
                u.rsp
            } else {
                self.vmcs.gprs@[n as int]
            },
            Reg::Rip => g.rip,
            Reg::Rflags => g.rflags,
            Reg::Cr0 => g.cr0,
            Reg::Cr2 => self.vmcs.soft.cr2,
            Reg::Cr3 => g.cr3,
            Reg::Cr4 => g.cr4,
            Reg::Dr(n) => self.vmcs.soft.dr@[n as int],
            Reg::Dr6 => self.vmcs.soft.dr6,
            Reg::Dr7 => g.dr7,
            Reg::PendingDebug => view::pending_debug(g.pending_debug),
            Reg::Efer => g.efer,
            Reg::Pat => g.pat,
            Reg::DebugCtl => g.debugctl,
            Reg::SysenterCs => u.guest_sysenter_cs as u64,
            Reg::SysenterEsp => g.sysenter_esp,
            Reg::SysenterEip => g.sysenter_eip,
            Reg::Selector(s) => part(descriptor(g, s), Part::Selector),
            Reg::Base(s) => part(descriptor(g, s), Part::Base),
            Reg::Limit(s) => part(descriptor(g, s), Part::Limit),
            Reg::Attributes(s) => part(descriptor(g, s), Part::Attributes),
            Reg::GdtrBase => g.gdtr_base,
            Reg::GdtrLimit => (g.gdtr_limit & 0xffff) as u64,
            Reg::IdtrBase => g.idtr_base,
            Reg::IdtrLimit => (g.idtr_limit & 0xffff) as u64,
        }
    }

    /// hv-virt's view of the block (`ControlBlock::guest`).
    pub open(crate) spec fn guest_view(&self) -> Guest {
        let c = self.vmcs.checked.controls;
        let g = self.vmcs.checked.guest;
        let u = self.vmcs.unchecked;
        Guest {
            regs: Map::new(regs(), |r: Reg| self.reg_view(r)),
            syscall: None,
            spec_ctrl: self.spec_ctrl,
            activity: view::activity(g.activity),
            shadow: view::shadow(g.interruptibility),
            nmi_blocked: view::nmi_blocked(g.interruptibility),
            injection: view::injection(c.event, c.event_error_code, c.entry_instruction_length),
            interrupt_window: view::interrupt_window(c.proc1),
            nmi_window: view::nmi_window(c.proc1),
            intercepts: view::intercepts(c.pin, c.proc1, c.proc2, u.exception_bitmap),
            filter: self.filter@,
            cr0_owned: Owned { mask: u.cr0_mask, shadow: u.cr0_read_shadow },
            cr4_owned: Owned { mask: u.cr4_mask, shadow: u.cr4_read_shadow },
            timer: self.timer,
            nested_root: self.nested_root,
            vp_tag: self.vp_tag,
            tsc_offset: u.tsc_offset,
        }
    }

    /// Where the block stands (`ControlBlock::placement`): its VMCS's address names it.
    pub open(crate) spec fn placed(&self) -> Placement {
        Placement {
            id: self.vmcs.region,
            cpu: match self.cpu {
                Some(cpu) => Some(cpu as nat),
                None => None,
            },
            launched: self.launched,
            child: self.child,
        }
    }

    /// hv-spec's report of the block's last exit (`ControlBlock::exit_report`).
    pub open(crate) spec fn last_report(&self) -> hv_spec::exit::ExitInfo {
        self.exit_report@
    }

    /// Why `Cpu::enter` ended the block's last entry on an unsupported exit
    /// (`processor::spec::gave`).
    pub open(crate) spec fn spec_gave(&self) -> crate::processor::Gave {
        self.gave@
    }

    /// The block's state beyond hv-virt's view follows from the view (`canonical_guest`,
    /// `canonical_controls`), and its XSS-exiting bitmap from whether the VP is a child's
    /// (`xss_exiting`). Its page-fault error-code mask and match are 0, so a page fault exits by its
    /// bit of the exception bitmap alone, as every other exception does (SDM Vol. 3C §28.2). Its
    /// controls name its filter's bitmaps (`Filter::named_by`), so the processor finds there what
    /// the view's filter says (`processor::proofs::exits::lemma_filter_exits`). `new` makes a block
    /// so, and every setter and entry keeps it so. hv-vp needs it of every child's block, so no
    /// child runs with another XSS-exiting bitmap.
    pub open(crate) spec fn is_canonical(&self) -> bool {
        &&& canonical_guest(self.vmcs.checked.guest)
        &&& canonical_controls(self.vmcs.checked.controls)
        &&& self.vmcs.unchecked.xss_exiting == xss_exiting(self.child)
        &&& self.vmcs.unchecked.pf_error_code_mask == 0
        &&& self.vmcs.unchecked.pf_error_code_match == 0
        &&& self.filter.named_by(self.vmcs.checked.controls)
    }

    /// Physical memory `pm` holds the bitmaps of the block's filter (`filter::Filter::in_memory`).
    pub open(crate) spec fn filter_in_memory(&self, pm: PhysMem) -> bool {
        self.filter.in_memory(pm)
    }

    /// The fields that decide which of the guest's exceptions exit, as `run` writes them
    /// (hv-hwspec's `exception_exits`).
    pub open(crate) spec fn exception_controls(&self) -> ExceptionControls {
        let u = self.vmcs.unchecked;
        ExceptionControls {
            bitmap: u.exception_bitmap,
            pf_error_code_mask: u.pf_error_code_mask,
            pf_error_code_match: u.pf_error_code_match,
        }
    }

    /// The bitmaps that the controls name lie below 2^`width` (`ControlBlock::filter_ok`).
    pub open(crate) spec fn bitmaps_ok(&self, width: u64) -> bool {
        let c = self.vmcs.checked.controls;
        frame_ok(c.io_bitmap_a, width) && frame_ok(c.io_bitmap_b, width) && frame_ok(
            c.msr_bitmap,
            width,
        )
    }
}

} // verus!
