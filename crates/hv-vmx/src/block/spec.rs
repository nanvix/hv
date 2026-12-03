// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX control block's view: what hv-virt sees of the VMCS shadow and the state beside it.

use hv_hwspec::vmx::controls::VmcsControls;
use hv_hwspec::vmx::guest::{Segment as Descriptor, VmcsGuest};
use hv_virt::block::spec::Placement;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Owned, Reg, Segment};
use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, set_int_range};

use super::{Block, Part};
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

/// The number of segment register `s`, 0 to 7.
pub open spec fn segment_number(s: Segment) -> int {
    match s {
        Segment::Es => 0,
        Segment::Cs => 1,
        Segment::Ss => 2,
        Segment::Ds => 3,
        Segment::Fs => 4,
        Segment::Gs => 5,
        Segment::Ldtr => 6,
        Segment::Tr => 7,
    }
}

/// The segment register with number `i`.
pub open spec fn numbered_segment(i: int) -> Segment {
    match i as u8 {
        0 => Segment::Es,
        1 => Segment::Cs,
        2 => Segment::Ss,
        3 => Segment::Ds,
        4 => Segment::Fs,
        5 => Segment::Gs,
        6 => Segment::Ldtr,
        _ => Segment::Tr,
    }
}

/// A number for each well-formed register, 0 to 70: the general registers, the debug-address
/// registers, the parts of the segment registers, then the others.
pub open spec fn reg_number(r: Reg) -> int {
    match r {
        Reg::Gpr(n) => n as int,
        Reg::Dr(n) => 16 + n,
        Reg::Selector(s) => 20 + segment_number(s),
        Reg::Base(s) => 28 + segment_number(s),
        Reg::Limit(s) => 36 + segment_number(s),
        Reg::Attributes(s) => 44 + segment_number(s),
        Reg::Rip => 52,
        Reg::Rflags => 53,
        Reg::Cr0 => 54,
        Reg::Cr2 => 55,
        Reg::Cr3 => 56,
        Reg::Cr4 => 57,
        Reg::Dr6 => 58,
        Reg::Dr7 => 59,
        Reg::Efer => 60,
        Reg::Pat => 61,
        Reg::DebugCtl => 62,
        Reg::SysenterCs => 63,
        Reg::SysenterEsp => 64,
        Reg::SysenterEip => 65,
        Reg::GdtrBase => 66,
        Reg::GdtrLimit => 67,
        Reg::IdtrBase => 68,
        Reg::IdtrLimit => 69,
        Reg::PendingDebug => 70,
    }
}

/// The register with number `i`.
pub open spec fn numbered_reg(i: int) -> Reg {
    if i < 16 {
        Reg::Gpr(i as u8)
    } else if i < 20 {
        Reg::Dr((i - 16) as u8)
    } else if i < 52 {
        let s = numbered_segment((i - 20) % 8);
        match ((i - 20) / 8) as u8 {
            0 => Reg::Selector(s),
            1 => Reg::Base(s),
            2 => Reg::Limit(s),
            _ => Reg::Attributes(s),
        }
    } else {
        match i as u8 {
            52 => Reg::Rip,
            53 => Reg::Rflags,
            54 => Reg::Cr0,
            55 => Reg::Cr2,
            56 => Reg::Cr3,
            57 => Reg::Cr4,
            58 => Reg::Dr6,
            59 => Reg::Dr7,
            60 => Reg::Efer,
            61 => Reg::Pat,
            62 => Reg::DebugCtl,
            63 => Reg::SysenterCs,
            64 => Reg::SysenterEsp,
            65 => Reg::SysenterEip,
            66 => Reg::GdtrBase,
            67 => Reg::GdtrLimit,
            68 => Reg::IdtrBase,
            69 => Reg::IdtrLimit,
            _ => Reg::PendingDebug,
        }
    }
}

/// The registers that hv-virt's view of a block maps: every well-formed one (`lemma_regs`), as a
/// finite set.
pub open spec fn regs() -> Set<Reg> {
    set_int_range(0, 71).map_by(|i: int| numbered_reg(i), |r: Reg| reg_number(r))
}

/// The view maps every well-formed register.
pub proof fn lemma_regs(r: Reg)
    requires
        r.wf(),
    ensures
        regs().contains(r),
{
    lemma_int_range(0, 71);
    set_int_range(0, 71).lemma_map_by_contains(|i: int| numbered_reg(i), |r: Reg| reg_number(r), r);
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
    &&& new.filter == old.filter && new.timer == old.timer
    &&& new.nested_root == old.nested_root && new.vp_tag == old.vp_tag
    &&& new.cpu == old.cpu && new.launched == old.launched && new.child == old.child
}

/// Interruptibility states `old` and `new` block alike what hv-virt sees, the shadow and NMIs, and
/// differ at most in the shadow's kind: blocking by STI (bit 0) or by MOV SS (bit 1).
pub open spec fn same_blocking(old: u32, new: u32) -> bool {
    &&& view::shadow(new) == view::shadow(old) && view::nmi_blocked(new) == view::nmi_blocked(old)
    &&& new & !3 == old & !3
}

<<<<<<< HEAD
/// What a reset state needs of the guest state that hv-virt's view leaves out (SDM Vol. 3C
/// §27.4): no shadow VMCS linked; no pending debug exception but the ones that the view holds,
/// and no blocking but by STI, MOV SS, or NMI, which the view holds too (`events_clear`); and no
/// access-rights bit above the unusable bit (bit 16) and no descriptor-table limit bit above bit
/// 15, which the view drops. Opaque, so that only the proofs that read its parts carry them.
#[verifier::opaque]
pub open spec fn hidden_clear(g: VmcsGuest) -> bool {
    &&& g.link_pointer == u64::MAX
    &&& events_clear(g)
    &&& g.es.access_rights < 0x2_0000 && g.cs.access_rights < 0x2_0000
    &&& g.ss.access_rights < 0x2_0000 && g.ds.access_rights < 0x2_0000
    &&& g.fs.access_rights < 0x2_0000 && g.gs.access_rights < 0x2_0000
    &&& g.ldtr.access_rights < 0x2_0000 && g.tr.access_rights < 0x2_0000
    &&& g.gdtr_limit <= 0xffff && g.idtr_limit <= 0xffff
}

/// Guest state `g` has no pending debug exception outside B0 to B3 and BS, which the view's
/// `PendingDebug` holds, so none by an enabled breakpoint (bit 12) or by RTM (bit 16); and
/// nothing blocks events but STI, MOV SS, or NMI: no SMI or enclave interruption.
pub open spec fn events_clear(g: VmcsGuest) -> bool {
    g.pending_debug & !0x400f == 0 && g.interruptibility & !0xb == 0
}

/// Block `new`, which a setter made of `old`, keeps what a reset state needs beyond hv-virt's
/// view: hidden guest state that was clear stays clear, unless `new` has a breakpoint pending
/// that DR7 enables (bit 12, which `PendingDebug` and DR7 writes derive), and unrestricted guest
/// stays on.
pub open(crate) spec fn keeps_hidden(old: Block, new: Block) -> bool {
    &&& old.hidden_clear() && new.vmcs.checked.guest.pending_debug & 0x1000 == 0
        ==> new.hidden_clear()
    &&& old.unrestricted() ==> new.unrestricted()
}

/// Block `new`, which a setter made of `old`, holds `old`'s guest state: the setter changed only
/// controls, or state beside the VMCS.
pub open(crate) spec fn guest_kept(old: Block, new: Block) -> bool {
    new.vmcs.checked.guest == old.vmcs.checked.guest
}

/// Controls `c` with "activate secondary controls" (primary bit 31) and "unrestricted guest"
/// (secondary bit 7) run the guest under unrestricted guest.
pub proof fn lemma_unrestricted(c: VmcsControls)
    requires
        c.proc1 & 0x8000_0000 != 0 && c.proc2 & 0x80 != 0,
    ensures
        c.unrestricted_guest(),
{
    let (proc1, proc2) = (c.proc1, c.proc2);
    assert((proc1 as u64) & (1u64 << 31u64) != 0 && (proc2 as u64) & (1u64 << 7u64) != 0)
        by (bit_vector)
        requires
            proc1 & 0x8000_0000 != 0 && proc2 & 0x80 != 0,
    ;
||||||| merged common ancestors
=======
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

/// Block `new`, which a setter made of `old`, is canonical if `old` was (`Block::is_canonical`).
pub open(crate) spec fn keeps_canonical(old: Block, new: Block) -> bool {
    old.is_canonical() ==> new.is_canonical()
}

/// Physical address `a` starts a 4-KByte frame below 2^`width`, as the VM-entry checks want a
/// bitmap's (`hv_hwspec::vmx::controls::page_addr_ok`, for that physical-address width).
pub open spec fn frame_ok(a: u64, width: u64) -> bool {
    a & 0xfff == 0 && a >> width == 0
}

/// The bitmaps of a filter at `pa`, I/O bitmaps A and B and the MSR bitmap in the three frames
/// from `pa`, lie below 2^`width` (`ControlBlock::filter_wf`).
pub open spec fn filter_frames_ok(pa: u64, width: u64) -> bool {
    &&& frame_ok(pa, width)
    &&& frame_ok((pa + 0x1000) as u64, width)
    &&& frame_ok((pa + 0x2000) as u64, width)
>>>>>>> origin/main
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
            tsc_offset: u.tsc_offset,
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

<<<<<<< HEAD
    /// The block's guest state beyond hv-virt's view is clear (`hidden_clear`).
    pub open(crate) spec fn hidden_clear(&self) -> bool {
        hidden_clear(self.vmcs.checked.guest)
    }

    /// The block's guest has no pending debug exception, and no blocking by SMI or by enclave
    /// interruption (`events_clear`).
    pub open(crate) spec fn events_clear(&self) -> bool {
        events_clear(self.vmcs.checked.guest)
    }

    /// The block runs its guest under unrestricted guest (`lemma_unrestricted`).
    pub open(crate) spec fn unrestricted(&self) -> bool {
        let c = self.vmcs.checked.controls;
        c.proc1 & 0x8000_0000 != 0 && c.proc2 & 0x80 != 0
||||||| merged common ancestors
=======
    /// The block's state beyond hv-virt's view follows from the view (`canonical_guest`,
    /// `canonical_controls`).
    pub open(crate) spec fn is_canonical(&self) -> bool {
        canonical_guest(self.vmcs.checked.guest) && canonical_controls(self.vmcs.checked.controls)
    }

    /// The bitmaps that the controls name lie below 2^`width` (`ControlBlock::filter_ok`).
    pub open(crate) spec fn bitmaps_ok(&self, width: u64) -> bool {
        let c = self.vmcs.checked.controls;
        frame_ok(c.io_bitmap_a, width) && frame_ok(c.io_bitmap_b, width) && frame_ok(
            c.msr_bitmap,
            width,
        )
>>>>>>> origin/main
    }
}

} // verus!
