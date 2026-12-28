// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-virt's view of the SVM control block, and the forms that its setters keep the VMCB's fields
//! in.

use hv_hwspec::addr::PhysMem;
use hv_hwspec::init::cet_msr;
use hv_hwspec::regs::{IA32_DEBUGCTL, Reg as HwReg};
use hv_hwspec::svm::regs::{vmexit_overwrites, vmload_loads, vmrun_loads};
use hv_virt::block::spec::{CET_S, CET_U, IA32_SPEC_CTRL, Placement};
use hv_virt::guest::spec::{Guest, SyscallMsrs, regs};
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;

use crate::asid::spec::must_flush;
use crate::asid::{PagingRegs, Tag};
use crate::cpu::State;
use crate::view::spec::{attributes, vmcb_attributes};
use crate::vmcb::spec::{reserved_clear, zero};
use crate::vmcb::{Save, Segment, Vmcb};

use super::{Block, NP_ENABLE, Part, SVME};

verus! {

/// MSRs `m`, in hv-vp's `switch::SWITCHED_MSRS` order, by name: STAR, LSTAR, CSTAR, SFMASK, and
/// KernelGsBase.
pub open spec fn syscall_named(m: Seq<u64>) -> SyscallMsrs {
    SyscallMsrs { star: m[0], lstar: m[1], cstar: m[2], fmask: m[3], kernel_gs_base: m[4] }
}

impl Block {
    /// The permission reaches the VMCB, which holds a value, and the claim is on the VMCB's
    /// physical address.
    #[verifier::type_invariant]
    pub(super) open spec fn inv(self) -> bool {
        &&& self.perm@.ptr() == self.vmcb && self.perm@.is_init()
        &&& self.claim@.vmcb() == self.pa
    }

    /// The VMCB's physical address, which names it to the processor.
    pub open(super) spec fn spec_pa(&self) -> u64 {
        self.pa
    }

    /// The VMCB, as the block's permission holds it.
    pub open(super) spec fn page(&self) -> Vmcb {
        self.perm@.value()
    }

    /// hv-virt's view of the block (`ControlBlock::guest`): the registers (`reg_view`,
    /// `syscall_view`, `spec_ctrl_view`), the TSC offset and the nested root in the VMCB, and the
    /// rest beside it.
    pub open(super) spec fn guest_view(&self) -> Guest {
        let c = self.controls;
        Guest {
            regs: Map::new(regs(), |r: Reg| self.reg_view(r)),
            syscall: Some(self.syscall_view()),
            spec_ctrl: self.spec_ctrl_view(),
            activity: c.activity,
            shadow: c.shadow,
            nmi_blocked: c.nmi_blocked,
            injection: c.plan.inject,
            interrupt_window: c.plan.interrupt_window,
            nmi_window: c.plan.nmi_window,
            intercepts: c.intercepts,
            filter: c.filter@,
            cr0_owned: c.cr0_owned,
            cr4_owned: c.cr4_owned,
            timer: c.timer,
            tsc_offset: self.page().control.tsc_offset,
            nested_root: self.page().control.nested_cr3,
            vp_tag: c.vp_tag,
        }
    }

    /// Where the block stands (`ControlBlock::placement`): its VMCB's address names it.
    pub open(super) spec fn placed(&self) -> Placement {
        Placement {
            id: self.pa,
            cpu: match self.controls.cpu {
                Some(cpu) => Some(cpu as nat),
                None => None,
            },
            launched: self.controls.launched,
            child: self.controls.child,
        }
    }

    /// hv-spec's report of the block's last exit (`ControlBlock::exit_report`).
    pub open(super) spec fn last_report(&self) -> hv_spec::exit::ExitInfo {
        self.exit_report@
    }

    /// The block's state beyond hv-virt's view is in hv's form, which the models of VMRUN and of
    /// what it reads assume (`hv_hwspec::svm::vmrun::vmcb_modeled`): the fields that hold registers
    /// are canonical; the bytes that the VMCB doesn't name are 0; nested paging is on, and nothing
    /// else of 090h; no LBR, VMSAVE and VMLOAD, IBS, or PMC virtualization (0B8h) and no clean
    /// bit; and the maps that the VMCB names are the filter's. #VMEXIT keeps each of these but the
    /// register fields (`hv_hwspec::svm::state::switch_frame`), whose forms the backend restores
    /// after each exit (`Block::settle`). The fields that #VMEXIT may rewrite beyond the registers,
    /// such as the interrupt-state word, S_CET, and SPEC_CTRL's, each entry writes in full (V10).
    /// The VP's IA32_SPEC_CTRL sets only the block's bits of it (`spec_ctrl_bits`), which the
    /// backend checks again after each exit that leaves a value there (`Block::conclude_switch`).
    /// And what the processor caches under the block's ASID suits the guest (`asid_suits`), so that
    /// each entry, which is with a canonical block, finds nothing there that hv had to flush.
    pub open(super) spec fn is_canonical(&self) -> bool {
        let v = self.page();
        &&& canonical_save(v.save)
        &&& reserved_clear(&v)
        &&& v.control.nested_control == NP_ENABLE
        &&& v.control.virtualization_extensions == 0
        &&& v.control.vmcb_clean == 0
        &&& v.control.iopm_base_pa == self.controls.filter.io_pa()
        &&& v.control.msrpm_base_pa == self.controls.filter.msr_pa()
        &&& self.spec_ctrl_view() & !self.controls.spec_ctrl_bits == 0
        &&& self.asid_suits()
    }

    /// What a run keeps of a canonical block's form (`run::spec::run_frame`): all of
    /// `is_canonical` but the state-save area's fields, the control area's bytes from 0E0h, where
    /// EXITINTDATA and EVENTINJDATA are, and the bound on the VP's IA32_SPEC_CTRL, which the run
    /// path restores after the exit (`Block::conclude_switch`, `Block::settle`).
    pub open(super) spec fn exited(&self) -> bool {
        let v = self.page();
        &&& zero(v.control.reserved_018@) && zero(v.control.reserved_05d@)
        &&& zero(v.control.reserved_0c4@) && zero(v.save.reserved_0a0@)
        &&& zero(v.save.reserved_0cc@) && zero(v.save.reserved_0d8@)
        &&& zero(v.save.reserved_180@) && zero(v.save.reserved_248@)
        &&& zero(v.save.reserved_298@) && zero(v.reserved_6e8@)
        &&& v.control.nested_control == NP_ENABLE
        &&& v.control.virtualization_extensions == 0
        &&& v.control.vmcb_clean == 0
        &&& v.control.iopm_base_pa == self.controls.filter.io_pa()
        &&& v.control.msrpm_base_pa == self.controls.filter.msr_pa()
        &&& self.asid_suits()
    }

    /// Physical memory `pm` holds the maps of the block's filter (`filter::Filter::in_memory`).
    pub open(super) spec fn filter_in_memory(&self, pm: PhysMem) -> bool {
        self.controls.filter.in_memory(pm)
    }

    /// Physical memory `pm` holds the MSRPM of the block's filter
    /// (`filter::Filter::msr_in_memory`).
    pub open(super) spec fn msrpm_in_memory(&self, pm: PhysMem) -> bool {
        self.controls.filter.msr_in_memory(pm)
    }

    /// The maps that the VMCB names lie below 2^`width` (`ControlBlock::filter_ok`).
    pub open(super) spec fn maps_named_ok(&self, width: u64) -> bool {
        maps_ok(self.page().control.iopm_base_pa, self.page().control.msrpm_base_pa, width)
    }

    /// The processor virtualizes IA32_SPEC_CTRL, as `Block::new` was told.
    pub open(super) spec fn virtualizes_spec_ctrl(&self) -> bool {
        self.controls.spec_ctrl_virtualized
    }

    /// The VP's IA32_SPEC_CTRL: the VMCB's SPEC_CTRL field where the processor virtualizes it, and
    /// the value beside the VMCB elsewhere.
    pub open(super) spec fn spec_ctrl_view(&self) -> u64 {
        if self.controls.spec_ctrl_virtualized {
            self.page().save.spec_ctrl
        } else {
            self.controls.spec_ctrl
        }
    }

    /// The bits of IA32_SPEC_CTRL that the VP's value may set, as `Block::new` was told: the
    /// controls that the CPUs that run the VP enumerate.
    pub open(super) spec fn spec_ctrl_bits(&self) -> u64 {
        self.controls.spec_ctrl_bits
    }

    /// The VP's SYSCALL MSRs and KernelGsBase, which the VMCB holds for VMLOAD to load and VMSAVE to
    /// save (§15.5.2), as the registers hold them: SFMASK's bits 31:0, the only ones that the
    /// register has and that VMSAVE keeps (hv-hwspec's `svm::state::vmsave_agree`).
    pub open(super) spec fn syscall_view(&self) -> SyscallMsrs {
        let s = self.page().save;
        SyscallMsrs {
            star: s.star,
            lstar: s.lstar,
            cstar: s.cstar,
            fmask: s.sfmask & 0xffff_ffff,
            kernel_gs_base: s.kernel_gs_base,
        }
    }

    /// The guest's paging registers, as the VMCB holds them.
    pub open(super) spec fn spec_paging(&self) -> PagingRegs {
        let s = self.page().save;
        PagingRegs { cr0: s.cr0, cr3: s.cr3, cr4: s.cr4, efer: s.efer }
    }

    /// The block's ASID, with the processor and the generation that it's from.
    pub open(super) spec fn spec_tag(&self) -> Tag {
        self.asid
    }

    /// The guest's paging registers that what the processor caches under the block's ASID suits: the
    /// ones with which the block's last VMRUN entered the guest, and then the ones that the guest left
    /// (`asid::Tag`).
    pub open(super) spec fn spec_suits(&self) -> PagingRegs {
        self.asid.spec_suits()
    }

    /// Since then, hv has changed the guest's paging registers in a way for which it must flush what
    /// the TLB caches of the guest (`asid::spec::must_flush`).
    pub open(super) spec fn flush_due(&self) -> bool {
        must_flush(self.spec_suits(), self.spec_paging())
    }

    /// The block keeps an ASID only while no flush is due: where hv changes the guest's paging
    /// registers so that it must flush, whatever for, the block gives up its ASID with that
    /// (`Block::write`, `Block::put_back`), and its next VMRUN takes a fresh one.
    pub open(super) spec fn asid_suits(&self) -> bool {
        self.flush_due() ==> self.asid_given_up()
    }

    /// The block holds no ASID that a processor's pool takes as valid, since every pool's
    /// generations start at 1 (`Block::give_up_asid`, `asid::Tag::stale`).
    pub open(super) spec fn asid_given_up(&self) -> bool {
        self.asid.spec_generation() == 0
    }

    /// The guest's RIP as the block's last entry loaded it (`Block::note_entry`).
    pub open(super) spec fn entry_rip(&self) -> u64 {
        self.controls.entry_rip
    }

    /// The guest's registers as the block holds them for a processor: the VMCB's, and the general
    /// registers, DR0 to DR3, IA32_SPEC_CTRL, and IA32_DEBUGCTL beside it (`run::regs::held`, T6).
    pub open(super) spec fn state(&self) -> State {
        State {
            vmcb: self.page()@,
            gprs: self.gprs@,
            debug: self.dr@,
            spec_ctrl: self.spec_ctrl_view(),
            debugctl: self.debugctl,
        }
    }

    /// What `exit::route` read of the last exit that it routed, and the route (`exit::Routed`).
    pub open(super) spec fn spec_routed(&self) -> super::exit::Routed {
        self.routed@
    }

    /// The block's last entry kicked its own CPU for an NMI window (`Block::note_entry`).
    pub open(super) spec fn spec_kicked(&self) -> bool {
        self.controls.kicked
    }

    /// The guest's RIP before its last entry advanced it past a software injection's instruction
    /// (`Block::advance_for_injection`).
    pub open(super) spec fn rewind_rip(&self) -> u64 {
        self.controls.rewind_rip
    }

    /// The block steps its guest over an IRET (`Block::start_iret_step`).
    pub open(super) spec fn spec_iret_step(&self) -> bool {
        self.controls.iret_step
    }

    /// Guest register `r`, for a well-formed `r`. RAX, RSP, CR2, DR6, DR7, the other control
    /// registers, RIP, RFLAGS, IA32_EFER, IA32_PAT, the segments, and the descriptor tables are the
    /// VMCB's, but for each segment's attribute bits 11:8 and EFER.SVME, which the block holds, and
    /// SS's DPL, which is the VMCB's CPL. The other general registers, DR0 to DR3, IA32_DEBUGCTL,
    /// and the pending debug exceptions are the block's. The SYSENTER MSRs join the VMCB's low bits
    /// and the block's high ones.
    pub open(super) spec fn reg_view(&self, r: Reg) -> u64 {
        let s = self.page().save;
        match r {
            Reg::Gpr(n) => if n == 0 {
                s.rax
            } else if n == 4 {
                s.rsp
            } else if n < 16 {
                self.gprs[n as int]
            } else {
                0
            },
            Reg::Rip => s.rip,
            Reg::Rflags => s.rflags,
            Reg::Cr0 => s.cr0,
            Reg::Cr2 => s.cr2,
            Reg::Cr3 => s.cr3,
            Reg::Cr4 => s.cr4,
            Reg::Dr(n) => if n < 4 {
                self.dr[n as int]
            } else {
                0
            },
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
            Reg::SysenterCs => cs_joined(self.sysenter_cs_high as u64, s.sysenter_cs),
            Reg::SysenterEsp => joined(self.sysenter_esp_high as u64, s.sysenter_esp),
            Reg::SysenterEip => joined(self.sysenter_eip_high as u64, s.sysenter_eip),
            Reg::Selector(n) => segment(s, n).selector as u64,
            Reg::Base(n) => segment(s, n).base,
            Reg::Limit(n) => segment(s, n).limit as u64,
            Reg::Attributes(n) => segment_attributes(s, n, self.reserved[number(n)] as u64),
            Reg::GdtrBase => s.gdtr.base,
            Reg::GdtrLimit => (s.gdtr.limit & 0xffff) as u64,
            Reg::IdtrBase => s.idtr.base,
            Reg::IdtrLimit => (s.idtr.limit & 0xffff) as u64,
        }
    }
}

/// VMRUN loads register `r` from the VMCB, and #VMEXIT saves it there, whether or not the block
/// sets V_INTR_MASKING, and whether or not the processor virtualizes SPEC_CTRL. #VMEXIT leaves some
/// of the guest's values in the processor (CR2, DR6, and DR7), and the next VMRUN overwrites them.
pub open spec fn vmrun_switches(r: HwReg) -> bool {
    forall|vintr_masking: bool, spec_ctrl: bool| #[trigger] vmrun_loads(vintr_masking, spec_ctrl, r)
}

/// Register `r` is one of CET's: the shadow-stack pointer, a CET MSR, or an XSAVE component that
/// holds some of those. The VMCB holds some of them, and VMRUN and #VMEXIT canonicalize some (APM
/// Vol. 2 §15.5.1), but the APM doesn't say whether they load and save them, so hv-hwspec's model
/// leaves them out (`svm::regs`).
pub open spec fn cet(r: HwReg) -> bool {
    match r {
        HwReg::Ssp => true,
        HwReg::Xstate(i) => i == CET_U || i == CET_S,
        HwReg::Msr(index) => cet_msr(index),
        _ => false,
    }
}

/// VMRUN, #VMEXIT, VMLOAD, and VMSAVE leave register `r` alone, whatever the block and the
/// processor. It's false of CET's registers (`cet`), of which the model says nothing.
pub open spec fn transitions_spare(r: HwReg) -> bool {
    &&& forall|vintr_masking: bool, spec_ctrl: bool|
        !#[trigger] vmrun_loads(vintr_masking, spec_ctrl, r) && !vmexit_overwrites(
            vintr_masking,
            spec_ctrl,
            r,
        )
    &&& !vmload_loads(r) && !cet(r)
}

/// The registers that hv-svm's own code switches around SVM's transitions, where `spec_ctrl` says
/// whether hv switches IA32_SPEC_CTRL: in the trampoline (`hv_intrinsics::svm`'s `svm_enter`), the
/// general registers but RAX and RSP, IA32_DEBUGCTL, and IA32_SPEC_CTRL, but where the processor
/// virtualizes it, and VMRUN switches it; and in `Block::run`, through `run::debug::DebugRegs`, DR0
/// to DR3.
pub open spec fn code_switches(r: HwReg, spec_ctrl: bool) -> bool {
    match r {
        HwReg::Gpr(n) => n < 16 && n != 0 && n != 4,
        HwReg::Dr(n) => n < 4,
        HwReg::Msr(index) => index == IA32_DEBUGCTL || index == IA32_SPEC_CTRL && spec_ctrl,
        _ => false,
    }
}

/// SYSENTER_CS from its bits 31:16, `high`, and the VMCB's field, `low`, whose bits 15:0 the
/// processor holds.
pub open spec fn cs_joined(high: u64, low: u64) -> u64 {
    (high << 16) | (low & 0xffff)
}

/// SYSENTER_ESP or SYSENTER_EIP from its bits 63:32, `high`, and the VMCB's field, `low`, whose
/// bits 31:0 the processor holds.
pub open spec fn joined(high: u64, low: u64) -> u64 {
    (high << 32) | (low & 0xffff_ffff)
}

/// The number of segment register `n`, in the VMCB's order.
pub open spec fn number(n: Name) -> int {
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

/// Segment register `n` of state-save area `s`.
pub open spec fn segment(s: Save, n: Name) -> Segment {
    match n {
        Name::Es => s.es,
        Name::Cs => s.cs,
        Name::Ss => s.ss,
        Name::Ds => s.ds,
        Name::Fs => s.fs,
        Name::Gs => s.gs,
        Name::Ldtr => s.ldtr,
        Name::Tr => s.tr,
    }
}

/// Attributes `a` with DPL (bits 6:5) `cpl`.
pub open spec fn with_dpl(a: u64, cpl: u64) -> u64 {
    (a & !0x60u64) | ((cpl & 3) << 5)
}

/// The attributes in hv-virt's view of segment register `n` of `s`, with bits 11:8 `r`: SS's DPL
/// is the CPL, which the processor reads instead of it (§15.5.1).
pub open spec fn segment_attributes(s: Save, n: Name, r: u64) -> u64 {
    if n == Name::Ss {
        with_dpl(attributes(s.ss.attributes as u64, r), s.cpl as u64)
    } else {
        attributes(segment(s, n).attributes as u64, r)
    }
}

/// Segment register `d` with part `p` set to `v`, the attributes in the VMCB's form.
pub open spec fn with_part(d: Segment, p: Part, v: u64) -> Segment {
    match p {
        Part::Selector => Segment { selector: v as u16, ..d },
        Part::Base => Segment { base: v, ..d },
        Part::Limit => Segment { limit: v as u32, ..d },
        Part::Attributes => Segment { attributes: vmcb_attributes(v) as u16, ..d },
    }
}

/// State-save area `s` without its segment registers.
pub open spec fn without_segments(s: Save) -> Save {
    let z = Segment { selector: 0, attributes: 0, limit: 0, base: 0 };
    Save { es: z, cs: z, ss: z, ds: z, fs: z, gs: z, ldtr: z, tr: z, ..s }
}

/// State-save area `s` with the CPL that SS's attributes `v` give, if part `p` of segment register
/// `n` is SS's attributes, and as it is otherwise.
pub open spec fn with_cpl(s: Save, n: Name, p: Part, v: u64) -> Save {
    if p == Part::Attributes && n == Name::Ss {
        Save { cpl: ((v >> 5) & 3) as u8, ..s }
    } else {
        s
    }
}

/// The register that part `p` of segment register `n` is.
pub open spec fn part_reg(n: Name, p: Part) -> Reg {
    match p {
        Part::Selector => Reg::Selector(n),
        Part::Base => Reg::Base(n),
        Part::Limit => Reg::Limit(n),
        Part::Attributes => Reg::Attributes(n),
    }
}

/// State-save area `s` without the fields that hold registers: what no register's setter changes.
pub open spec fn unheld(s: Save) -> Save {
    let z = Segment { selector: 0, attributes: 0, limit: 0, base: 0 };
    Save {
        es: z,
        cs: z,
        ss: z,
        ds: z,
        fs: z,
        gs: z,
        gdtr: z,
        ldtr: z,
        idtr: z,
        tr: z,
        cpl: 0,
        efer: 0,
        cr4: 0,
        cr3: 0,
        cr0: 0,
        dr7: 0,
        dr6: 0,
        rflags: 0,
        rip: 0,
        rsp: 0,
        rax: 0,
        sysenter_cs: 0,
        sysenter_esp: 0,
        sysenter_eip: 0,
        cr2: 0,
        g_pat: 0,
        ..s
    }
}

/// The fields of state-save area `s` that hold registers are in the forms that the setters write,
/// so that they follow from the view: no segment attribute bit above bit 11, SS's DPL the CPL, no
/// descriptor-table limit bit above bit 15 and no selector or attributes for the descriptor tables,
/// none of the SYSENTER MSRs' bits that the block holds, and EFER.SVME set.
pub open spec fn canonical_save(s: Save) -> bool {
    &&& s.es.attributes <= 0xfff && s.cs.attributes <= 0xfff && s.ss.attributes <= 0xfff
    &&& s.ds.attributes <= 0xfff && s.fs.attributes <= 0xfff && s.gs.attributes <= 0xfff
    &&& s.ldtr.attributes <= 0xfff && s.tr.attributes <= 0xfff
    &&& s.cpl <= 3 && (s.ss.attributes >> 5u16) & 3 == s.cpl as u16
    &&& s.gdtr.selector == 0 && s.gdtr.attributes == 0 && s.gdtr.limit <= 0xffff
    &&& s.idtr.selector == 0 && s.idtr.attributes == 0 && s.idtr.limit <= 0xffff
    &&& s.sysenter_cs <= 0xffff && s.sysenter_esp <= 0xffff_ffff && s.sysenter_eip <= 0xffff_ffff
    &&& s.efer & SVME != 0
}

/// Block `new` is `old` with register `r` set to `v`: `r` reads `v`, the other registers read as
/// before, the VMCB's control area and its state-save fields that hold no register are unchanged,
/// the fields that hold registers stay canonical, the block's ASID still suits the guest
/// (`Block::asid_suits`), and stays unless `r` is a paging register, and the rest of the view is
/// unchanged. Opaque, so that callers frame a register by name rather than by the view's cases.
#[verifier::opaque]
pub open(super) spec fn assigned(old: Block, new: Block, r: Reg, v: u64) -> bool {
    &&& forall|k: Reg| #[trigger]
        new.reg_view(k) == if k == r {
            v
        } else {
            old.reg_view(k)
        }
    &&& new.pa == old.pa
    &&& new.page().control == old.page().control
    &&& new.page().reserved_6e8 == old.page().reserved_6e8
    &&& unheld(new.page().save) == unheld(old.page().save)
    &&& canonical_save(old.page().save) ==> canonical_save(new.page().save)
    &&& old.asid_suits() ==> new.asid_suits()
    &&& !(r is Cr0 || r is Cr3 || r is Cr4 || r is Efer) ==> new.spec_tag() == old.spec_tag()
    &&& new.controls == old.controls
    &&& new.routed == old.routed
}

/// Physical address `a` starts a 4-KByte frame below 2^`width`.
pub open spec fn frame_ok(a: u64, width: u64) -> bool {
    a & 0xfff == 0 && a >> width == 0
}

/// An IOPM whose three frames start at `io_pa` and an MSRPM whose two start at `msr_pa` lie below
/// 2^`width`, and so do the frames right after them, since VMRUN needs each map's last byte below
/// the highest physical address (`ControlBlock::filter_wf`; hv-hwspec's `vmrun::map_ok`).
pub open spec fn maps_ok(io_pa: u64, msr_pa: u64, width: u64) -> bool {
    &&& frame_ok(io_pa, width) && frame_ok((io_pa + 0x2000) as u64, width)
    &&& frame_ok((io_pa + 0x3000) as u64, width)
    &&& frame_ok(msr_pa, width) && frame_ok((msr_pa + 0x1000) as u64, width)
    &&& frame_ok((msr_pa + 0x2000) as u64, width)
}

/// VMCB `v` is in the form that `Block::new` takes, which a frame of zeros is in: the bytes that it
/// doesn't name are 0, and its fields that hold registers are canonical but for EFER.SVME, which
/// `Block::new` sets.
pub open spec fn fresh(v: Vmcb) -> bool {
    reserved_clear(&v) && canonical_save(Save { efer: v.save.efer | SVME, ..v.save })
}

} // verus!
