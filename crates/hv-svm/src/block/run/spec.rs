// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a VMRUN of a block asks of what hv prepared for it (`Prepared::of`), and so what it finds
//! (T8, `made`), with the controls that hv-intrinsics' model of the machine reads there
//! (`controls`); what a run of a block's guest may leave in its VMCB (`Block::run`), as hv-hwspec's
//! model of SVM's world switches states it (`svm::state`); the forms in which the run path keeps
//! what it left (`Block::settle`); and what the run path puts back of a block (`Block::snapshot`,
//! `Block::put_back`).

use hv_hwspec::bits::bit;
use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::VMEXIT_SHUTDOWN;
use hv_hwspec::svm::intercepts::map_base;
use hv_hwspec::svm::state::{rflags_held, shutdown_frame, switch_frame};
use hv_hwspec::svm::vmcb as model;
use hv_hwspec::svm::vmrun::vmrun_checks_pass;
use hv_intrinsics::hardware::SvmControls;
use hv_intrinsics::svm::Switch;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;

use super::{Prepared, Snapshot};
use crate::asid::Slot;
use crate::block::entry::spec::{at_vmrun, valid};
use crate::block::run_msrs::spec::{debugctl, guest_spec_ctrl};
use crate::block::{Block, DEBUGCTL_BTF, SVME};
use crate::cpu::spec::{moves_spec_ctrl, switch};
use crate::cpu::{Cpu, Vmrun};
use crate::step::spec::vectors;
use crate::view::spec::{normalized, reserved, segment_reg};
use crate::vmcb::{Save, Segment, Vmcb};

verus! {

/// Where EXITINTDATA (170h) starts in the control area's bytes from 0E0h (`reserved_0e0`), which
/// EVENTINJDATA (178h) follows.
pub spec const INT_DATA: int = 0x90;

impl Prepared<'_> {
    /// What a VMRUN of block `b` on processor `cpu`, with the trampoline's switch `s`, asks of what hv
    /// prepared:
    /// - `b` is the block that hv composed the VMRUN from, which passes the entry checks, with RIP
    ///   past a software injection's instruction, and its VMCB is the one that hv composed
    ///   (`at_vmrun`): with the block's intercepts, hv's CR0 and CR4 bits among them, and
    ///   INVLPGB's where this processor has it, and the event that it injects (T3, T8). So the VMRUN
    ///   passes the checks (`proofs::lemma_prepared_passes`);
    /// - `b` itself is in canonical form, so its VMCB names the maps of its own filter
    ///   (`Block::is_canonical`, T3). `taken` can't stand for it there: the two agree in hv-virt's
    ///   view, which leaves out where a filter's maps are;
    /// - the VMCB's ASID and TLB_CONTROL are what this processor's pool gave for this VMRUN, after a
    ///   take of this processor's flush request, as the pool stands now (T4): the ASID stands for the
    ///   VMCB's nested root and the block's VP tag, no flush has retired it, and TLB_CONTROL flushes
    ///   every ASID where the processor owes that;
    /// - the check that came first is this processor's, of that nested root;
    /// - the trampoline's switch `s` is this run's (`switched`, T6), its IA32_DEBUGCTL is one that
    ///   every processor takes, with no bit but BTF, and none while a step is armed, and the block
    ///   has the VP's IA32_SPEC_CTRL where this processor takes it from;
    /// - `b`'s guest intercepts NMIs, and physical interrupts too if the block is a child's
    ///   (`intr_exits`), as VMRUN asks (T5, `Cpu::vmrun_guest`).
    ///
    /// It's opaque, so that the run path hands it on without the composed VMCB's terms.
    #[verifier::opaque]
    pub open(super) spec fn of(self, cpu: Cpu, b: Block, s: Switch) -> bool {
        let (caps, pool) = (cpu.spec_caps(), cpu.spec_asids());
        let (v, invlpgb, step) = (b.page()@, caps.spec_invlpgb(), vectors(self.armed));
        self.permit.given() matches Some(r) && {
            &&& valid(caps@, self.taken)
            &&& b.canonical()
            &&& v == at_vmrun(caps@, self.taken, invlpgb, step, r.asid, r.tlb_control)
            &&& b.guest() == self.taken.guest().with_reg(Reg::Rip, v.save.rip)
            &&& self.permit.cpu() == pool.spec_cpu()
            &&& 1 <= r.asid < pool.spec_next() && r.asid < caps@.nasid
            &&& pool.slot(r.asid) == (Slot {
                root: v.control.nested_cr3,
                vp: b.guest().vp_tag,
                retired: false,
            })
            &&& r.tlb_control == pool.spec_tlb_control()
            &&& r.generation == pool.spec_generation()
            &&& self.permit.check().root() == v.control.nested_cr3
            &&& self.permit.check().cpu() == pool.spec_cpu()
            &&& b.virtualizes_spec_ctrl() == moves_spec_ctrl(caps@)
            &&& s == switched(cpu, b, self.armed)
            &&& s.guest_debugctl & !DEBUGCTL_BTF == 0 && (self.armed ==> !s.debugctl)
            &&& b.guest().intercepts.nmi
            &&& intr_exits(b.placement().child, b.guest().intercepts)
        }
    }
}

/// What the trampoline does around a run of block `b`'s guest on processor `cpu`, with a step over
/// its next instruction if `armed` (T6): what the processor's mitigations ask, for a child's guest if
/// the block is a child's (`cpu::spec::switch`), with the VP's IA32_SPEC_CTRL and IA32_DEBUGCTL,
/// which the block gives (`Block::prepare_switch`). `Processor::enter` keeps the processor's
/// `cpu::Setting`, so these are the mitigations that it had when hv called `enter`. It's opaque,
/// since the run path only hands it on (`Runner::switch_for`, `proofs::lemma_switched`).
#[verifier::opaque]
pub open(crate) spec fn switched(cpu: Cpu, b: Block, armed: bool) -> Switch {
    let s = switch(
        cpu.spec_mitigations().mitigations,
        moves_spec_ctrl(cpu.spec_caps()@),
        b.placement().child,
        b.spec_ctrl_view(),
    );
    Switch {
        guest_spec_ctrl: guest_spec_ctrl(b, s.host_spec_ctrl),
        guest_debugctl: debugctl(b.guest(), armed),
        debugctl: debugctl(b.guest(), armed) != 0,
        ..s
    }
}

/// The controls that VMRUN reads in VMCB `v`, as hv-intrinsics' model of the machine tracks them
/// (`hardware::svm_controls`, which reads them by offset): the ASID and TLB_CONTROL, NP_ENABLE
/// (090h bit 0) and N_CR3, MSR_PROT (00Ch bit 28), the MSRPM's base, the XSETBV intercept (010h
/// bit 13), and the INTR and NMI intercepts (00Ch bits 0 and 1).
pub open spec fn controls(v: model::Vmcb) -> SvmControls {
    SvmControls {
        asid: v.control.guest_asid,
        tlb_control: v.control.tlb_control,
        nested: bit(v.control.nested_control, 0),
        ncr3: v.control.nested_cr3,
        msr_prot: bit(v.control.intercept_misc1 as u64, 28),
        msrpm: map_base(v.control.msrpm_base_pa),
        xsetbv: bit(v.control.intercept_misc2 as u64, 13),
        intr: bit(v.control.intercept_misc1 as u64, 0),
        nmi: bit(v.control.intercept_misc1 as u64, 1),
    }
}

/// Whether a guest with intercepts `x` exits on physical interrupts (SVM's INTR intercept) if its
/// block is a child's (`child`), as VMRUN's premise for a child's guest asks (T5,
/// `Cpu::vmrun_guest`). It's opaque, so that the run path hands it on without splitting on whether
/// the block is a child's: only `Processor::enter`, which makes it, and
/// `proofs::lemma_prepared_controls`, which uses it, reveal it.
#[verifier::opaque]
pub open spec fn intr_exits(child: bool, x: Intercepts) -> bool {
    child ==> x.external_interrupt
}

/// Whether block `b`'s guest intercepts NMIs, and physical interrupts too if the block is a
/// child's (`intr_exits`), as VMRUN asks (T5, `Cpu::vmrun_guest`). It's opaque, so that
/// `Runner::enter_once` hands it to `Runner::prepare_entry` without the terms over the block's
/// guest that made `enter_once`'s query costly: only `proofs::lemma_interrupts_exit`, which makes
/// it, and `prepare_entry`, which uses it, reveal it.
#[verifier::opaque]
pub open spec fn interrupts_exit(b: Block) -> bool {
    &&& b.guest().intercepts.nmi
    &&& intr_exits(b.placement().child, b.guest().intercepts)
}

/// What a run makes of its trampoline switch, from `before` to `after`: it changes nothing but the
/// guest's value of each MSR that the switch takes.
pub open spec fn switch_kept(before: Switch, after: Switch) -> bool {
    &&& after == (Switch {
        guest_spec_ctrl: after.guest_spec_ctrl,
        guest_debugctl: after.guest_debugctl,
        ..before
    })
    &&& !before.spec_ctrl ==> after.guest_spec_ctrl == before.guest_spec_ctrl
    &&& !before.debugctl ==> after.guest_debugctl == before.guest_debugctl
}

/// VMRUN `v` entered block `taken`, with a step's intercepts exactly if `armed`: by the VMRUN's own
/// record, hv composed it from that guest, and its VMCB was the one that hv composes from that block
/// (`Prepared::of`). Only a VMRUN gives such a record (`Block::run_raw`), so hv's code can't make one
/// up.
#[verifier::opaque]
pub open(super) spec fn entered_from(v: Vmrun, taken: Block, armed: bool) -> bool {
    &&& v.guest() == taken.guest()
    &&& exists|caps: SvmCaps, invlpgb: bool, asid: u32, tlb: u8|
        v.given().vmcb == #[trigger] at_vmrun(caps, taken, invlpgb, vectors(armed), asid, tlb)
}

/// A VMRUN as its checks see it (T8): the processor's SVM capabilities, and the VMCB that VMRUN
/// finds.
pub struct Entry {
    pub caps: SvmCaps,
    pub vmcb: model::Vmcb,
}

/// T8's `passes` for hv under SVM: hv-hwspec's checks for VMRUN.
pub open spec fn passes(e: Entry) -> bool {
    vmrun_checks_pass(e.caps, e.vmcb)
}

/// The VMRUN that `Block::run_raw` executes for block `b` on processor `cpu`.
pub open spec fn entry(cpu: Cpu, b: Block) -> Entry {
    Entry { caps: cpu.spec_caps()@, vmcb: b.page()@ }
}

/// T8's `entered` for hv under SVM: the VMRUNs that hv executes, which are `Block::run_raw`'s, as
/// its precondition (`Prepared::of`) describes them.
pub open spec fn made(e: Entry) -> bool {
    exists|p: Prepared<'_>, cpu: Cpu, b: Block, s: Switch| #[trigger]
        p.of(cpu, b, s) && e == entry(cpu, b)
}

/// VMCB `after`, with the state that VMSAVE writes (§15.5.2) as VMCB `before` holds it: FS, GS, TR,
/// LDTR, KernelGsBase, STAR, LSTAR, CSTAR, SFMASK, and the SYSENTER MSRs.
pub open spec fn unsaved(before: model::Vmcb, after: model::Vmcb) -> model::Vmcb {
    let b = before.save;
    model::Vmcb {
        save: model::Save {
            fs: b.fs,
            gs: b.gs,
            tr: b.tr,
            ldtr: b.ldtr,
            kernel_gs_base: b.kernel_gs_base,
            star: b.star,
            lstar: b.lstar,
            cstar: b.cstar,
            sfmask: b.sfmask,
            sysenter_cs: b.sysenter_cs,
            sysenter_esp: b.sysenter_esp,
            sysenter_eip: b.sysenter_eip,
            ..after.save
        },
        ..after
    }
}

/// The bytes of VMCB `after` that it doesn't name are VMCB `before`'s, but EXITINTDATA and
/// EVENTINJDATA (170h to 17Fh, `INT_DATA`), which the APM names (rev. 3.46, Table B-1) without
/// saying what writes them: the run path clears them again after each exit.
pub open spec fn unnamed_kept(before: Vmcb, after: Vmcb) -> bool {
    &&& control_unnamed_kept(before, after)
    &&& after.save.reserved_0a0 == before.save.reserved_0a0
    &&& after.save.reserved_0cc == before.save.reserved_0cc
    &&& after.save.reserved_0d8 == before.save.reserved_0d8
    &&& after.save.reserved_180 == before.save.reserved_180
    &&& after.save.reserved_248 == before.save.reserved_248
    &&& after.save.reserved_298 == before.save.reserved_298
}

/// `unnamed_kept`'s bytes outside the state-save area: the control area's, but EXITINTDATA and
/// EVENTINJDATA, and those after the state-save area.
pub open spec fn control_unnamed_kept(before: Vmcb, after: Vmcb) -> bool {
    &&& after.control.reserved_018 == before.control.reserved_018
    &&& after.control.reserved_05d == before.control.reserved_05d
    &&& after.control.reserved_0c4 == before.control.reserved_0c4
    &&& forall|i: int|
        0 <= i < 0x320 && !(INT_DATA <= i < INT_DATA + 16) ==> after.control.reserved_0e0@[i]
            == before.control.reserved_0e0@[i]
    &&& after.reserved_6e8 == before.reserved_6e8
}

/// Whether VMCB `after` is what a run of the guest of VMCB `before` may leave in it (§15.5.1,
/// §15.5.2, §15.6): what #VMEXIT, or a VMRUN that its checks refuse, may write (hv-hwspec's
/// `switch_frame`), then what the trampoline's VMSAVE writes, the state that VMLOAD and VMSAVE move
/// (`unsaved`), and none of the bytes that the VMCB doesn't name. After a shutdown, the state-save
/// area is undefined, its unnamed bytes included, and so are the interrupt words (§15.14.3,
/// `shutdown_frame`): only the rest of the control area, and the bytes after the state-save area,
/// are kept. The values written are unspecified: the run path checks them after the exit, and puts
/// the block back where they fail, and always after a shutdown.
pub open spec fn run_frame(before: Vmcb, after: Vmcb) -> bool {
    if after.control.exit_code == VMEXIT_SHUTDOWN {
        &&& shutdown_frame(before@, after@)
        &&& control_unnamed_kept(before, after)
    } else {
        &&& switch_frame(before@, unsaved(before@, after@))
        &&& unnamed_kept(before, after)
    }
}

/// Whether snapshot `s` holds what block `b` holds but its VMCB's address and the bytes after the
/// VMCB's state-save area, none of which an entry or a run changes.
pub open(super) spec fn holds(s: Snapshot, b: Block) -> bool {
    &&& s.control == b.page().control
    &&& s.save == b.page().save
    &&& s.gprs == b.gprs
    &&& s.dr == b.dr
    &&& s.debugctl == b.debugctl
    &&& s.pending_debug == b.pending_debug
    &&& s.sysenter_cs_high == b.sysenter_cs_high
    &&& s.sysenter_esp_high == b.sysenter_esp_high
    &&& s.sysenter_eip_high == b.sysenter_eip_high
    &&& s.reserved == b.reserved
    &&& s.svme == b.svme
    &&& s.controls == b.controls
}

/// Block `a` holds the same state as `b`: the same VMCB, at the same address, and the same values
/// beside it. Only the permissions that reach their VMCBs (`proofs::lemma_same`) and their ASIDs
/// (`Block::give_up_asid`) may differ, and `a`'s suits the guest if `b`'s does.
pub open(super) spec fn same(a: Block, b: Block) -> bool {
    &&& alike(a, b)
    &&& a.page().reserved_6e8 == b.page().reserved_6e8
    &&& b.asid_suits() ==> a.asid_suits()
}

/// Blocks `a` and `b` hold the same state but, maybe, the bytes after the VMCB's state-save area,
/// which hv keeps 0 and nothing writes: the same VMCB areas, at the same address, and the same
/// values beside them (`proofs::lemma_alike`).
pub open(super) spec fn alike(a: Block, b: Block) -> bool {
    &&& a.page().control == b.page().control
    &&& a.page().save == b.page().save
    &&& a.pa == b.pa
    &&& a.gprs == b.gprs
    &&& a.dr == b.dr
    &&& a.debugctl == b.debugctl
    &&& a.pending_debug == b.pending_debug
    &&& a.sysenter_cs_high == b.sysenter_cs_high
    &&& a.sysenter_esp_high == b.sysenter_esp_high
    &&& a.sysenter_eip_high == b.sysenter_eip_high
    &&& a.reserved == b.reserved
    &&& a.svme == b.svme
    &&& a.controls == b.controls
}

/// Segment register `n`, `d` as a run left it, in the form that hv keeps it in, for a guest at CPL
/// `cpl`, in virtual-8086 mode if `v86`: its attribute bits that #VMEXIT and VMSAVE don't give back
/// as the processor holds them take hv's forms (`view::spec::normalized`), and ES's, CS's, SS's,
/// and DS's bases keep the bits 31:0 that the processor holds of them (hv-hwspec's
/// `state::base_held`).
pub open spec fn settled_segment(n: Name, d: Segment, cpl: u8, v86: bool) -> Segment {
    Segment {
        attributes: normalized(segment_reg(n), d.attributes, d.limit, cpl, v86),
        base: if n is Es || n is Cs || n is Ss || n is Ds {
            d.base & 0xffff_ffff
        } else {
            d.base
        },
        ..d
    }
}

/// Descriptor-table register `d` as a run left it, in the form that hv keeps it in: no selector
/// or attributes, which the processor doesn't hold, and the limit's bits 15:0.
pub open spec fn settled_table(d: Segment) -> Segment {
    Segment { selector: 0, attributes: 0, limit: d.limit & 0xffff, ..d }
}

/// State-save area `s` as a run left it, in the forms that hv keeps it in (`canonical_save`),
/// which change nothing that the processor holds, and so nothing that VMRUN loads again: the
/// segment registers' (`settled_segment`), for the CPL field's two bits, and the CPL that SS's DPL
/// then gives, which is virtual-8086 mode's 3 there; GDTR's and IDTR's (`settled_table`); the
/// SYSENTER MSRs' bits that the processor holds; EFER with SVME, which no guest can clear; and
/// RFLAGS as `settled_rflags` keeps it, so that the entry checks accept what the run gave back.
pub open spec fn settled(s: Save) -> Save {
    let v86 = bit(s.cr0, 0) && bit(s.rflags, 17) && !bit(s.efer, 10);
    let cpl = s.cpl & 3;
    let ss = settled_segment(Name::Ss, s.ss, cpl, v86);
    Save {
        es: settled_segment(Name::Es, s.es, cpl, v86),
        cs: settled_segment(Name::Cs, s.cs, cpl, v86),
        ss,
        ds: settled_segment(Name::Ds, s.ds, cpl, v86),
        fs: settled_segment(Name::Fs, s.fs, cpl, v86),
        gs: settled_segment(Name::Gs, s.gs, cpl, v86),
        gdtr: settled_table(s.gdtr),
        ldtr: settled_segment(Name::Ldtr, s.ldtr, cpl, v86),
        idtr: settled_table(s.idtr),
        tr: settled_segment(Name::Tr, s.tr, cpl, v86),
        cpl: ((ss.attributes >> 5u16) & 3) as u8,
        efer: s.efer | SVME,
        rflags: settled_rflags(s.rflags, s.cr0, s.efer),
        sysenter_cs: s.sysenter_cs & 0xffff,
        sysenter_esp: s.sysenter_esp & 0xffff_ffff,
        sysenter_eip: s.sysenter_eip & 0xffff_ffff,
        ..s
    }
}

/// Block `b`'s state-save area has the forms that hv keeps it in (`settled`). So the bits there that
/// no register holds are hv's: RFLAGS's fixed ones, and VM where the processor ignores it; the
/// segments' attribute bits that the processor doesn't give back; and bits 63:32 of ES's, CS's,
/// SS's, and DS's bases.
pub open spec fn formed(b: Block) -> bool {
    exists|s: Save| b.page().save == #[trigger] settled(s)
}

/// RFLAGS `x`, with CR0 `cr0` and IA32_EFER `efer`, as the run path keeps it after an exit: its
/// fixed bits' values (`entry::spec::rflags_fixed`), which the processor saves, but which the model
/// leaves unspecified; and VM clear outside protected mode or in long mode, where the processor
/// ignores it (`entry::spec::vm_ok`). The model holds VM as the processor saves it, and doesn't say
/// that the processor never saves it there.
pub open spec fn settled_rflags(x: u64, cr0: u64, efer: u64) -> u64 {
    let f = rflags_held(x) | 2;
    if bit(cr0, 0) && !bit(efer, 10) {
        f
    } else {
        f & !0x2_0000u64
    }
}

/// RFLAGS `y`, as the run path keeps it (`settled_rflags`), is what the processor holds in it where
/// the VMCB's state-save area is `s` (hv-hwspec's `rflags_held`), but for VM where the processor
/// ignores it, outside protected mode or in long mode.
pub open spec fn rflags_kept(s: Save, y: u64) -> bool {
    &&& rflags_held(y) & !0x2_0000u64 == rflags_held(s.rflags) & !0x2_0000u64
    &&& bit(s.cr0, 0) && !bit(s.efer, 10) ==> rflags_held(y) == rflags_held(s.rflags)
}

/// Guest `g` has what guest `h` has of the view that only hv's block holds, and no register of the
/// processor: the pending debug exceptions, EFER.SVME, the SYSENTER MSRs' upper bits, and the
/// segments' attribute bits 11:8.
pub open spec fn beside_kept(h: Guest, g: Guest) -> bool {
    &&& g.reg(Reg::PendingDebug) == h.reg(Reg::PendingDebug)
    &&& g.reg(Reg::Efer) & SVME == h.reg(Reg::Efer) & SVME
    &&& g.reg(Reg::SysenterCs) >> 16 == h.reg(Reg::SysenterCs) >> 16
    &&& g.reg(Reg::SysenterEsp) >> 32 == h.reg(Reg::SysenterEsp) >> 32
    &&& g.reg(Reg::SysenterEip) >> 32 == h.reg(Reg::SysenterEip) >> 32
    &&& forall|n: Name| #[trigger]
        reserved(g.reg(Reg::Attributes(n))) == reserved(h.reg(Reg::Attributes(n)))
}

/// Guest `g` still has what block `b` holds, after a run, of what hv-svm itself changes around a
/// run, which is RIP, RFLAGS (`rflags_kept`), and DR6, and of what only the block has
/// (`beside_kept`).
pub open spec fn adjusted_kept(b: Block, g: Guest) -> bool {
    let h = b.guest();
    &&& g.reg(Reg::Rip) == h.reg(Reg::Rip) && g.reg(Reg::Dr6) == h.reg(Reg::Dr6)
    &&& rflags_kept(b.page().save, g.reg(Reg::Rflags))
    &&& beside_kept(h, g)
}

/// The bits of CR0 and CR4 that hv owns in guest `taken`, from before an entry, are in guest `g`,
/// after its run, as `taken` held them, as hv-virt's `ran` asks: the guest can't change them
/// without an exit.
pub open spec fn owned_kept(g: Guest, taken: Guest) -> bool {
    &&& g.reg(Reg::Cr0) & taken.cr0_owned.mask == taken.reg(Reg::Cr0) & taken.cr0_owned.mask
    &&& g.reg(Reg::Cr4) & taken.cr4_owned.mask == taken.reg(Reg::Cr4) & taken.cr4_owned.mask
}

} // verus!
