// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What two blocks that hold the same state share (`spec::same`): every view that hv-virt, the
//! entry checks, and the events and exit layers read, so that a block put back (`Block::put_back`)
//! reads as it did when its snapshot was taken; what a run keeps of a block (`lemma_run_kept`), and
//! the forms in which the run path keeps what it left (`spec::settled`); and what makes a VMRUN
//! prepared (`Prepared::of`), which then passes VMRUN's checks (T8).

use hv_hwspec::bits::bit;
use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::save_defined;
use hv_hwspec::svm::state::{compared, rflags_held};
use hv_hwspec::svm::vmrun::vmrun_checks_pass;
use hv_intrinsics::svm::Switch;
use hv_spec::theorems::t8_vm_entry_validity;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::guest::proofs::lemma_regs;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;

use super::Prepared;
use super::regs::proofs::lemma_advanced;
use super::regs::{adjusts, ran_on_own};
use super::spec::{
    Entry, adjusted_kept, alike, beside_kept, controls, entered_from, entry, interrupts_exit,
    intr_exits, made, passes, run_frame, same, settled, settled_rflags, settled_segment, switched,
};
use crate::asid::proofs::{lemma_must_flush, lemma_tlb_control};
use crate::asid::spec::must_flush;
use crate::asid::{Assigned, Slot};
use crate::block::entry::proofs::{lemma_apic_unvirtualized_at_vmrun, lemma_composed_checks};
use crate::block::entry::spec::{
    apic_unvirtualized, at_vmrun, composed, controls_ok, entered, rflags_fixed, valid, vm_ok,
};
use crate::block::events::spec::window_intercepts;
use crate::block::spec::{canonical_save, joined, number, segment, with_dpl};
use crate::block::{Block, DEBUGCTL_BTF, SVME};
use crate::cpu::spec::moves_spec_ctrl;
use crate::cpu::{Cpu, Vmrun};
use crate::intercepts::spec::flag;
use crate::intercepts::{HLT, INTR, NMI, PAUSE, RDPMC, SMI};
use crate::step::spec::vectors;
use crate::view::spec::{attributes, cr_intercepts, form, normalized, reserved, segment_reg};
use crate::vmcb::spec::zero;
use crate::vmcb::{Control, Save, Vmcb};

verus! {

/// What a run keeps of block `a`, which holds `b` after it (`Block::run`): only the VMCB changed,
/// within `run_frame`, the general registers and DR0 to DR3 beside it, and which paging registers
/// its ASID suits, now the ones that the guest left. #VMEXIT keeps the TSC offset, nCR3, the maps'
/// addresses, and the other controls that `exited` reads, after a shutdown too (`switch_frame`,
/// `shutdown_frame`).
pub(super) proof fn lemma_run_kept(a: Block, b: Block)
    requires
        b == (Block { perm: b.perm, gprs: b.gprs, dr: b.dr, asid: b.asid, ..a }),
        run_frame(a.page(), b.page()),
        save_defined(b.page().control.exit_code) ==> b.asid_suits(),
    ensures
        b.guest() == (Guest {
            regs: b.guest().regs,
            syscall: b.guest().syscall,
            spec_ctrl: b.guest().spec_ctrl,
            ..a.guest()
        }),
        b.guest().reg(Reg::DebugCtl) == a.guest().reg(Reg::DebugCtl),
        beside_kept(a.guest(), b.guest()),
        b.placement() == a.placement(),
        forall|c: Caps| #[trigger] b.filter_ok(c) == a.filter_ok(c),
        a.canonical() && save_defined(b.page().control.exit_code) ==> b.exited(),
{
    lemma_reg(b, Reg::DebugCtl);
    lemma_reg(a, Reg::DebugCtl);
    lemma_beside_kept(a, b);
    let (x, y) = (a.page()@, b.page()@);
    assert(y.control.tsc_offset == x.control.tsc_offset);
    assert(y.control.nested_cr3 == x.control.nested_cr3);
    assert(y.control.iopm_base_pa == x.control.iopm_base_pa);
    assert(y.control.msrpm_base_pa == x.control.msrpm_base_pa);
    assert(y.control.nested_control == x.control.nested_control);
    assert(y.control.virtualization_extensions == x.control.virtualization_extensions);
    assert(y.control.vmcb_clean == x.control.vmcb_clean);
}

/// Block `b`, which differs from block `a` only in its VMCB, its general registers, DR0 to DR3, and
/// its ASID, has what `a` has of the view beside these (`spec::beside_kept`).
proof fn lemma_beside_kept(a: Block, b: Block)
    requires
        b == (Block { perm: b.perm, gprs: b.gprs, dr: b.dr, asid: b.asid, ..a }),
    ensures
        beside_kept(a.guest(), b.guest()),
{
    let (s, t) = (a.page().save, b.page().save);
    lemma_reg(a, Reg::PendingDebug);
    lemma_reg(b, Reg::PendingDebug);
    lemma_reg(a, Reg::Efer);
    lemma_reg(b, Reg::Efer);
    let (x, y, k) = (
        s.efer,
        t.efer,
        if a.svme {
            SVME
        } else {
            0
        },
    );
    assert(((x & !0x1000u64) | k) & 0x1000 == ((y & !0x1000u64) | k) & 0x1000) by (bit_vector);
    lemma_reg(a, Reg::SysenterCs);
    lemma_reg(b, Reg::SysenterCs);
    let (h, x, y) = (a.sysenter_cs_high as u64, s.sysenter_cs, t.sysenter_cs);
    assert(((h << 16) | (x & 0xffff)) >> 16 == ((h << 16) | (y & 0xffff)) >> 16) by (bit_vector);
    lemma_reg(a, Reg::SysenterEsp);
    lemma_reg(b, Reg::SysenterEsp);
    lemma_joined_high(a.sysenter_esp_high as u64, s.sysenter_esp, t.sysenter_esp);
    lemma_reg(a, Reg::SysenterEip);
    lemma_reg(b, Reg::SysenterEip);
    lemma_joined_high(a.sysenter_eip_high as u64, s.sysenter_eip, t.sysenter_eip);
    assert forall|n: Name| #[trigger]
        reserved(b.guest().reg(Reg::Attributes(n))) == reserved(
            a.guest().reg(Reg::Attributes(n)),
        ) by {
        lemma_reg(a, Reg::Attributes(n));
        lemma_reg(b, Reg::Attributes(n));
        let r = a.reserved[number(n)] as u64;
        lemma_reserved(segment(s, n).attributes as u64, r, s.cpl as u64);
        lemma_reserved(segment(t, n).attributes as u64, r, t.cpl as u64);
    }
}

/// The upper bits of SYSENTER_ESP or SYSENTER_EIP in the view don't depend on the VMCB's field.
proof fn lemma_joined_high(h: u64, x: u64, y: u64)
    ensures
        joined(h, x) >> 32 == joined(h, y) >> 32,
{
    assert(((h << 32) | (x & 0xffff_ffff)) >> 32 == ((h << 32) | (y & 0xffff_ffff)) >> 32)
        by (bit_vector);
}

/// Bits 11:8 of a segment's attributes in the view are the block's, `r`, whatever the VMCB has of
/// them, `v`, and whatever SS's DPL is, `cpl`.
proof fn lemma_reserved(v: u64, r: u64, cpl: u64)
    ensures
        reserved(attributes(v, r)) == r & 0xf,
        reserved(with_dpl(attributes(v, r), cpl)) == r & 0xf,
{
    let a = attributes(v, r);
    assert((((v & 0xff) | ((v & 0xf00) << 4) | ((r & 0xf) << 8)) >> 8) & 0xf == r & 0xf)
        by (bit_vector);
    assert((((a & !0x60u64) | ((cpl & 3) << 5)) >> 8) & 0xf == (a >> 8) & 0xf) by (bit_vector);
}

/// The VMRUN of a block `b` that hv prepared as `p` says, which left `a` and whose record is `v`
/// (`Block::run`), entered the block that hv composed it from, with the step's intercepts that `p`
/// has, and `a` holds the control area that the VMRUN's exit left.
pub proof fn lemma_entered_from(p: Prepared<'_>, cpu: Cpu, b: Block, s: Switch, a: Block, v: Vmrun)
    requires
        p.of(cpu, b, s),
        v.guest() == p.taken.guest(),
        ran_on_own(cpu.on(), b, a, v),
    ensures
        entered_from(v, p.taken, p.armed),
        v.taken().vmcb.control == a.page()@.control,
{
    reveal(Prepared::of);
    reveal(ran_on_own);
    reveal(entered_from);
    let (caps, r) = (cpu.spec_caps(), p.permit.given()->0);
    assert(v.given().vmcb == at_vmrun(
        caps@,
        p.taken,
        caps.spec_invlpgb(),
        vectors(p.armed),
        r.asid,
        r.tlb_control,
    ));
}

/// The trampoline's switch for a run (`switched`) stays the same where the block changes neither whose
/// it is nor the VP's IA32_SPEC_CTRL and IA32_DEBUGCTL, as hv's last steps before the VMRUN don't
/// (`Block::advance_for_injection`, `Block::note_entry`).
pub proof fn lemma_switched(cpu: Cpu, taken: Block, b: Block, armed: bool)
    requires
        b.placement() == taken.placement(),
        b.spec_ctrl_view() == taken.spec_ctrl_view(),
        b.virtualizes_spec_ctrl() == taken.virtualizes_spec_ctrl(),
        b.guest().reg(Reg::DebugCtl) == taken.guest().reg(Reg::DebugCtl),
    ensures
        switched(cpu, b, armed) == switched(cpu, taken, armed),
{
    reveal(switched);
}

/// A block whose guest intercepts NMIs, and physical interrupts too if the block is a child's, is
/// one whose interrupts exit as VMRUN asks (`spec::interrupts_exit`).
pub proof fn lemma_interrupts_exit(b: Block)
    requires
        b.guest().intercepts.nmi,
        intr_exits(b.placement().child, b.guest().intercepts),
    ensures
        interrupts_exit(b),
{
    reveal(interrupts_exit);
}

/// A VMRUN of block `b` on processor `cpu` is prepared (`Prepared::of`) with `r`, which the
/// processor's pool gave for it, once hv composed it from `before`, which left `p.taken`
/// (`Block::compose`), filled the trampoline's switch `s` (`Block::prepare_switch`), and wrote the
/// RIP and the next RIP that it enters with, which left `b` (`Block::advance_for_injection`). RIP is
/// the only register of the guest that this changes.
pub proof fn lemma_prepared(
    p: Prepared<'_>,
    cpu: Cpu,
    r: Assigned,
    before: Block,
    b: Block,
    s: Switch,
)
    requires
        valid(cpu.spec_caps()@, p.taken),
        b.canonical(),
        entered(cpu.spec_caps()@, p.taken) == entered(cpu.spec_caps()@, before),
        p.taken.page()@ == composed(
            cpu.spec_caps()@,
            before,
            cpu.spec_caps().spec_invlpgb(),
            vectors(p.armed),
            r.asid,
            r.tlb_control,
        ),
        b.page() == (Vmcb {
            save: Save { rip: entered(cpu.spec_caps()@, p.taken).save.rip, ..p.taken.page().save },
            control: Control {
                next_rip: entered(cpu.spec_caps()@, p.taken).control.next_rip,
                ..p.taken.page().control
            },
            ..p.taken.page()
        }),
        b.guest() == p.taken.guest().with_reg(
            Reg::Rip,
            entered(cpu.spec_caps()@, p.taken).save.rip,
        ),
        p.permit.given() == Some(r),
        p.permit.cpu() == cpu.spec_asids().spec_cpu(),
        p.permit.check().root() == p.taken.guest().nested_root,
        p.permit.check().cpu() == cpu.spec_asids().spec_cpu(),
        1 <= r.asid < cpu.spec_asids().spec_next() && r.asid < cpu.spec_caps()@.nasid,
        cpu.spec_asids().slot(r.asid) == (Slot {
            root: p.taken.guest().nested_root,
            vp: p.taken.guest().vp_tag,
            retired: false,
        }),
        r.tlb_control == cpu.spec_asids().spec_tlb_control(),
        r.generation == cpu.spec_asids().spec_generation(),
        b.virtualizes_spec_ctrl() == moves_spec_ctrl(cpu.spec_caps()@),
        s == switched(cpu, b, p.armed),
        s.guest_debugctl & !DEBUGCTL_BTF == 0 && (p.armed ==> !s.debugctl),
        b.guest().intercepts.nmi,
        intr_exits(b.placement().child, b.guest().intercepts),
    ensures
        p.of(cpu, b, s),
        adjusts(p.taken.guest(), b.guest()),
{
    reveal(Prepared::of);
    lemma_advanced(p.taken.guest(), entered(cpu.spec_caps()@, p.taken).save.rip);
}

/// T8 at the VMRUN: each that hv prepared (`Prepared::of`), as all of `Block::run_raw`'s are,
/// passes VMRUN's checks as hv-hwspec models them, on the VMCB that it finds, and leaves every APIC
/// feature off.
pub proof fn lemma_prepared_passes(p: Prepared<'_>, cpu: Cpu, b: Block, s: Switch)
    requires
        p.of(cpu, b, s),
    ensures
        vmrun_checks_pass(cpu.spec_caps()@, b.page()@),
        apic_unvirtualized(b.page()@),
{
    reveal(Prepared::of);
    let (caps, r) = (cpu.spec_caps(), p.permit.given()->0);
    let (i, step) = (caps.spec_invlpgb(), vectors(p.armed));
    lemma_tlb_control(cpu.spec_asids());
    lemma_composed_checks(caps@, p.taken, i, step, r.asid, r.tlb_control);
    lemma_apic_unvirtualized_at_vmrun(caps@, p.taken, i, step, r.asid, r.tlb_control);
}

/// The controls of a VMRUN that hv prepared (`Prepared::of`), as hv-intrinsics' model of the
/// machine reads them in the VMCB (`spec::controls`), turn nested paging on, since the block is
/// canonical, and have the ASID that the processor's pool gave, which isn't 0. They set MSR_PROT,
/// as every VMCB does (`intercepts::ALWAYS3`), and the NMI intercept, and the INTR one too if the
/// block is a child's, since what hv prepared has the block intercept NMIs and those physical
/// interrupts (`intercepts::spec::vectors`): what `Cpu::vmrun_guest` asks of them.
pub proof fn lemma_prepared_controls(p: Prepared<'_>, cpu: Cpu, b: Block, s: Switch)
    requires
        p.of(cpu, b, s),
    ensures
        controls(b.page()@).nested,
        controls(b.page()@).asid != 0,
        controls(b.page()@).msr_prot,
        controls(b.page()@).nmi,
        b.placement().child ==> controls(b.page()@).intr,
{
    reveal(Prepared::of);
    reveal(intr_exits);
    assert(1u64 & (1u64 << 0u64) != 0) by (bit_vector);
    let (t, g) = (p.taken, p.taken.guest());
    let x = g.intercepts;
    let m = b.page()@.control.intercept_misc1;
    let (i, n) = (flag(x.external_interrupt, INTR), flag(x.nmi, NMI));
    let (instructions, owned, windows, smi, stepped) = (
        flag(x.rdpmc, RDPMC) | flag(x.pause, PAUSE) | flag(x.hlt, HLT),
        cr_intercepts(g.cr0_owned, g.cr4_owned, g.reg(Reg::Cr0), g.reg(Reg::Cr4)).1,
        window_intercepts(g, t.spec_iret_step()).0,
        flag(t.placement().child, SMI),
        vectors(p.armed).1,
    );
    assert(INTR == 1u32 && NMI == 2u32) by (compute_only);
    assert(m == ((((0x9c44_0008 | (i | n) | instructions) | owned) | windows) | smi) | stepped);
    assert((m as u64) & (1u64 << 28u64) != 0 && (i == 1 ==> (m as u64) & (1u64 << 0u64) != 0) && (n
        == 2 ==> (m as u64) & (1u64 << 1u64) != 0)) by (bit_vector)
        requires
            m == ((((0x9c44_0008 | (i | n) | instructions) | owned) | windows) | smi) | stepped,
    ;
}

/// T8, VM-entry validity, for hv under SVM (`hv_spec::theorems::t8_vm_entry_validity`), as hv-vmx's
/// `run::proofs::lemma_t8` is for its VM entries: every VMRUN that hv executes passes hv-hwspec's
/// checks for VMRUN, with those checks as `passes` (`spec::passes`) and `Block::run_raw`'s VMRUNs as
/// `entered` (`spec::made`), as its precondition describes them (`Prepared::of`).
///
/// hv executes VMRUN only in `run_raw`: hv-intrinsics' wrapper for it is unsafe, and `run_raw` alone
/// calls it, as the trust report checks, but for the guest of the SVM guest test (`test-svm`).
/// Every block reaches the processor through `run_raw`, so this covers the root's and the
/// children's alike, whoever builds them, and every VMRUN that a run makes again by itself. That a
/// block passes the entry checks as a run starts is `Processor::enter`'s precondition: hv-vp proves
/// it of a child's, and the root's run loop, trusted glue, checks its own. The rest of T8 rests on
/// hv-hwspec's model of the checks being sound in one direction (provisionally approved), and on
/// the trusted wrappers and trampoline in docs/TRUSTED.md. hv-spec's own part of T8 is that
/// DispatchVp enters a VP only when hv can enter its state (`hv_spec::hypercall::vp::state_valid`).
pub proof fn lemma_t8()
    ensures
        t8_vm_entry_validity(|e: Entry| made(e), |e: Entry| passes(e)),
{
    assert forall|e: Entry| made(e) implies passes(e) by {
        let (p, cpu, b, s) = choose|p: Prepared<'_>, cpu: Cpu, b: Block, s: Switch| #[trigger]
            p.of(cpu, b, s) && e == entry(cpu, b);
        lemma_prepared_passes(p, cpu, b, s);
    }
}

/// Blocks that hold the same state (`spec::same`) read the same in every view: hv-virt's view and
/// placement, the form of the VMCB's fields, the filter, the entry checks, and what the events and
/// exit layers record.
pub proof fn lemma_same(a: Block, b: Block)
    requires
        same(a, b),
    ensures
        a.page() == b.page(),
        a.guest() == b.guest(),
        a.placement() == b.placement(),
        b.canonical() ==> a.canonical(),
        forall|c: Caps| #[trigger] a.filter_ok(c) == b.filter_ok(c),
        forall|caps: SvmCaps| #[trigger] entered(caps, a) == entered(caps, b),
        forall|caps: SvmCaps| #[trigger] valid(caps, a) == valid(caps, b),
        forall|caps: SvmCaps| #[trigger] controls_ok(caps, a) == controls_ok(caps, b),
        a.entry_rip() == b.entry_rip(),
        a.spec_kicked() == b.spec_kicked(),
        a.rewind_rip() == b.rewind_rip(),
        a.spec_iret_step() == b.spec_iret_step(),
        a.spec_ctrl_view() == b.spec_ctrl_view(),
        a.spec_ctrl_bits() == b.spec_ctrl_bits(),
        a.virtualizes_spec_ctrl() == b.virtualizes_spec_ctrl(),
{
    lemma_alike(a, b);
}

/// Blocks that are alike and agree on the bytes after the VMCB's state-save area are the same.
pub proof fn lemma_same_of(a: Block, b: Block)
    requires
        alike(a, b),
        a.page().reserved_6e8 == b.page().reserved_6e8,
        b.asid_suits() ==> a.asid_suits(),
    ensures
        same(a, b),
{
}

/// Blocks that hold the same state but, maybe, the bytes after the VMCB's state-save area
/// (`spec::alike`) read the same in every view but the canonical form, which asks those bytes to
/// be 0, and the block's ASID to suit the guest: one of them for which both hold is canonical where
/// the other is.
pub proof fn lemma_alike(a: Block, b: Block)
    requires
        alike(a, b),
    ensures
        a.page()@ == b.page()@,
        a.guest() == b.guest(),
        a.placement() == b.placement(),
        b.canonical() && zero(a.page().reserved_6e8@) && a.asid_suits() ==> a.canonical(),
        forall|c: Caps| #[trigger] a.filter_ok(c) == b.filter_ok(c),
        forall|caps: SvmCaps| #[trigger] entered(caps, a) == entered(caps, b),
        forall|caps: SvmCaps| #[trigger] valid(caps, a) == valid(caps, b),
        forall|caps: SvmCaps| #[trigger] controls_ok(caps, a) == controls_ok(caps, b),
        a.entry_rip() == b.entry_rip(),
        a.spec_kicked() == b.spec_kicked(),
        a.rewind_rip() == b.rewind_rip(),
        a.spec_iret_step() == b.spec_iret_step(),
        a.spec_ctrl_view() == b.spec_ctrl_view(),
        a.spec_ctrl_bits() == b.spec_ctrl_bits(),
        a.virtualizes_spec_ctrl() == b.virtualizes_spec_ctrl(),
{
    assert(forall|r: Reg| #[trigger] a.reg_view(r) == b.reg_view(r));
    assert(a.guest().regs =~= b.guest().regs);
}

/// What the run path makes of a state-save area that a run left (`spec::settled`) is in the
/// forms that hv keeps it in (`block::spec::canonical_save`).
pub proof fn lemma_settled(s: Save)
    ensures
        canonical_save(settled(s)),
{
    let v86 = bit(s.cr0, 0) && bit(s.rflags, 17) && !bit(s.efer, 10);
    let cpl = s.cpl & 3;
    lemma_normalized(Name::Es, s.es.attributes, s.es.limit, cpl, v86);
    lemma_normalized(Name::Cs, s.cs.attributes, s.cs.limit, cpl, v86);
    lemma_normalized(Name::Ss, s.ss.attributes, s.ss.limit, cpl, v86);
    lemma_normalized(Name::Ds, s.ds.attributes, s.ds.limit, cpl, v86);
    lemma_normalized(Name::Fs, s.fs.attributes, s.fs.limit, cpl, v86);
    lemma_normalized(Name::Gs, s.gs.attributes, s.gs.limit, cpl, v86);
    lemma_normalized(Name::Ldtr, s.ldtr.attributes, s.ldtr.limit, cpl, v86);
    lemma_normalized(Name::Tr, s.tr.attributes, s.tr.limit, cpl, v86);
    let a = settled_segment(Name::Ss, s.ss, cpl, v86).attributes;
    let (g, i) = (s.gdtr.limit, s.idtr.limit);
    let (cs, esp, eip, efer) = (s.sysenter_cs, s.sysenter_esp, s.sysenter_eip, s.efer);
    assert((a >> 5u16) & 3 <= 3) by (bit_vector);
    assert(g & 0xffff <= 0xffff && i & 0xffff <= 0xffff) by (bit_vector);
    assert(cs & 0xffff <= 0xffff && esp & 0xffff_ffff <= 0xffff_ffff && eip & 0xffff_ffff
        <= 0xffff_ffff) by (bit_vector);
    assert((efer | 0x1000) & 0x1000 != 0) by (bit_vector);
}

/// The RFLAGS that the run path settles on (`spec::settled_rflags`), with CR0 `cr0` and IA32_EFER
/// `efer`, has its fixed bits' values (`rflags_fixed`), and VM only where it selects
/// virtual-8086 mode (`vm_ok`). Every other bit is as the processor holds it, and VM too in
/// protected mode outside long mode (`spec::rflags_kept`).
pub proof fn lemma_settled_rflags(x: u64, cr0: u64, efer: u64)
    ensures
        rflags_fixed(settled_rflags(x, cr0, efer)),
        vm_ok(settled_rflags(x, cr0, efer), cr0, efer),
        rflags_held(settled_rflags(x, cr0, efer)) & !0x2_0000u64 == rflags_held(x) & !0x2_0000u64,
        bit(cr0, 0) && !bit(efer, 10) ==> rflags_held(settled_rflags(x, cr0, efer)) == rflags_held(
            x,
        ),
{
    let f = (x & 0x3f_7fd5u64) | 2;
    assert((f & 0x3f_7fd5u64) | 2 == f) by (bit_vector)
        requires
            f == (x & 0x3f_7fd5u64) | 2,
    ;
    let g = f & !0x2_0000u64;
    assert((g & 0x3f_7fd5u64) | 2 == g && g & (1u64 << 17u64) == 0) by (bit_vector)
        requires
            g == ((x & 0x3f_7fd5u64) | 2) & !0x2_0000u64,
    ;
    assert(((x & 0x3f_7fd5u64) | 2) & 0x3f_7fd5u64 == x & 0x3f_7fd5u64) by (bit_vector);
    assert((((x & 0x3f_7fd5u64) | 2) & !0x2_0000u64) & 0x3f_7fd5u64 & !0x2_0000u64 == x
        & 0x3f_7fd5u64 & !0x2_0000u64) by (bit_vector);
}

/// Settling the state-save area that a run left in block `b` (`Block::settle`), which gives `a`,
/// keeps what hv-svm changes itself around a run (`spec::adjusted_kept`), of which `regs::settles`
/// doesn't speak.
pub(super) proof fn lemma_settled_adjusted(b: Block, a: Block)
    requires
        a.page().save == settled(b.page().save),
        a == (Block { perm: a.perm, ..b }),
    ensures
        adjusted_kept(b, a.guest()),
{
    let s = b.page().save;
    lemma_settled_rflags(s.rflags, s.cr0, s.efer);
    lemma_reg(a, Reg::Rip);
    lemma_reg(b, Reg::Rip);
    lemma_reg(a, Reg::Dr6);
    lemma_reg(b, Reg::Dr6);
    lemma_reg(a, Reg::Rflags);
    lemma_beside_kept(b, a);
}

/// Settling the state-save area that a run left in block `b` (`Block::settle`), which gives `a`, leaves
/// the block an ASID that suits the guest: of its paging registers, that only sets EFER.SVME, for
/// which hv needn't flush.
pub(super) proof fn lemma_settled_suits(b: Block, a: Block)
    requires
        a.page().save == settled(b.page().save),
        a.asid == b.asid,
    ensures
        b.asid_suits() ==> a.asid_suits(),
{
    let (p, q) = (b.spec_paging(), a.spec_paging());
    let (x, y, e) = (p.cr0, p.cr4, p.efer);
    assert(!must_flush(p, q)) by {
        reveal(must_flush);
        assert((x ^ x) & 0xe001_0000 == 0 && (y ^ y) & 0xb0 == 0) by (bit_vector);
        assert((e ^ (e | 0x1000)) & (0x800u64 | 0x400 | 0x100) == 0) by (bit_vector);
    }
    lemma_must_flush(a.asid.spec_suits(), p, q);
}

/// The CPL that the run path settles on (`spec::settled`) is the CPL field's two bits, or
/// virtual-8086 mode's 3, never SS's DPL as the processor holds it: AMD's SYSRET sets the CPL to 3
/// and leaves SS's attributes as they were, so the processor can hold DPL 0 at CPL 3, and SS's DPL
/// is among the bits that the backend gives its form (`state::compared`).
pub proof fn lemma_settled_cpl(s: Save)
    ensures
        settled(s).cpl == if bit(s.cr0, 0) && bit(s.rflags, 17) && !bit(s.efer, 10) {
            3u8
        } else {
            s.cpl & 3
        },
{
    let v86 = bit(s.cr0, 0) && bit(s.rflags, 17) && !bit(s.efer, 10);
    let (x, a, limit) = (s.cpl, s.ss.attributes, s.ss.limit);
    let c = x & 3;
    assert(x & 3 <= 3 && (x & 3) & 3 == x & 3) by (bit_vector);
    let c16 = c as u16;
    let sr = segment_reg(Name::Ss);
    let (m, f) = (compared(sr, a), form(sr, a, limit, c, v86));
    let n = normalized(sr, a, limit, c, v86);
    let d = c16 << 5u16;
    let g: u16 = if limit > 0xf_ffff {
        0x800
    } else {
        0
    };
    assert(m == 0x80 || m == 0x48e);
    if v86 {
        assert(f == 0xf3);
        assert((n >> 5u16) & 3 == 3) by (bit_vector)
            requires
                m == 0x80 || m == 0x48e,
                f == 0xf3,
                n == (a & m) | (f & !m),
        ;
    } else {
        assert(f == d || f == 0x11 | d | g);
        assert((n >> 5u16) & 3 == c16) by (bit_vector)
            requires
                m == 0x80 || m == 0x48e,
                c16 <= 3,
                d == c16 << 5u16,
                g == 0 || g == 0x800,
                f == d || f == 0x11 | d | g,
                n == (a & m) | (f & !m),
        ;
    }
}

/// Attributes that the run path gives segment register `n` (`view::spec::normalized`) fit the
/// VMCB's 12 bits.
proof fn lemma_normalized(n: Name, a: u16, limit: u32, cpl: u8, v86: bool)
    ensures
        normalized(segment_reg(n), a, limit, cpl, v86) <= 0xfff,
{
    let s = segment_reg(n);
    let (m, f) = (compared(s, a), form(s, a, limit, cpl, v86));
    let c = (cpl & 3) as u16;
    assert(cpl & 3 <= 3) by (bit_vector);
    let d = c << 5u16;
    let g: u16 = if limit > 0xf_ffff {
        0x800
    } else {
        0
    };
    assert(d & !0x60u16 == 0) by (bit_vector)
        requires
            c <= 3,
            d == c << 5u16,
    ;
    assert(m == 0x602 || m == 0x18 || m == 0x80 || m == 0x682 || m == 0x48e || m == 0x9f || m
        == 0x98 || m == 0x4ee);
    assert(f == 0xf3 || f == d || f == 0 || f == 0x99 | d | g || f == 0x11 | d | g || f == g || f
        == 0x83 | g || f == 0x11 | g);
    assert(m & !0xfffu16 == 0) by (bit_vector)
        requires
            m == 0x602 || m == 0x18 || m == 0x80 || m == 0x682 || m == 0x48e || m == 0x9f || m
                == 0x98 || m == 0x4ee,
    ;
    assert(f & !0xfffu16 == 0) by (bit_vector)
        requires
            d & !0x60u16 == 0,
            g == 0 || g == 0x800,
            f == 0xf3 || f == d || f == 0 || f == 0x99 | d | g || f == 0x11 | d | g || f == g || f
                == 0x83 | g || f == 0x11 | g,
    ;
    assert((a & m) | (f & !m) <= 0xfff) by (bit_vector)
        requires
            m & !0xfffu16 == 0,
            f & !0xfffu16 == 0,
    ;
}

/// Bits `m` of `a` and `b` agree exactly where their difference has none of them.
pub proof fn lemma_owned(a: u64, b: u64, m: u64)
    ensures
        ((a ^ b) & m == 0) == (a & m == b & m),
{
    assert(((a ^ b) & m == 0) == (a & m == b & m)) by (bit_vector);
}

/// Register `r`, well formed, of block `b`'s view is the one that `reg_view` reads.
pub proof fn lemma_reg(b: Block, r: Reg)
    requires
        r.wf(),
    ensures
        b.guest().reg(r) == b.reg_view(r),
{
    lemma_regs(r);
}

} // verus!
