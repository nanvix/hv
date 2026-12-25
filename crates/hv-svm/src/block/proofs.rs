// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_hwspec::regs::Reg as HwReg;
use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::regs::{vmload_loads, vmrun_loads};
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::{IA32_SPEC_CTRL, backend_switched, backend_untouched, syscall_msr};
use hv_virt::caps::Caps;
use hv_virt::guest::proofs::lemma_regs;
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;

use crate::view::proofs::lemma_attributes;
use crate::view::spec::{attributes, reserved, vmcb_attributes};
use crate::vmcb::Save;

use super::entry::spec::{controls_ok, entered, valid};
use super::spec::*;
use super::{Block, Controls, Part};

verus! {

/// A change of what block `a` keeps beside the VMCB for hv-virt's controls and events, which gives
/// `b`, leaves the view's registers alone.
pub(super) proof fn lemma_controls_keep_regs(a: Block, b: Block)
    requires
        b == (Block { controls: b.controls, ..a }),
    ensures
        b.guest().regs == a.guest().regs,
{
    assert(b.guest().regs =~= a.guest().regs);
}

/// Every register of block `b` fits its width (`Reg::fits`).
pub proof fn lemma_fits(b: Block, r: Reg)
    requires
        r.wf(),
    ensures
        r.fits(b.reg_view(r)),
{
    let s = b.page().save;
    match r {
        Reg::PendingDebug => {
            let d = b.pending_debug;
            assert(((d & 0x1f) as u64) < 0x20) by (bit_vector);
        },
        Reg::SysenterCs => {
            let (h, l) = (b.sysenter_cs_high, s.sysenter_cs);
            assert(((h as u64) << 16) | (l & 0xffff) <= 0xffff_ffff) by (bit_vector);
        },
        Reg::Attributes(n) => {
            let (x, k, c) = (segment(s, n).attributes as u64, b.reserved[number(n)] as u64, s.cpl);
            let a = attributes(x, k);
            assert(a <= 0xffff && (a & !0x60u64) | (((c as u64) & 3) << 5) <= 0xffff)
                by (bit_vector)
                requires
                    a == (x & 0xff) | ((x & 0xf00) << 4) | ((k & 0xf) << 8),
            ;
        },
        Reg::GdtrLimit => {
            let l = s.gdtr.limit;
            assert(((l & 0xffff) as u64) <= 0xffff) by (bit_vector);
        },
        Reg::IdtrLimit => {
            let l = s.idtr.limit;
            assert(((l & 0xffff) as u64) <= 0xffff) by (bit_vector);
        },
        _ => {},
    }
}

/// Writing register `r` (`Block::write`) changes hv-virt's view as `ControlBlock::set_reg` says,
/// and keeps what lies beyond the view: the IRET step, the request for a fresh ASID, and the VP's
/// IA32_SPEC_CTRL, its bits, and where it lives.
pub proof fn lemma_written(old: Block, new: Block, r: Reg, v: u64)
    requires
        r.wf(),
        assigned(old, new, r, v),
    ensures
        new.guest() == old.guest().with_reg(r, v),
        new.placement() == old.placement(),
        old.canonical() ==> new.canonical(),
        forall|c: Caps| #[trigger] new.filter_ok(c) == old.filter_ok(c),
        new.spec_iret_step() == old.spec_iret_step(),
        new.spec_routed() == old.spec_routed(),
        new.asid_flush_requested() == old.asid_flush_requested(),
        new.spec_ctrl_view() == old.spec_ctrl_view(),
        new.spec_ctrl_bits() == old.spec_ctrl_bits(),
        new.virtualizes_spec_ctrl() == old.virtualizes_spec_ctrl(),
        new.efer_bits() == old.efer_bits(),
{
    reveal(assigned);
    lemma_regs(r);
    assert(new.guest().regs =~= old.guest().regs.insert(r, v));
    assert(unheld(new.page().save).spec_ctrl == unheld(old.page().save).spec_ctrl);
}

/// Segment registers' numbers tell them apart.
pub proof fn lemma_number(t: Name, n: Name)
    ensures
        (number(t) == number(n)) == (t == n),
        0 <= number(t) < 8,
{
}

/// State-save areas `a` and `b` hold the same segment registers. A setter of another register
/// frames them with it, rather than with `spec::segment`'s cases.
pub proof fn lemma_same_segments(a: Save, b: Save)
    requires
        a.es == b.es && a.cs == b.cs && a.ss == b.ss && a.ds == b.ds,
        a.fs == b.fs && a.gs == b.gs && a.ldtr == b.ldtr && a.tr == b.tr,
    ensures
        forall|n: Name| #[trigger] segment(b, n) == segment(a, n),
{
}

/// Attributes `v`, written to the VMCB, have no bit above bit 11 there. SS's, written with their
/// DPL as the CPL, read back as `v`, and leave the VMCB's DPL the CPL.
pub proof fn lemma_dpl(v: u64)
    requires
        v <= 0xffff,
    ensures
        vmcb_attributes(v) <= 0xfff,
        with_dpl(v, (v >> 5) & 3) == v,
        ((vmcb_attributes(v) as u16) >> 5u16) & 3 == (((v >> 5) & 3) as u8) as u16,
        ((v >> 5) & 3) as u8 <= 3,
        (((v >> 5) & 3) as u8) as u64 == (v >> 5) & 3,
{
    let a = vmcb_attributes(v);
    assert((v & !0x60u64) | ((((v >> 5) & 3) & 3) << 5) == v) by (bit_vector)
        requires
            v <= 0xffff,
    ;
    assert(a <= 0xfff && ((a as u16) >> 5u16) & 3 == (((v >> 5) & 3) as u8) as u16 && ((v >> 5)
        & 3) as u8 <= 3 && (((v >> 5) & 3) as u8) as u64 == (v >> 5) & 3) by (bit_vector)
        requires
            v <= 0xffff,
            a == (v & 0xff) | ((v >> 4) & 0xf00),
    ;
}

/// Block `new` is `old` with part `p` of segment register `n` set to `v`, as `Block::set_segment`
/// writes it, which is setting register `r` (`assigned`): the VMCB's segment `n` as
/// `set_segment_part` writes it, with SS's CPL, and bits 11:8 of `n`'s attributes beside the VMCB
/// if `p` is the attributes. The other registers keep their values.
pub(super) proof fn lemma_set_segment(old: Block, new: Block, r: Reg, n: Name, p: Part, v: u64)
    requires
        r == part_reg(n, p),
        r.fits(v),
        new.pa == old.pa && new.gprs == old.gprs && new.dr == old.dr,
        new.debugctl == old.debugctl && new.pending_debug == old.pending_debug,
        new.sysenter_cs_high == old.sysenter_cs_high,
        new.sysenter_esp_high == old.sysenter_esp_high,
        new.sysenter_eip_high == old.sysenter_eip_high,
        new.svme == old.svme,
        new.reserved@ == if p == Part::Attributes {
            old.reserved@.update(number(n), reserved(v) as u8)
        } else {
            old.reserved@
        },
        new.page().control == old.page().control,
        new.page().reserved_6e8 == old.page().reserved_6e8,
        new.controls == old.controls,
        new.routed == old.routed,
        without_segments(new.page().save) == without_segments(with_cpl(old.page().save, n, p, v)),
        forall|t: Name|
            t != n ==> #[trigger] segment(new.page().save, t) == segment(old.page().save, t),
        segment(new.page().save, n) == with_part(segment(old.page().save, n), p, v),
    ensures
        assigned(old, new, r, v),
{
    reveal(assigned);
    let (os, ns) = (old.page().save, new.page().save);
    if p == Part::Attributes {
        lemma_attributes(v);
        lemma_dpl(v);
        assert(((v >> 8) & 0xf) <= 0xf) by (bit_vector);
    }
    assert(ns.cpl == with_cpl(os, n, p, v).cpl && ns.rax == os.rax && ns.rsp == os.rsp);
    assert(unheld(ns) == unheld(os));
    // Each segment register by name, which `canonical_save` and SS's attributes read directly.
    assert(n == Name::Es || segment(ns, Name::Es) == segment(os, Name::Es));
    assert(n == Name::Cs || segment(ns, Name::Cs) == segment(os, Name::Cs));
    assert(n == Name::Ss || segment(ns, Name::Ss) == segment(os, Name::Ss));
    assert(n == Name::Ds || segment(ns, Name::Ds) == segment(os, Name::Ds));
    assert(n == Name::Fs || segment(ns, Name::Fs) == segment(os, Name::Fs));
    assert(n == Name::Gs || segment(ns, Name::Gs) == segment(os, Name::Gs));
    assert(n == Name::Ldtr || segment(ns, Name::Ldtr) == segment(os, Name::Ldtr));
    assert(n == Name::Tr || segment(ns, Name::Tr) == segment(os, Name::Tr));
    assert forall|k: Reg| #[trigger]
        new.reg_view(k) == (if k == r {
            v
        } else {
            old.reg_view(k)
        }) by {
        match k {
            Reg::Selector(t) => lemma_number(t, n),
            Reg::Base(t) => lemma_number(t, n),
            Reg::Limit(t) => lemma_number(t, n),
            Reg::Attributes(t) => lemma_number(t, n),
            _ => {},
        }
    }
}

/// Block `b` is block `a` but for where it stands (`Block::place`): every view that hv-virt and
/// the entry checks read but the placement is the same.
pub(super) proof fn lemma_placed(a: Block, b: Block)
    requires
        b == (Block {
            controls: Controls { cpu: b.controls.cpu, launched: b.controls.launched, ..a.controls },
            ..a
        }),
    ensures
        b.guest() == a.guest(),
        b.canonical() == a.canonical(),
        forall|c: Caps| #[trigger] b.filter_ok(c) == a.filter_ok(c),
        forall|c: SvmCaps| #[trigger] entered(c, b) == entered(c, a),
        forall|c: SvmCaps| #[trigger] valid(c, b) == valid(c, a),
        forall|c: SvmCaps| #[trigger] controls_ok(c, b) == controls_ok(c, a),
{
    assert(forall|r: Reg| #[trigger] a.reg_view(r) == b.reg_view(r));
    assert(a.guest().regs =~= b.guest().regs);
}

/// hv-svm switches every register that hv leaves to a backend, and the SYSCALL MSRs and
/// IA32_KERNEL_GS_BASE too, and leaves alone the ones that hv switches around a child's runs
/// (`ControlBlock::lemma_switches`). Its own code switches only registers that SVM's transitions
/// leave alone, so neither undoes what the other does, but for IA32_SPEC_CTRL: where VMRUN loads the
/// guest's, the trampoline loads hv's own (`Block::prepare_switch`).
pub proof fn lemma_switches(r: HwReg, spec_ctrl: bool)
    ensures
        backend_switched(r, spec_ctrl) || syscall_msr(r) ==> vmrun_switches(r) || vmload_loads(r)
            || code_switches(r, spec_ctrl),
        backend_untouched(r) ==> transitions_spare(r) && !code_switches(r, true),
        code_switches(r, spec_ctrl) && r != HwReg::Msr(IA32_SPEC_CTRL) ==> transitions_spare(r),
        transitions_spare(r) ==> !vmrun_switches(r) && !vmload_loads(r),
{
    assert(transitions_spare(r) ==> !vmrun_loads(false, false, r));
}

} // verus!
