// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! That a block's view gives each register as the block holds it (`lemma_view`); that a VMRUN's
//! guest finds the registers that its block holds, and that the block then holds what the guest left
//! (`lemma_ran_on_own`), from hv-hwspec's model of SVM's world switches; that settling the state
//! that a run left keeps what the processor held there (`lemma_settles`); that hv-svm's own steps
//! between two VMRUNs change only what `adjusts` and `followed` say; and what all this adds up to
//! over the VMRUNs of one `enter` (`lemma_ran`, `lemma_after`).

use hv_hwspec::bits::bit;
use hv_hwspec::svm::regs::{vmrun_loads, vmrun_segment};
use hv_hwspec::svm::state::{observed, segment_loaded, vmrun_cpl};
use hv_virt::guest::spec::GuestState;
use hv_virt::held::keeps;

use super::*;
use crate::asid::spec::{must_flush, paging};
use crate::block::entry::spec::{holds, save_of, segment_holds};
use crate::block::events::spec::debug_taken;
use crate::block::exit::Route;
use crate::block::exit::spec::{
    cut, ended as step_ended, exited, goes_back, insn_back, noted, page_fault, reported, stepped,
    taken_back,
};
use crate::block::run::Prepared;
use crate::block::run::proofs::{lemma_reg, lemma_settled_cpl};
use crate::block::run::spec::{adjusted_kept, settled, switch_kept, switched};
use crate::block::spec::{segment, segment_attributes, vmrun_switches, with_dpl};
use crate::cpu::Cpu;
use crate::filter::proofs::lookup::lemma_msr_exits;
use crate::intercepts::proofs::exits::lemma_vmrun;
use crate::step::Armed;
use crate::step::spec::{disarmed, finished, outcome, stepping};
use crate::view::spec::{attributes, form, normalized};

verus! {

/// The registers that this module speaks of, by name.
pub proof fn lemma_covered(spec_ctrl: bool, r: HwReg)
    ensures
        covered(spec_ctrl, r) == match r {
            HwReg::Gpr(n) => n < 16,
            HwReg::Cr0 | HwReg::Cr0CacheControl | HwReg::Cr2 | HwReg::Cr3 | HwReg::Cr4 => true,
            HwReg::Dr(n) => n < 4,
            HwReg::Dr7 | HwReg::Segment(_) | HwReg::Gdtr | HwReg::Idtr => true,
            HwReg::Msr(index) => {
                ||| index == IA32_EFER || index == IA32_PAT
                ||| index == IA32_FS_BASE || index == IA32_GS_BASE || index == KERNEL_GS_BASE
                ||| index == STAR || index == LSTAR || index == CSTAR || index == SFMASK
                ||| index == IA32_SYSENTER_CS || index == IA32_SYSENTER_ESP
                ||| index == IA32_SYSENTER_EIP || index == IA32_SPEC_CTRL && spec_ctrl
            },
            _ => false,
        },
{
    assert(vmrun_switches(r) ==> vmrun_loads(false, false, r));
}

/// Attributes `a` and `b` of segment register `s` that agree on the bits that `compared` gives for
/// `a`, or on all that the processor observes, have the same of the bits that `compared` gives.
proof fn lemma_compared(s: SegmentReg, a: u16, b: u16)
    requires
        a & compared(s, a) == b & compared(s, a) || a & observed(s) == b & observed(s),
    ensures
        b & compared(s, b) == a & compared(s, a),
{
    assert(a & 0x682 == b & 0x682 ==> a & 0x602 == b & 0x602) by (bit_vector);
    assert(a & 0x98 == b & 0x98 ==> a & 0x18 == b & 0x18) by (bit_vector);
    assert(a & 0x48e == b & 0x48e ==> a & 0x80 == b & 0x80) by (bit_vector);
    assert(a & 0x9f == b & 0x9f ==> a & 0x80 == b & 0x80) by (bit_vector);
    assert(a & 0x4ee == b & 0x4ee ==> a & 0x80 == b & 0x80) by (bit_vector);
}

/// The attributes of segment register `s` in the VMCB, `a`, and the ones that hv-virt's view of it
/// gives back in the VMCB's form, with bits 11:8 `k` beside the VMCB and, for SS, the CPL `cpl` as
/// its DPL, agree on the bits that the processor gives back.
proof fn lemma_view_attributes(s: SegmentReg, a: u16, k: u64, cpl: u8)
    ensures
        ({
            let v = attributes(a as u64, k);
            let v = if s is Ss {
                with_dpl(v, cpl as u64)
            } else {
                v
            };
            let w = vmcb_attributes(v) as u16;
            &&& w & compared(s, w) == a & compared(s, a)
            &&& s is Ss ==> ((v >> 5) & 3) as u8 == cpl & 3
        }),
{
    let v = attributes(a as u64, k);
    let w = vmcb_attributes(v) as u16;
    assert(w == a & 0xfff) by (bit_vector)
        requires
            v == ((a as u64) & 0xff) | (((a as u64) & 0xf00) << 4) | ((k & 0xf) << 8),
            w == ((v & 0xff) | ((v >> 4) & 0xf00)) as u16,
    ;
    assert(a & 0x602 == (a & 0xfff) & 0x602 && a & 0x18 == (a & 0xfff) & 0x18 && a & 0x80 == (a
        & 0xfff) & 0x80 && a & 0x9f == (a & 0xfff) & 0x9f && a & 0x4ee == (a & 0xfff) & 0x4ee)
        by (bit_vector);
    if s is Ss {
        let d = with_dpl(v, cpl as u64);
        let x = vmcb_attributes(d) as u16;
        assert(x & 0x48e == a & 0x48e && x & 0x80 == a & 0x80 && ((d >> 5) & 3) as u8 == cpl & 3)
            by (bit_vector)
            requires
                v == ((a as u64) & 0xff) | (((a as u64) & 0xf00) << 4) | ((k & 0xf) << 8),
                d == (v & !0x60u64) | (((cpl as u64) & 3) << 5),
                x == ((d & 0xff) | ((d >> 4) & 0xf00)) as u16,
        ;
        lemma_compared(s, a, x);
    } else {
        lemma_compared(s, a, w);
    }
}

/// `lemma_view` for segment register `s`.
proof fn lemma_view_segment(b: Block, s: SegmentReg)
    requires
        s is Ss ==> cpl_in(b.page()@.save) == b.page()@.save.cpl & 3,
    ensures
        held(b.state(), HwReg::Segment(s)) == due(b.guest(), HwReg::Segment(s)),
{
    let v = b.page().save;
    let n = name_of(s);
    lemma_reg(b, Reg::Selector(n));
    lemma_reg(b, Reg::Base(n));
    lemma_reg(b, Reg::Limit(n));
    lemma_reg(b, Reg::Attributes(n));
    let k = b.reserved[crate::block::spec::number(n)] as u64;
    lemma_view_attributes(s, segment(v, n).attributes, k, v.cpl);
}

/// `lemma_view` for GDTR and IDTR.
proof fn lemma_view_tables(b: Block)
    ensures
        held(b.state(), HwReg::Gdtr) == due(b.guest(), HwReg::Gdtr),
        held(b.state(), HwReg::Idtr) == due(b.guest(), HwReg::Idtr),
{
    lemma_reg(b, Reg::GdtrBase);
    lemma_reg(b, Reg::GdtrLimit);
    lemma_reg(b, Reg::IdtrBase);
    lemma_reg(b, Reg::IdtrLimit);
    let (x, y) = (b.page().save.gdtr.limit, b.page().save.idtr.limit);
    assert(((x & 0xffff) as u64) & 0xffff == (x as u64) & 0xffff) by (bit_vector);
    assert(((y & 0xffff) as u64) & 0xffff == (y as u64) & 0xffff) by (bit_vector);
}

/// `lemma_view` for MSR `index`.
proof fn lemma_view_msr(b: Block, index: u32)
    ensures
        held(b.state(), HwReg::Msr(index)) == due(b.guest(), HwReg::Msr(index)),
{
    let v = b.page().save;
    lemma_reg(b, Reg::Efer);
    lemma_reg(b, Reg::Pat);
    lemma_reg(b, Reg::Base(Name::Fs));
    lemma_reg(b, Reg::Base(Name::Gs));
    lemma_reg(b, Reg::SysenterCs);
    lemma_reg(b, Reg::SysenterEsp);
    lemma_reg(b, Reg::SysenterEip);
    let (e, own) = (
        v.efer,
        if b.svme {
            SVME
        } else {
            0
        },
    );
    assert(((e & !0x1000u64) | own) & !0x1000u64 == e & !0x1000u64) by (bit_vector)
        requires
            own == 0 || own == 0x1000,
    ;
    let (h, l) = (b.sysenter_cs_high as u64, v.sysenter_cs);
    assert(((h << 16) | (l & 0xffff)) & 0xffff == l & 0xffff) by (bit_vector);
    let (h, l) = (b.sysenter_esp_high as u64, v.sysenter_esp);
    assert(((h << 32) | (l & 0xffff_ffff)) & 0xffff_ffff == l & 0xffff_ffff) by (bit_vector);
    let (h, l) = (b.sysenter_eip_high as u64, v.sysenter_eip);
    assert(((h << 32) | (l & 0xffff_ffff)) & 0xffff_ffff == l & 0xffff_ffff) by (bit_vector);
}

/// Guest states `x` and `y` with the same EFER.LMA, and with the same bits that the processor gives
/// back of CS's attributes, are in the same mode.
proof fn lemma_mode(x: model::Save, y: model::Save)
    requires
        x.efer & 0x400 == y.efer & 0x400,
        x.cs.attributes & 0x602 == y.cs.attributes & 0x602,
    ensures
        mode(x) == mode(y),
{
    let (e, f, a, b) = (x.efer, y.efer, x.cs.attributes, y.cs.attributes);
    assert((e & (1u64 << 10u64) != 0) == (f & (1u64 << 10u64) != 0)) by (bit_vector)
        requires
            e & 0x400 == f & 0x400,
    ;
    assert(((a as u64) & (1u64 << 9u64) != 0) == ((b as u64) & (1u64 << 9u64) != 0)) by (bit_vector)
        requires
            a & 0x602 == b & 0x602,
    ;
}

/// A block's view has the mode that its VMCB gives the guest.
proof fn lemma_view_mode(b: Block)
    ensures
        b.guest().mode() == mode(b.page()@.save),
{
    let v = b.page().save;
    lemma_reg(b, Reg::Efer);
    lemma_reg(b, Reg::Attributes(Name::Cs));
    let (e, own) = (
        v.efer,
        if b.svme {
            SVME
        } else {
            0
        },
    );
    assert((((e & !0x1000u64) | own) & 0x400 != 0) == (e & (1u64 << 10u64) != 0)) by (bit_vector)
        requires
            own == 0 || own == 0x1000,
    ;
    let (a, k) = (v.cs.attributes, b.reserved[crate::block::spec::number(Name::Cs)] as u64);
    let w = attributes(a as u64, k);
    assert((w & 0x2000 != 0) == ((a as u64) & (1u64 << 9u64) != 0)) by (bit_vector)
        requires
            w == ((a as u64) & 0xff) | (((a as u64) & 0xf00) << 4) | ((k & 0xf) << 8),
    ;
}

/// A block's view gives register `r` as the block holds it: what's due to its guest (`due`) is what
/// a processor that holds the block's state holds in it (`held`), once the VMCB's CPL is the one
/// that the guest runs at (`cpl_in`).
proof fn lemma_view(b: Block, r: HwReg)
    requires
        covered(true, r),
        r == HwReg::Segment(SegmentReg::Ss) ==> cpl_in(b.page()@.save) == b.page()@.save.cpl & 3,
    ensures
        held(b.state(), r) == due(b.guest(), r),
{
    lemma_covered(true, r);
    match r {
        HwReg::Gpr(n) => {
            lemma_reg(b, Reg::Gpr(n));
            lemma_view_mode(b);
        },
        HwReg::Cr0 | HwReg::Cr0CacheControl => lemma_reg(b, Reg::Cr0),
        HwReg::Cr2 => lemma_reg(b, Reg::Cr2),
        HwReg::Cr3 => lemma_reg(b, Reg::Cr3),
        HwReg::Cr4 => lemma_reg(b, Reg::Cr4),
        HwReg::Dr(n) => lemma_reg(b, Reg::Dr(n)),
        HwReg::Dr7 => lemma_reg(b, Reg::Dr7),
        HwReg::Segment(s) => lemma_view_segment(b, s),
        HwReg::Gdtr | HwReg::Idtr => lemma_view_tables(b),
        HwReg::Msr(index) => lemma_view_msr(b, index),
        _ => {},
    }
}

/// CR0 and RFLAGS values that agree on the bits that the registers hold agree on PE and on VM.
proof fn lemma_mode_bits(x: u64, y: u64)
    ensures
        cr0_held(x) == cr0_held(y) ==> bit(x, 0) == bit(y, 0),
        rflags_held(x) == rflags_held(y) ==> bit(x, 17) == bit(y, 17),
{
    assert(x & 0xe005_002f == y & 0xe005_002f ==> (x & (1u64 << 0u64) != 0) == (y & (1u64 << 0u64)
        != 0)) by (bit_vector);
    assert(x & 0x3f_7fd5 == y & 0x3f_7fd5 ==> (x & (1u64 << 17u64) != 0) == (y & (1u64 << 17u64)
        != 0)) by (bit_vector);
}

/// Block `b`, which passes the entry checks, has in its VMCB the CPL that VMRUN gives its guest
/// (`cpl_in`): the one that its view has, as SS's DPL.
proof fn lemma_cpl(b: Block)
    requires
        save_of(b.guest().state()).cpl == vmrun_cpl(save_of(b.guest().state())),
    ensures
        cpl_in(b.page()@.save) == b.page()@.save.cpl & 3,
        vmrun_cpl(b.page()@.save) & 3 == b.page()@.save.cpl & 3,
{
    let v = b.page().save;
    let s = b.guest().state();
    lemma_reg(b, Reg::Attributes(Name::Ss));
    lemma_reg(b, Reg::Cr0);
    lemma_reg(b, Reg::Rflags);
    lemma_reg(b, Reg::Efer);
    lemma_view_attributes(SegmentReg::Ss, v.ss.attributes, b.reserved[2] as u64, v.cpl);
    let (e, own) = (
        v.efer,
        if b.svme {
            SVME
        } else {
            0
        },
    );
    assert((((e & !0x1000u64) | own) | 0x1000) & (1u64 << 10u64) == e & (1u64 << 10u64))
        by (bit_vector)
        requires
            own == 0 || own == 0x1000,
    ;
    assert(save_of(s).cpl == v.cpl & 3);
    assert(3u8 & 3 == 3 && 0u8 & 3 == 0) by (bit_vector);
    let c = v.cpl;
    assert((c & 3) & 3 == c & 3) by (bit_vector);
}

/// VMRUN gives the guest the CPL that the VMCB of `v` has for it (`cpl_in`), if that's the one that
/// `vmrun_cpl` gives.
proof fn lemma_cpl_loaded(v: model::Save, x: model::Save)
    requires
        cr0_held(x.cr0) == cr0_held(v.cr0),
        rflags_held(x.rflags) == rflags_held(v.rflags),
        x.efer == v.efer,
        x.cpl == vmrun_cpl(v),
        cpl_in(v) == v.cpl & 3,
        vmrun_cpl(v) & 3 == v.cpl & 3,
    ensures
        cpl_in(x) == cpl_in(v),
{
    lemma_mode_bits(v.cr0, x.cr0);
    lemma_mode_bits(v.rflags, x.rflags);
}

/// Segment register `s` holds what the VMCB had for it, `v`, once VMRUN or VMLOAD has loaded it as
/// `g`, if its base is one that they load.
proof fn lemma_segment_loaded(
    caps: SvmCaps,
    s: SegmentReg,
    v: model::Segment,
    g: model::Segment,
    cpl: u8,
)
    requires
        segment_loaded(caps, s, v, g),
        vmrun_segment(s) || canonical(caps, v.base),
    ensures
        segment_held(s, g, cpl) == segment_held(s, v, cpl),
        !vmrun_segment(s) ==> g.base == v.base,
{
    lemma_compared(s, v.attributes, g.attributes);
}

/// The bases of FS, GS, LDTR, TR, GDTR, and IDTR are canonical in a view that the entry checks
/// accept, `s`.
proof fn lemma_view_bases(caps: SvmCaps, s: GuestState, n: Name)
    requires
        holds(caps, s),
    ensures
        n == Name::Es || n == Name::Cs || n == Name::Ss || n == Name::Ds || canonical(
            caps,
            (s.reg)(Reg::Base(n)),
        ),
        canonical(caps, (s.reg)(Reg::GdtrBase)) && canonical(caps, (s.reg)(Reg::IdtrBase)),
{
    assert(segment_holds(caps, s, n));
}

/// And so they are in block `b`, which passes the entry checks.
proof fn lemma_bases(caps: SvmCaps, b: Block, s: SegmentReg)
    requires
        holds(caps, b.guest().state()),
    ensures
        vmrun_segment(s) || canonical(caps, segment_in(b.page()@.save, s).base),
        canonical(caps, b.page()@.save.gdtr.base) && canonical(caps, b.page()@.save.idtr.base),
{
    hide(holds);
    lemma_view_bases(caps, b.guest().state(), name_of(s));
    lemma_reg(b, Reg::Base(name_of(s)));
    lemma_reg(b, Reg::GdtrBase);
    lemma_reg(b, Reg::IdtrBase);
}

/// The guest of a VMRUN with switch `s` finds in register `r` what its block holds (`found`), and
/// so what's due to it by the block's view, once hv handed over the block's IA32_SPEC_CTRL.
proof fn lemma_found(caps: SvmCaps, b: Block, s: Switch, g: State, r: HwReg)
    requires
        covered(s.spec_ctrl, r),
        loadable(caps, b.guest(), r),
        found(caps, b.page()@, b.gprs@, b.dr@, s, g),
        passed(caps, b.page()@, b.gprs@, b.dr@, s).spec_ctrl == b.spec_ctrl_view(),
        holds(caps, b.guest().state()),
    ensures
        held(g, r) == due(b.guest(), r),
{
    reveal(found);
    lemma_covered(s.spec_ctrl, r);
    lemma_covered(true, r);
    lemma_cpl(b);
    lemma_view(b, r);
    let (v, x) = (b.page()@.save, g.vmcb.save);
    let s = match r {
        HwReg::Segment(s) => s,
        HwReg::Msr(index) => if index == IA32_FS_BASE {
            SegmentReg::Fs
        } else {
            SegmentReg::Gs
        },
        _ => SegmentReg::Es,
    };
    lemma_bases(caps, b, s);
    lemma_compared(SegmentReg::Cs, v.cs.attributes, x.cs.attributes);
    lemma_mode(v, x);
    if r is Segment || r is Msr {
        lemma_cpl_loaded(v, x);
        lemma_segment_loaded(caps, s, segment_in(v, s), segment_in(x, s), cpl_in(v));
    }
}

/// hv gets back in register `r` what the guest of a VMRUN with switch `s` left there (`left`).
proof fn lemma_left(caps: SvmCaps, before: model::Vmcb, a: Block, s: Switch, g: State, r: HwReg)
    requires
        covered(s.spec_ctrl, r),
        save_defined(a.page()@.control.exit_code),
        left(caps, before, a.page()@, a.gprs@, a.dr@, s, g),
    ensures
        held(g, r) == held(passed(caps, a.page()@, a.gprs@, a.dr@, s), r),
{
    reveal(left);
    lemma_covered(s.spec_ctrl, r);
    let (v, x) = (a.page()@.save, g.vmcb.save);
    assert(unsaved(before, a.page()@).control == a.page()@.control);
    lemma_mode_bits(v.cr0, x.cr0);
    lemma_mode_bits(v.rflags, x.rflags);
    lemma_mode(v, x);
    if let HwReg::Segment(n) = r {
        lemma_compared(n, segment_in(v, n).attributes, segment_in(x, n).attributes);
    }
}

/// Block `a`, which holds what the guest of VMRUN `v` left (`ran_on_own`), holds its paging registers
/// as the guest left them, but for bits that no flush depends on.
pub(in crate::block) proof fn lemma_left_paging(on: On, b: Block, a: Block, v: Vmrun)
    requires
        ran_on_own(on, b, a, v),
        save_defined(v.code()),
    ensures
        !must_flush(paging(v.left().vmcb.save), a.spec_paging()),
{
    reveal(ran_on_own);
    reveal(must_flush);
    let efer = HwReg::Msr(IA32_EFER);
    lemma_covered(on.spec_ctrl, HwReg::Cr0);
    lemma_covered(on.spec_ctrl, HwReg::Cr0CacheControl);
    lemma_covered(on.spec_ctrl, HwReg::Cr3);
    lemma_covered(on.spec_ctrl, HwReg::Cr4);
    lemma_covered(on.spec_ctrl, efer);
    let (s, t) = (v.left(), v.taken());
    assert(held(s, HwReg::Cr0) == held(t, HwReg::Cr0));
    assert(held(s, HwReg::Cr0CacheControl) == held(t, HwReg::Cr0CacheControl));
    assert(held(s, HwReg::Cr3) == held(t, HwReg::Cr3));
    assert(held(s, HwReg::Cr4) == held(t, HwReg::Cr4));
    assert(held(s, efer) == held(t, efer));
    let (x, y) = (s.vmcb.save, t.vmcb.save);
    let (c, d, r) = (x.cr0, y.cr0, x.cr4);
    assert((c ^ d) & 0xe001_0000 == 0 && (c & (1u64 << 31u64) != 0) == (d & (1u64 << 31u64) != 0))
        by (bit_vector)
        requires
            c & 0xe005_002f & !0x6000_0000u64 == d & 0xe005_002f & !0x6000_0000u64,
            c & 0xe005_002f & 0x6000_0000 == d & 0xe005_002f & 0x6000_0000,
    ;
    assert((r ^ r) & 0xb0 == 0) by (bit_vector);
    let (e, f) = (x.efer, y.efer);
    assert((e ^ f) & (0x800u64 | 0x400 | 0x100) == 0) by (bit_vector)
        requires
            e & !0x1000u64 == f & !0x1000u64,
    ;
}

/// What a VMRUN of block `b` finds where hv prepared it (`Prepared::of`): the block's view passes the
/// checks on the guest's state, so that VMRUN and VMLOAD load it as it is; and with the trampoline's
/// switch `s`, hv hands over the block's own IA32_SPEC_CTRL. It's apart from `lemma_ran_on_own`, so
/// that that one's query doesn't carry the composed VMCB's terms.
proof fn lemma_prepared_state(p: Prepared<'_>, cpu: Cpu, b: Block, s: Switch)
    requires
        p.of(cpu, b, s),
    ensures
        holds(cpu.spec_caps()@, b.guest().state()),
        s.spec_ctrl == cpu.on().spec_ctrl,
        passed(cpu.spec_caps()@, b.page()@, b.gprs@, b.dr@, s).spec_ctrl == b.spec_ctrl_view(),
        b.virtualizes_spec_ctrl() == moves_spec_ctrl(cpu.spec_caps()@),
{
    reveal(Prepared::of);
    reveal(switched);
    let (g, h) = (b.guest().state(), p.taken.guest().state());
    assert forall|n: Name| #[trigger] segment_holds(cpu.spec_caps()@, g, n) by {
        assert(segment_holds(cpu.spec_caps()@, h, n));
    }
    assert(save_of(g).cpl == save_of(h).cpl && vmrun_cpl(save_of(g)) == vmrun_cpl(save_of(h)));
}

/// The guest of VMRUN `v` ran on its own registers (`ran_on_own`): `run_raw`'s contract says what it
/// found and left, by hv-hwspec's model (`found`, `left`), and block `b`, as hv composed it for the
/// VMRUN (`Prepared::of`), passes the entry checks, so that VMRUN and VMLOAD load it as it is. The
/// trampoline's switch was `s` before the run, and is `t` after it.
pub(in crate::block) proof fn lemma_ran_on_own(
    p: Prepared<'_>,
    cpu: Cpu,
    b: Block,
    a: Block,
    s: Switch,
    t: Switch,
    v: Vmrun,
)
    requires
        p.of(cpu, b, s),
        a.controls == b.controls,
        switch_kept(s, t),
        v.code() == a.page()@.control.exit_code,
        v.code() != VMEXIT_INVALID ==> found(
            cpu.spec_caps()@,
            b.page()@,
            b.gprs@,
            b.dr@,
            s,
            v.found(),
        ),
        save_defined(v.code()) ==> left(
            cpu.spec_caps()@,
            b.page()@,
            a.page()@,
            a.gprs@,
            a.dr@,
            t,
            v.left(),
        ),
        v.given() == passed(cpu.spec_caps()@, b.page()@, b.gprs@, b.dr@, s),
        v.taken() == passed(cpu.spec_caps()@, a.page()@, a.gprs@, a.dr@, t),
    ensures
        ran_on_own(cpu.on(), b, a, v),
        v.taken() == handed(a, t),
{
    reveal(ran_on_own);
    lemma_prepared_state(p, cpu, b, s);
    let (on, caps) = (cpu.on(), cpu.spec_caps()@);
    if v.code() != VMEXIT_INVALID {
        assert forall|r: HwReg|
            covered(on.spec_ctrl, r) && loadable(caps, b.guest(), r) implies #[trigger] held(
            v.found(),
            r,
        ) == due(b.guest(), r) by {
            lemma_found(caps, b, s, v.found(), r);
        }
    }
    if save_defined(v.code()) {
        assert forall|r: HwReg| covered(on.spec_ctrl, r) implies #[trigger] held(v.left(), r)
            == held(v.taken(), r) by {
            lemma_left(caps, b.page()@, a, t, v.left(), r);
        }
    }
    lemma_in_vmcb(caps, b, a, s, t, v);
}

/// And of IA32_DEBUGCTL (`ran_debugctl`): hv prepared the trampoline's switch for it
/// (`Prepared::of`), from which the trampoline loads the MSR, and in which it saves it again.
pub(in crate::block) proof fn lemma_ran_debugctl(
    p: Prepared<'_>,
    cpu: Cpu,
    b: Block,
    a: Block,
    s: Switch,
    t: Switch,
    v: Vmrun,
)
    requires
        p.of(cpu, b, s),
        switch_kept(s, t),
        v.code() != VMEXIT_INVALID ==> found(
            cpu.spec_caps()@,
            b.page()@,
            b.gprs@,
            b.dr@,
            s,
            v.found(),
        ),
        save_defined(v.code()) ==> left(
            cpu.spec_caps()@,
            b.page()@,
            a.page()@,
            a.gprs@,
            a.dr@,
            t,
            v.left(),
        ),
    ensures
        ran_debugctl(b, p.armed, s, t, v),
{
    reveal(Prepared::of);
    reveal(switched);
    reveal(found);
    reveal(left);
}

/// In RIP, RFLAGS, and DR6, a VMRUN's guest finds what the VMCB holds (`found`), which then holds
/// what the guest left there (`left`).
proof fn lemma_in_vmcb(caps: SvmCaps, b: Block, a: Block, s: Switch, t: Switch, v: Vmrun)
    requires
        v.code() == a.page()@.control.exit_code,
        v.code() != VMEXIT_INVALID ==> found(caps, b.page()@, b.gprs@, b.dr@, s, v.found()),
        save_defined(v.code()) ==> left(caps, b.page()@, a.page()@, a.gprs@, a.dr@, t, v.left()),
    ensures
        v.code() != VMEXIT_INVALID ==> forall|r: HwReg|
            in_vmcb(r) ==> #[trigger] held(v.found(), r) == held(b.state(), r),
        save_defined(v.code()) ==> forall|r: HwReg|
            in_vmcb(r) && (r is Rip ==> rip_defined(v.code())) ==> #[trigger] held(v.left(), r)
                == held(a.state(), r),
{
    reveal(found);
    reveal(left);
    assert(unsaved(b.page()@, a.page()@).control == a.page()@.control);
}

/// What hv keeps of the state-save area that a run left (`Block::settle`) is due to the guest as the
/// run left it: `settled` changes nothing that the processor holds.
pub(in crate::block) proof fn lemma_settles(b: Block, a: Block)
    requires
        a.page().save == settled(b.page().save),
        a == (Block { perm: a.perm, ..b }),
    ensures
        settles(b.state(), a.guest()),
{
    reveal(settles);
    let (s, t) = (b.page().save, a.page().save);
    lemma_settled_cpl(s);
    let (rflags, efer) = (s.rflags, s.efer);
    assert(((((rflags & 0x3f_7fd5) | 2) & (1u64 << 17u64) != 0) == (rflags & (1u64 << 17u64) != 0))
        && ((((rflags & 0x3f_7fd5) | 2) & !0x2_0000u64) & (1u64 << 17u64) == 0) && (((efer | 0x1000)
        & (1u64 << 10u64) != 0) == (efer & (1u64 << 10u64) != 0)) && (efer | 0x1000) & !0x1000u64
        == efer & !0x1000u64) by (bit_vector);
    assert(3u8 & 3 == 3) by (bit_vector);
    let c = s.cpl;
    assert((c & 3) & 3 == c & 3) by (bit_vector);
    assert(cpl_in(a.page()@.save) == t.cpl & 3 && cpl_in(b.page()@.save) == t.cpl);
    assert((efer | 0x1000) & 0x400 == efer & 0x400) by (bit_vector);
    let v86 = bit(s.cr0, 0) && bit(s.rflags, 17) && !bit(s.efer, 10);
    let (x, f) = (
        s.cs.attributes,
        form(SegmentReg::Cs, s.cs.attributes, s.cs.limit, s.cpl & 3, v86),
    );
    assert(((x & 0x602) | (f & !0x602u16)) & 0x602 == x & 0x602) by (bit_vector);
    lemma_mode(b.page()@.save, a.page()@.save);
    assert forall|n: u8| n < 16 implies a.guest().reg(Reg::Gpr(n)) == #[trigger] whole(
        b.state(),
        n,
    ) by {
        lemma_reg(a, Reg::Gpr(n));
    }
    assert forall|r: HwReg| covered(true, r) implies #[trigger] due(a.guest(), r) == held(
        b.state(),
        r,
    ) by {
        lemma_covered(true, r);
        lemma_view(a, r);
        match r {
            HwReg::Segment(n) => {
                let d = segment(s, name_of(n));
                let (x, m, f, base) = (
                    d.attributes,
                    compared(n, d.attributes),
                    form(n, d.attributes, d.limit, s.cpl & 3, v86),
                    d.base,
                );
                assert(((x & m) | (f & !m)) & m == x & m) by (bit_vector);
                assert((base & 0xffff_ffff) & 0xffff_ffff == base & 0xffff_ffff) by (bit_vector);
                lemma_compared(n, x, normalized(n, x, d.limit, s.cpl & 3, v86));
            },
            HwReg::Gdtr => {
                let x = s.gdtr.limit;
                assert(((x & 0xffff) as u64) & 0xffff == (x as u64) & 0xffff) by (bit_vector);
            },
            HwReg::Idtr => {
                let x = s.idtr.limit;
                assert(((x & 0xffff) as u64) & 0xffff == (x as u64) & 0xffff) by (bit_vector);
            },
            HwReg::Msr(_) => {
                let (x, y, z) = (s.sysenter_cs, s.sysenter_esp, s.sysenter_eip);
                assert((x & 0xffff) & 0xffff == x & 0xffff && (y & 0xffff_ffff) & 0xffff_ffff == y
                    & 0xffff_ffff && (z & 0xffff_ffff) & 0xffff_ffff == z & 0xffff_ffff)
                    by (bit_vector);
            },
            _ => {},
        }
    }
}

/// What settling keeps of a run's registers (`settles`) says nothing of IA32_DEBUGCTL, which hv-svm
/// takes for itself (`adjusted`).
pub(crate) proof fn lemma_settles_but(s: State, t: State, g: Guest)
    requires
        settles(s, g),
        t == (State { debugctl: t.debugctl, ..s }),
    ensures
        settles(t, g),
{
    reveal(settles);
    assert forall|r: HwReg| covered(true, r) implies #[trigger] due(g, r) == held(t, r) by {
        assert(held(t, r) == held(s, r));
    }
    assert forall|n: u8| n < 16 implies g.reg(Reg::Gpr(n)) == #[trigger] whole(t, n) by {
        assert(whole(t, n) == whole(s, n));
    }
}

/// hv-svm's changes to the registers that it takes for itself add up.
proof fn lemma_adjusts_add(a: Guest, b: Guest, c: Guest)
    requires
        adjusts(a, b),
        adjusts(b, c),
    ensures
        adjusts(a, c),
{
    reveal(adjusts);
}

/// They add up too before what hv-svm does for the guest (`followed`), and after it. And after a run
/// that no page fault ended, it can do no more than after another.
pub proof fn lemma_adjusts_trans(fault: Option<u64>, a: Guest, b: Guest, c: Guest)
    ensures
        adjusts(a, b) && adjusts(b, c) ==> adjusts(a, c),
        adjusts(a, b) && followed(fault, b, c) ==> followed(fault, a, c),
        followed(fault, a, b) && adjusts(b, c) ==> followed(fault, a, c),
        adjusts(a, b) ==> followed(fault, a, b),
        followed(None, a, b) ==> followed(fault, a, b),
{
    reveal(followed);
    if adjusts(a, b) && adjusts(b, c) {
        lemma_adjusts_add(a, b, c);
    }
    if adjusts(a, b) && followed(fault, b, c) && !adjusts(b, c) {
        if exists|x: Guest, y: Guest| adjusts(b, x) && #[trigger] completes(x, y) && adjusts(y, c) {
            let (x, y) = choose|x: Guest, y: Guest|
                adjusts(b, x) && #[trigger] completes(x, y) && adjusts(y, c);
            lemma_adjusts_add(a, b, x);
            assert(completes(x, y));
        } else {
            let (p, q) = (a.with_reg(Reg::Cr2, fault->0), b.with_reg(Reg::Cr2, fault->0));
            assert(adjusts(p, q)) by {
                reveal(adjusts);
                assert forall|r: Reg|
                    !(r is Rip || r is Rflags || r is Dr6 || r is DebugCtl
                        || r is PendingDebug) implies #[trigger] q.reg(r) == p.reg(r) by {
                    assert(b.reg(r) == a.reg(r));
                }
            }
            lemma_adjusts_add(p, q, c);
        }
    }
    if followed(fault, a, b) && adjusts(b, c) && !adjusts(a, b) {
        if exists|x: Guest, y: Guest| adjusts(a, x) && #[trigger] completes(x, y) && adjusts(y, b) {
            let (x, y) = choose|x: Guest, y: Guest|
                adjusts(a, x) && #[trigger] completes(x, y) && adjusts(y, b);
            lemma_adjusts_add(y, b, c);
            assert(completes(x, y));
        } else {
            lemma_adjusts_add(a.with_reg(Reg::Cr2, fault->0), b, c);
        }
    }
}

/// Guests `g` and `h` hold the same registers, as where hv-svm changes only what it plans, or what
/// blocks the guest's events.
pub proof fn lemma_same_regs(g: Guest, h: Guest)
    requires
        h.regs == g.regs && h.syscall == g.syscall && h.spec_ctrl == g.spec_ctrl,
        h.cr0_owned == g.cr0_owned && h.cr4_owned == g.cr4_owned,
    ensures
        adjusts(g, h),
{
    reveal(adjusts);
}

/// An instruction of guest `g`'s that hv-svm completes, which leaves `h`, is one thing that it does
/// for the guest, whatever ended the run.
pub proof fn lemma_completes(g: Guest, h: Guest)
    requires
        completes(g, h),
    ensures
        forall|fault: Option<u64>| #[trigger] followed(fault, g, h),
{
    reveal(followed);
    lemma_same_regs(g, g);
    lemma_same_regs(h, h);
}

/// What an entry of guest `g` that takes its pending debug exception (`Block::take_debug`), a step
/// (`step::arm`, `disarm`), and the start of an exit's handling (`Block::note_exit`) change are
/// registers that hv-svm takes for itself.
pub(crate) proof fn lemma_adjusted(g: Guest, a: Armed, b: Block, events: u64)
    ensures
        adjusts(g, debug_taken(g)),
        adjusts(g, stepping(g)),
        adjusts(g, disarmed(g, a)),
        adjusts(b.guest(), noted(b, events)),
{
    reveal(adjusts);
}

/// The end of step `a` with exit `code`, EXITINFO1 `info1`, and EXITINFO2 `info2` changes only
/// registers that hv-svm takes for itself, and CR2 where it takes a page fault for the guest, whose
/// exit it then doesn't report (`step::finish`).
pub(crate) proof fn lemma_step_ends(g: Guest, a: Armed, code: u64, info1: u64, info2: u64)
    ensures
        followed(fault(code, info2), g, finished(g, a, code, info1, info2)),
        !(outcome(g, a, code, info1) is Deliver) ==> adjusts(g, finished(g, a, code, info1, info2)),
{
    reveal(adjusts);
    reveal(followed);
}

/// What `Block::route` leaves of a guest's registers in view `h`, after the exit that left block `b`
/// (T6), for its route `r`. Where the guest runs on, hv-svm did at most one thing for it (`followed`),
/// since exactly one guest may go back in (`exit::spec::taken_back`). Where hv sees the exit, it
/// changed only registers that it takes for itself (`adjusts`).
pub(crate) proof fn lemma_routed(
    b: Block,
    armed: Option<Armed>,
    bytes: Seq<u8>,
    caps: SvmCaps,
    r: Route,
    h: Guest,
)
    requires
        r is Again || r is Step ==> taken_back(b, armed, bytes, caps, r, h),
        r matches Route::Report(info) ==> stepped(b, armed) && reported(
            exited(b, armed),
            info.interrupted,
            h,
        ),
    ensures
        !(r is PutBack) ==> followed(page_fault(b), b.guest(), h),
        r is Report ==> adjusts(b.guest(), h),
{
    let (c, f, x) = (b.page().control, page_fault(b), exited(b, armed));
    let g = noted(b, c.exit_int_info);
    lemma_adjusted(b.guest(), arbitrary(), b, c.exit_int_info);
    lemma_adjusts_trans(f, b.guest(), g, g);
    if let Some(a) = armed {
        lemma_step_ends(g, a, c.exit_code, c.exit_info1, c.exit_info2);
        lemma_adjusts_trans(f, b.guest(), g, x);
    }
    if r is Report {
        reveal(reported);
        lemma_same_regs(x, h);
        lemma_adjusts_trans(f, b.guest(), x, h);
        lemma_adjusts_trans(f, b.guest(), h, h);
    } else if !(r is PutBack) {
        lemma_goes_back(b, armed, bytes, caps, r, h);
        lemma_adjusts_trans(f, b.guest(), x, h);
    }
}

/// `lemma_routed`, from the guest that the exit left (`exit::spec::exited`) on.
proof fn lemma_goes_back(
    b: Block,
    armed: Option<Armed>,
    bytes: Seq<u8>,
    caps: SvmCaps,
    r: Route,
    h: Guest,
)
    requires
        taken_back(b, armed, bytes, caps, r, h),
    ensures
        followed(page_fault(b), exited(b, armed), h),
        !(step_ended(b, armed) is Exit) ==> adjusts(exited(b, armed), h),
{
    reveal(taken_back);
    let (c, f, x) = (b.page().control, page_fault(b), exited(b, armed));
    let exit = (c.exit_code, c.exit_info1, c.exit_info2);
    let cut = cut(b, c.exit_int_info, bytes);
    let y = choose|y: Block|
        {
            &&& y.guest() == x
            &&& y.efer_bits() == b.efer_bits()
            &&& y.placement() == b.placement()
            &&& #[trigger] goes_back(
                y,
                step_ended(b, armed),
                exit,
                b.spec_kicked(),
                cut,
                bytes,
                caps,
                r,
                h,
            )
        };
    if insn_back(y, exit, bytes, caps) == Some(h) {
        lemma_insn_back(y, exit, bytes, caps, h);
    } else if r is Step {
        lemma_adjusted(x, arbitrary(), b, 0);
        lemma_adjusts_trans(f, x, h, h);
    }
    if h == (Guest { injection: h.injection, ..x }) {
        lemma_same_regs(x, h);
        lemma_adjusts_trans(f, x, h, h);
    }
}

/// An instruction of block `b`'s guest that hv finishes itself (`exit::spec::insn_back`) leaves guest
/// `h` as its completion does (`completes`), or, with the event that it raises, with the same registers.
proof fn lemma_insn_back(b: Block, exit: (u64, u64, u64), bytes: Seq<u8>, caps: SvmCaps, h: Guest)
    requires
        insn_back(b, exit, bytes, caps) == Some(h),
    ensures
        forall|fault: Option<u64>| #[trigger] followed(fault, b.guest(), h),
{
    reveal(insn_back);
    let g = b.guest();
    if h == (Guest { injection: h.injection, ..g }) {
        lemma_same_regs(g, h);
        assert forall|fault: Option<u64>| #[trigger] followed(fault, g, h) by {
            lemma_adjusts_trans(fault, g, h, h);
        }
    } else {
        assert(completes(g, h));
        lemma_completes(g, h);
    }
}

/// What's due to a guest in the registers that this module speaks of doesn't change where hv-svm
/// changes only the ones that it takes for itself, and nor do the general ones as a whole.
pub proof fn lemma_adjusts(g: Guest, h: Guest)
    requires
        adjusts(g, h),
    ensures
        forall|r: HwReg| covered(true, r) ==> #[trigger] due(h, r) == due(g, r),
        forall|n: u8| n < 16 ==> #[trigger] h.reg(Reg::Gpr(n)) == g.reg(Reg::Gpr(n)),
        forall|on: On, e: Run| #[trigger] finds(on, e, h) == finds(on, e, g),
        forall|on: On, e: Run| #[trigger] takes(on, e, h) == takes(on, e, g),
{
    reveal(adjusts);
    assert forall|spec_ctrl: bool, r: HwReg| #[trigger] covered(spec_ctrl, r) implies covered(
        true,
        r,
    ) by {
        lemma_covered(spec_ctrl, r);
        lemma_covered(true, r);
    }
    assert forall|r: HwReg| covered(true, r) implies #[trigger] due(h, r) == due(g, r) by {
        lemma_covered(true, r);
        if let HwReg::Segment(s) = r {
            let n = name_of(s);
            assert(h.reg(Reg::Selector(n)) == g.reg(Reg::Selector(n)));
            assert(h.reg(Reg::Base(n)) == g.reg(Reg::Base(n)));
            assert(h.reg(Reg::Limit(n)) == g.reg(Reg::Limit(n)));
            assert(h.reg(Reg::Attributes(n)) == g.reg(Reg::Attributes(n)));
        }
    }
    assert forall|on: On, e: Run| #[trigger] finds(on, e, h) == finds(on, e, g) by {
        if finds(on, e, h) {
            assert forall|r: HwReg|
                covered(on.spec_ctrl, r) && loadable(on.caps, g, r) implies #[trigger] (e.found)(r)
                == due(g, r) by {
                assert(due(h, r) == due(g, r));
            }
        }
        if finds(on, e, g) {
            assert forall|r: HwReg|
                covered(on.spec_ctrl, r) && loadable(on.caps, h, r) implies #[trigger] (e.found)(r)
                == due(h, r) by {
                assert(due(h, r) == due(g, r));
            }
        }
    }
}

/// So is RIP, which an entry that injects a software event moves past the event's instruction
/// (`Block::advance_for_injection`).
pub proof fn lemma_advanced(g: Guest, rip: u64)
    ensures
        adjusts(g, g.with_reg(Reg::Rip, rip)),
{
    reveal(adjusts);
}

/// An `enter` that has made no run yet carries what it started with.
pub proof fn lemma_started(on: On, runs: Seq<Run>, g: Guest)
    ensures
        carried(on, runs, runs, g, g),
{
    reveal(adjusts);
    reveal(linked);
    reveal(carried);
}

/// What an `enter` carries stays, where hv-svm changes only the registers that it takes for itself,
/// and it can end there with any exit that isn't its last run's.
pub proof fn lemma_carried(on: On, before: Seq<Run>, runs: Seq<Run>, g0: Guest, g: Guest, h: Guest)
    requires
        carried(on, before, runs, g0, g),
        adjusts(g, h),
    ensures
        carried(on, before, runs, g0, h),
        forall|exit: Exit| #[trigger] ended(on, before, runs, g0, h, exit, false),
{
    reveal(carried);
    reveal(ended);
    lemma_adjusts_trans(None, g0, g, h);
    if runs.len() != before.len() {
        let x = choose|x: Guest|
            takes(on, runs.last(), x) && #[trigger] followed(fault_of(runs.last()), x, g);
        lemma_adjusts_trans(fault_of(runs.last()), x, g, h);
    }
}

/// No register that this module speaks of, or that the VMCB has, is one that hv-svm leaves alone
/// (`spared`): hv-svm's transitions or its code switch each.
pub proof fn lemma_spared(spec_ctrl: bool, r: HwReg)
    ensures
        covered(spec_ctrl, r) || in_vmcb(r) ==> !spared(r),
{
    Block::lemma_switches(r, spec_ctrl);
}

/// A call that made VMRUN `v`, or none, of what hv prepared from block `b` on processor `cpu`
/// (`Prepared`) left what the processor held in XCR0, and in IA32_XSS if the block's filter has the
/// guest's writes of it exit: every VMCB of hv's has XSETBV exit, and an MSR access where the
/// filter says so (T3).
pub(crate) proof fn lemma_unwritten(
    p: Prepared<'_>,
    cpu: Cpu,
    b: Block,
    s: Switch,
    v: Option<Vmrun>,
    before: Held,
    after: Held,
)
    requires
        p.of(cpu, b, s),
        passed_on(v, before, after),
        v matches Some(v) ==> v.code() == VMEXIT_INVALID || unwritten(b, v),
    ensures
        keeps(before, after, (b.guest().filter.msr)(IA32_XSS, true)),
{
    reveal(Prepared::of);
    let (r, invlpgb) = (p.permit.given()->0, cpu.spec_caps().spec_invlpgb());
    lemma_vmrun(cpu.spec_caps()@, p.taken, invlpgb, p.armed, r.asid, r.tlb_control);
    let c = b.page()@.control;
    if (b.guest().filter.msr)(IA32_XSS, true) {
        assert forall|pm: PhysMem| #[trigger] b.msrpm_in_memory(pm) implies msr_exits(
            pm,
            c,
            IA32_XSS,
            true,
        ) by {
            let f = b.controls.filter;
            lemma_msr_exits(pm, c, f.io@, f.msr@, f.kept, IA32_XSS, true);
        }
    }
    assert(spared(HwReg::Xcr0) && spared(HwReg::Msr(IA32_XSS))) by {
        Block::lemma_switches(HwReg::Xcr0, false);
        Block::lemma_switches(HwReg::Msr(IA32_XSS), false);
    }
}

/// What a processor holds in the registers that hv switches itself stays while it makes no run
/// (`passes`).
pub proof fn lemma_passes_none(runs: Seq<Run>, before: Held, after: Held)
    requires
        same::<Block>(before, after),
    ensures
        passes(runs, runs, before, after),
{
    reveal(passes);
}

/// VMRUN `v`, which a processor made after the runs `was`, and with which it has made `runs`, passed on
/// what the processor held in the registers that hv switches itself (`passes`), if its guest ran.
pub proof fn lemma_passes_once(was: Seq<Run>, runs: Seq<Run>, v: Vmrun, before: Held, after: Held)
    requires
        runs == if v.code() == VMEXIT_INVALID {
            was
        } else {
            was.push(run_of(v))
        },
        passed_on(Some(v), before, after),
    ensures
        passes(was, runs, before, after),
{
    reveal(passes);
    if v.code() != VMEXIT_INVALID {
        assert(runs[was.len() as int] == run_of(v));
        assert(was =~= runs.subrange(0, was.len() as int));
    }
}

/// Two stretches of a processor's runs, from `a` to `b` and from there to `c`, each of which passed on
/// what the processor held (`passes`), are one that did.
pub proof fn lemma_passes_on(a: Seq<Run>, b: Seq<Run>, c: Seq<Run>, h: Held, k: Held, l: Held)
    requires
        passes(a, b, h, k),
        passes(b, c, k, l),
    ensures
        passes(a, c, h, l),
{
    reveal(passes);
    let (n, m) = (a.len() as int, b.len() as int);
    assert forall|i: int| 0 <= i < m implies #[trigger] c[i] == b[i] by {
        assert(b[i] == c.subrange(0, m)[i]);
    }
    assert(a =~= c.subrange(0, n)) by {
        assert forall|i: int| 0 <= i < n implies a[i] == #[trigger] c.subrange(0, n)[i] by {
            assert(a[i] == b.subrange(0, n)[i]);
        }
    }
    if c.len() == m {
        assert(c =~= b);
    }
    if m == n {
        assert(b =~= a);
    }
    assert forall|i: int, r: HwReg| n < i < c.len() && spared(r) implies #[trigger] (c[i].found)(r)
        == (c[i - 1].left)(r) by {
        if i < m {
            assert((b[i].found)(r) == (b[i - 1].left)(r));
        } else if i == m {
            assert(k.at(r) == (b.last().left)(r));
        }
    }
}

/// VMRUN `v`, which entered the guest of block `b`, as hv composed it from view `t`, with RIP past
/// a software event's instruction, and left block `a`, is one more run of that guest, on processor
/// `on`, which had made the runs `runs`.
pub(crate) proof fn lemma_ran_once(on: On, runs: Seq<Run>, b: Block, a: Block, v: Vmrun, t: Guest)
    requires
        ran_on_own(on, b, a, v),
        v.code() != VMEXIT_INVALID,
        v.guest() == t,
        b.guest() == t.with_reg(Reg::Rip, injected_rip(t)),
    ensures
        ran_once(on, runs, runs.push(run_of(v)), t, None),
{
    reveal(ran_on_own);
    reveal(ran_once);
    let e = run_of(v);
    assert(runs.push(e).last() == e);
    assert forall|r: HwReg| covered(on.spec_ctrl, r) || in_vmcb(r) implies #[trigger] (e.found)(r)
        == held(v.found(), r) by {
        lemma_spared(on.spec_ctrl, r);
    }
    assert(finds(on, e, b.guest())) by {
        assert forall|n: u8| n < 16 implies #[trigger] (e.given)(n) == b.guest().reg(
            Reg::Gpr(n),
        ) by {
            lemma_reg(b, Reg::Gpr(n));
        }
    }
    lemma_advanced(t, injected_rip(t));
    lemma_adjusts(t, b.guest());
    assert(finds_composed(e)) by {
        lemma_reg(b, Reg::Rip);
        lemma_reg(b, Reg::Rflags);
        lemma_reg(b, Reg::Dr6);
        assert(held(v.found(), HwReg::Rip) == held(b.state(), HwReg::Rip));
        assert(held(v.found(), HwReg::Rflags) == held(b.state(), HwReg::Rflags));
        assert(held(v.found(), HwReg::Dr(6)) == held(b.state(), HwReg::Dr(6)));
    }
}

/// And hv took what that run left into view `x`, once the exit defined it and the block settled
/// (`settles`), RIP, RFLAGS, and DR6 among it, which the block keeps as they were.
pub(crate) proof fn lemma_taken(
    on: On,
    runs: Seq<Run>,
    b: Block,
    a: Block,
    v: Vmrun,
    t: Guest,
    x: Guest,
)
    requires
        ran_on_own(on, b, a, v),
        save_defined(v.code()),
        v.taken().vmcb.control.exit_code == v.code(),
        v.guest() == t,
        b.guest() == t.with_reg(Reg::Rip, injected_rip(t)),
        settles(v.taken(), x),
        adjusted_kept(a, x),
    ensures
        ran_once(on, runs, runs.push(run_of(v)), t, Some(x)),
        keeps_left(run_of(v), x),
{
    lemma_ran_once(on, runs, b, a, v, t);
    reveal(ran_on_own);
    reveal(settles);
    reveal(ran_once);
    let e = run_of(v);
    assert(runs.push(e).last() == e);
    assert forall|r: HwReg| covered(on.spec_ctrl, r) implies #[trigger] (e.left)(r) == due(
        x,
        r,
    ) by {
        lemma_covered(on.spec_ctrl, r);
        lemma_covered(true, r);
        lemma_spared(on.spec_ctrl, r);
        assert(held(v.left(), r) == held(v.taken(), r));
    }
    assert forall|n: u8| n < 16 implies #[trigger] (e.taken)(n) == x.reg(Reg::Gpr(n)) by {
        assert(x.reg(Reg::Gpr(n)) == whole(v.taken(), n));
    }
    lemma_keeps_left(on, b, a, v, x);
}

/// `lemma_taken`, of RIP, RFLAGS, and DR6.
proof fn lemma_keeps_left(on: On, b: Block, a: Block, v: Vmrun, x: Guest)
    requires
        ran_on_own(on, b, a, v),
        save_defined(v.code()),
        v.taken().vmcb.control.exit_code == v.code(),
        settles(v.taken(), x),
        adjusted_kept(a, x),
    ensures
        keeps_left(run_of(v), x),
{
    reveal(ran_on_own);
    reveal(settles);
    lemma_spared(true, HwReg::Rip);
    lemma_spared(true, HwReg::Rflags);
    lemma_spared(true, HwReg::Dr(6));
    lemma_reg(a, Reg::Rip);
    lemma_reg(a, Reg::Dr6);
    let (s, efer) = (a.state(), HwReg::Msr(IA32_EFER));
    assert(rip_defined(v.code()) ==> held(v.left(), HwReg::Rip) == held(s, HwReg::Rip));
    assert(held(v.left(), HwReg::Rflags) == held(s, HwReg::Rflags));
    assert(held(v.left(), HwReg::Dr(6)) == held(s, HwReg::Dr(6)));
    lemma_covered(true, efer);
    lemma_covered(true, HwReg::Cr0);
    assert(due(x, efer) == held(v.taken(), efer) && due(x, HwReg::Cr0) == held(
        v.taken(),
        HwReg::Cr0,
    ));
    assert(due(x, efer) == held(s, efer) && due(x, HwReg::Cr0) == held(s, HwReg::Cr0));
    let (y, z) = (x.reg(Reg::Efer), s.vmcb.save.efer);
    assert(y & !0x1000u64 == z & !0x1000u64 ==> (y & (1u64 << 10u64) != 0) == (z & (1u64 << 10u64)
        != 0)) by (bit_vector);
    let (y, z) = (x.reg(Reg::Cr0), s.vmcb.save.cr0);
    assert((y & 0xe005_002f) & !0x6000_0000u64 == (z & 0xe005_002f) & !0x6000_0000u64 ==> (y & (1u64
        << 0u64) != 0) == (z & (1u64 << 0u64) != 0)) by (bit_vector);
}

/// The `enter` that carries view `g`, whose controls are still the ones of `g0`, with which it
/// started, makes one more run, with that view.
pub proof fn lemma_ran(
    on: On,
    before: Seq<Run>,
    runs: Seq<Run>,
    next: Seq<Run>,
    g0: Guest,
    g: Guest,
    x: Option<Guest>,
)
    requires
        carried(on, before, runs, g0, g),
        ran(g0, Guest { injection: None, ..g }),
        ran_once(on, runs, next, g, x),
    ensures
        ran_last(on, before, next, g0, g, x),
{
    reveal(linked);
    reveal(carried);
    reveal(ran_once);
    reveal(ran_last);
    let n = before.len() as int;
    assert(next.subrange(0, n) =~= runs.subrange(0, n));
    if runs.len() == n {
        lemma_adjusts(g0, g);
    }
    assert(ran_own(on, g0, next.last()));
    assert forall|k: int| n <= k < next.len() implies #[trigger] ran_own(on, g0, next[k]) by {
        if k < runs.len() {
            assert(ran_own(on, g0, runs[k]));
        }
    }
    assert forall|k: int| n < k < next.len() implies #[trigger] continues(
        on,
        next[k - 1],
        next[k].guest,
    ) by {
        if k < runs.len() {
            assert(continues(on, runs[k - 1], runs[k].guest));
        } else {
            assert(next[k - 1] == runs.last());
        }
    }
}

/// What follows the last run of an `enter`, which the guest entered with view `t`, and which left
/// what hv took into view `x`, if its exit defines that: from `x`, the `enter` carries any view that
/// follows (`followed`), and ends with the run's own exit at one that hv-svm adjusted alone. And
/// where hv puts the block back as `t`, it ends with a triple fault or an unsupported exit.
pub proof fn lemma_after(
    on: On,
    before: Seq<Run>,
    runs: Seq<Run>,
    g0: Guest,
    t: Guest,
    x: Option<Guest>,
    h: Guest,
)
    requires
        ran_last(on, before, runs, g0, t, x),
    ensures
        x is Some && followed(fault_of(runs.last()), x->0, h) ==> carried(on, before, runs, g0, h),
        x is Some && adjusts(x->0, h) ==> forall|exit: Exit| #[trigger]
            ended(on, before, runs, g0, h, exit, true),
        adjusts(t, h) ==> forall|exit: Exit|
            exit is TripleFault || exit is Unsupported ==> #[trigger] ended(
                on,
                before,
                runs,
                g0,
                h,
                exit,
                false,
            ),
{
    reveal(carried);
    reveal(ended);
    reveal(ran_last);
    if x is Some && adjusts(x->0, h) {
        lemma_adjusts(x->0, h);
        lemma_adjusts_trans(fault_of(runs.last()), x->0, h, h);
    }
}

/// An `enter` that ended (`ended`) gave its guest its own registers in each run that it made, in the
/// interface's words (hv-virt's `Processor::lemma_own`).
pub proof fn lemma_own(
    on: On,
    before: Seq<Run>,
    runs: Seq<Run>,
    g0: Guest,
    g: Guest,
    exit: Exit,
    reported: bool,
)
    requires
        ended(on, before, runs, g0, g, exit, reported),
    ensures
        before.is_prefix_of(runs),
        reported ==> runs.len() > before.len() && takes(on, runs.last(), g),
        runs.len() == before.len() ==> forall|r: HwReg|
            covered(on.spec_ctrl, r) ==> #[trigger] due(g, r) == due(g0, r),
        runs.len() > before.len() ==> {
            let n = before.len() as int;
            &&& forall|r: HwReg|
                covered(on.spec_ctrl, r) && loadable(on.caps, g0, r) ==> #[trigger] (runs[n].found)(
                    r,
                ) == due(g0, r)
            &&& forall|k: int|
                n < k < runs.len() ==> continues(on, #[trigger] runs[k - 1], runs[k].guest)
                    && finds(on, runs[k], runs[k].guest)
            &&& continues(on, runs.last(), g) || {
                &&& exit is Unsupported || exit is TripleFault
                &&& forall|r: HwReg|
                    covered(on.spec_ctrl, r) && loadable(on.caps, g, r) ==> #[trigger] (
                    runs.last().found)(r) == due(g, r)
            }
        },
{
    reveal(ended);
    reveal(linked);
    let n = before.len() as int;
    assert forall|r: HwReg| #[trigger] covered(on.spec_ctrl, r) implies covered(true, r) by {
        lemma_covered(on.spec_ctrl, r);
        lemma_covered(true, r);
    }
    if runs.len() == n {
        lemma_adjusts(g0, g);
    } else {
        assert forall|k: int| n <= k < runs.len() implies finds(
            on,
            #[trigger] runs[k],
            runs[k].guest,
        ) by {
            assert(ran_own(on, g0, runs[k]));
        }
        lemma_adjusts(g0, runs[n].guest);
        if adjusts(runs.last().guest, g) {
            lemma_adjusts(runs.last().guest, g);
        }
    }
}

/// An `enter` that ended with view `g` ended with any that hv-svm adjusted since.
pub proof fn lemma_ended(
    on: On,
    before: Seq<Run>,
    runs: Seq<Run>,
    g0: Guest,
    g: Guest,
    h: Guest,
    exit: Exit,
    reported: bool,
)
    requires
        ended(on, before, runs, g0, g, exit, reported),
        adjusts(g, h),
    ensures
        ended(on, before, runs, g0, h, exit, reported),
{
    reveal(ended);
    lemma_adjusts(g, h);
    lemma_adjusts_trans(None, g0, g, h);
    lemma_adjusts_trans(None, runs.last().guest, g, h);
    if runs.len() != before.len() && continues(on, runs.last(), g) {
        let x = choose|x: Guest|
            takes(on, runs.last(), x) && #[trigger] followed(fault_of(runs.last()), x, g);
        lemma_adjusts_trans(fault_of(runs.last()), x, g, h);
    }
}

} // verus!
