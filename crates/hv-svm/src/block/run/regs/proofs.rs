// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! That a block's view gives each register as the block holds it (`lemma_view`), and that settling
//! the state that a run left keeps what the processor held there (`lemma_settles`).

use hv_hwspec::bits::bit;
use hv_hwspec::svm::regs::vmrun_loads;
use hv_hwspec::svm::state::observed;

use super::*;
use crate::block::run::proofs::{lemma_reg, lemma_settled_cpl};
use crate::block::run::spec::settled;
use crate::block::spec::{segment, vmrun_switches, with_dpl};
use crate::view::spec::{attributes, form, normalized};

verus! {

/// The registers that this module speaks of, by name.
pub proof fn lemma_covered(r: HwReg)
    ensures
        covered(r) == match r {
            HwReg::Gpr(n) => n < 16,
            HwReg::Cr0 | HwReg::Cr0CacheControl | HwReg::Cr2 | HwReg::Cr3 | HwReg::Cr4 => true,
            HwReg::Dr(n) => n < 4,
            HwReg::Dr7 | HwReg::Segment(_) | HwReg::Gdtr | HwReg::Idtr => true,
            HwReg::Msr(index) => {
                ||| index == IA32_EFER || index == IA32_PAT
                ||| index == IA32_FS_BASE || index == IA32_GS_BASE || index == KERNEL_GS_BASE
                ||| index == STAR || index == LSTAR || index == CSTAR || index == SFMASK
                ||| index == IA32_SYSENTER_CS || index == IA32_SYSENTER_ESP
                ||| index == IA32_SYSENTER_EIP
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

/// A block's view gives register `r` as the block holds it: what's due to its guest (`due`) is what
/// a processor that holds the block's state holds in it (`held`), once the VMCB's CPL is the one
/// that the guest runs at (`cpl_in`).
proof fn lemma_view(b: Block, r: HwReg)
    requires
        covered(r),
        r == HwReg::Segment(SegmentReg::Ss) ==> cpl_in(b.page()@.save) == b.page()@.save.cpl & 3,
    ensures
        held(b.state(), r) == due(b.guest(), r),
{
    lemma_covered(r);
    match r {
        HwReg::Gpr(n) => lemma_reg(b, Reg::Gpr(n)),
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
    assert forall|r: HwReg| covered(r) implies #[trigger] due(a.guest(), r) == held(
        b.state(),
        r,
    ) by {
        lemma_covered(r);
        lemma_view(a, r);
        match r {
            HwReg::Segment(n) => {
                let d = segment(s, name_of(n));
                let v86 = bit(s.cr0, 0) && bit(s.rflags, 17) && !bit(s.efer, 10);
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

} // verus!
