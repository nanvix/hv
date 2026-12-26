// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the vectors make exit, by hv-hwspec's model of what a VMCB's intercepts catch
//! (`svm::intercepts`, APM Vol. 2 §15.7, §15.9 to §15.13), is what hv-virt's intercepts say, what
//! every VMCB intercepts, and what hv's ownership of CR0's and CR4's bits needs: under the VMCB with
//! which VMRUN enters a block (`lemma_vmrun`). The constants of `intercepts` and `view` are hv's own
//! list of the vectors' bits, so this is what ties them to the processor's.

use hv_hwspec::bits::bit;
use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::{VMEXIT_SMI, intercepted};
use hv_hwspec::svm::intercepts::{Instruction, exception_exits, intercepts_modeled};
use hv_hwspec::svm::vmcb::Control;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::guest::{Owned, Reg};
use vstd::prelude::*;

use crate::block::Block;
use crate::block::entry::spec::at_vmrun;
use crate::block::events::spec::window_intercepts;
use crate::intercepts::spec::{
    always_exits, exits_by, exits_if, flag, owned_exits, vectors, write_caught,
};
use crate::intercepts::*;
use crate::step::spec as step;
use crate::view::spec::{cr_intercepts, differs};
use crate::view::{CR0_READ, CR0_SELECTIVE, CR0_WRITE, CR4_READ, CR4_WRITE, MP_TS};

verus! {

/// An entry of block `b` waits for the guest's IRET, which ends the blocking of NMIs: they're
/// blocked, or the entry injects one, and no step runs the IRET.
pub open spec fn nmi_waits(b: Block) -> bool {
    let g = b.guest();
    (g.nmi_blocked || g.injection == Some(Injection::Nmi)) && !b.spec_iret_step()
}

/// Controls `c` whose vectors are `x`'s (`spec::vectors`), and what an entry adds to them, make a
/// guest exit by exactly the intercepts of `x`, and by what every VMCB intercepts, by hv-hwspec's
/// model, which covers them (`intercepts_modeled`). An entry adds the intercepts of CR0's and
/// CR4's accesses `cr`, those of the selective CR0 write, of VINTR, of IRET, and of SMIs `events`,
/// INVLPGB's where the CPU has it (`invlpgb`), and, for a step (`armed`), those of physical
/// interrupts and of every exception that has one (`step::spec::vectors`), by which the guest exits
/// then too.
proof fn lemma_exits(c: Control, x: Intercepts, invlpgb: bool, armed: bool, cr: u32, events: u32)
    requires
        ({
            let v = vectors(x, false);
            &&& c.intercept_cr == v.cr | cr && cr & 0x11_0011 == cr
            &&& c.intercept_exceptions == v.exceptions | flag(armed, !RESERVED_VECTORS)
            &&& c.intercept_misc1 == v.misc1 | events | flag(armed, INTR)
            &&& events & 0x10_0034 == events
            &&& c.intercept_misc2 == v.misc2 | 1
            &&& c.intercept_misc3 == v.misc3 | flag(invlpgb, INVLPGB)
        }),
    ensures
        exits_by(
            c,
            Intercepts {
                external_interrupt: x.external_interrupt || armed,
                exceptions: x.exceptions | flag(armed, !RESERVED_VECTORS),
                ..x
            },
        ),
        always_exits(c, invlpgb),
        exits_if(c, Instruction::Iret, events & IRET != 0),
        intercepted(c, VMEXIT_SMI) == (events & SMI != 0),
        intercepts_modeled(c, invlpgb),
{
    assert(INTR == 0x1 && NMI == 0x2 && RDPMC == 0x8000 && PAUSE == 0x80_0000 && HLT == 0x100_0000)
        by (compute_only);
    assert(WBINVD == 0x200 && MONITOR == 0x400 && MWAIT == 0x800) by (compute_only);
    assert(CR8_READ | CR8_WRITE == 0x100_0100 && RESERVED_VECTORS == 0x204) by (compute_only);
    assert(IRET == 0x10_0000 && SMI == 0x4) by (compute_only);
    let (w, a, b, d, e, f, g) = (
        c.intercept_misc1,
        flag(x.external_interrupt, INTR),
        flag(x.nmi, NMI),
        flag(x.rdpmc, RDPMC),
        flag(x.pause, PAUSE),
        flag(x.hlt, HLT),
        flag(armed, INTR),
    );
    assert({
        let w = w as u64;
        &&& (w & (1u64 << 0u64) != 0) == (a != 0 || g != 0)
        &&& (w & (1u64 << 1u64) != 0) == (b != 0)
        &&& (w & (1u64 << 15u64) != 0) == (d != 0)
        &&& (w & (1u64 << 23u64) != 0) == (e != 0)
        &&& (w & (1u64 << 24u64) != 0) == (f != 0)
        &&& w & (1u64 << 3u64) != 0 && w & (1u64 << 18u64) != 0 && w & (1u64 << 22u64) != 0
        &&& w & (1u64 << 26u64) != 0 && w & (1u64 << 27u64) != 0 && w & (1u64 << 28u64) != 0
        &&& w & (1u64 << 31u64) != 0
        &&& (w & (1u64 << 20u64) != 0) == (events & 0x10_0000 != 0)
        &&& (w & (1u64 << 2u64) != 0) == (events & 0x4 != 0)
    }) by (bit_vector)
        requires
            w == 0x9c44_0008 | (a | b) | (d | e | f) | events | g,
            a == 0 || a == 0x1,
            b == 0 || b == 0x2,
            d == 0 || d == 0x8000,
            e == 0 || e == 0x80_0000,
            f == 0 || f == 0x100_0000,
            g == 0 || g == 0x1,
            events & 0x10_0034 == events,
    ;
    let (w, a, b, d) = (
        c.intercept_misc2,
        flag(x.wbinvd, WBINVD),
        flag(x.monitor, MONITOR),
        flag(x.mwait, MWAIT),
    );
    assert({
        let w = w as u64;
        &&& (w & (1u64 << 9u64) != 0) == (a != 0)
        &&& (w & (1u64 << 10u64) != 0) == (b != 0)
        &&& (w & (1u64 << 11u64) != 0) == (d != 0)
        &&& w & (1u64 << 12u64) == 0
        &&& w & (1u64 << 0u64) != 0 && w & (1u64 << 1u64) != 0 && w & (1u64 << 2u64) != 0
        &&& w & (1u64 << 3u64) != 0 && w & (1u64 << 4u64) != 0 && w & (1u64 << 5u64) != 0
        &&& w & (1u64 << 6u64) != 0 && w & (1u64 << 8u64) != 0 && w & (1u64 << 13u64) != 0
        &&& w & (1u64 << 14u64) != 0
    }) by (bit_vector)
        requires
            w == 0x617f | a | (b | d) | 1,
            a == 0 || a == 0x200,
            b == 0 || b == 0x400,
            d == 0 || d == 0x800,
    ;
    let (w, a) = (c.intercept_cr, flag(x.cr8, CR8_READ | CR8_WRITE));
    assert({
        let w = w as u64;
        &&& (w & (1u64 << 8u64) != 0) == (a != 0)
        &&& (w & (1u64 << 24u64) != 0) == (a != 0)
    }) by (bit_vector)
        requires
            w == a | cr,
            a == 0 || a == 0x100_0100,
            cr & 0x11_0011 == cr,
    ;
    let (w, a) = (c.intercept_misc3, flag(invlpgb, INVLPGB));
    assert(INVLPGB == 0x1) by (compute_only);
    assert(w & !1u32 == 0 && ((w as u64) & (1u64 << 0u64) != 0) == (a != 0)) by (bit_vector)
        requires
            w == 0 | a,
            a == 0 || a == 1,
    ;
    let (w, y, s) = (c.intercept_exceptions, x.exceptions, flag(armed, !RESERVED_VECTORS));
    assert((w as u64) & (1u64 << 2u64) == 0 && (w as u64) & (1u64 << 9u64) == 0) by (bit_vector)
        requires
            w == (y & !0x204) | s,
            s == 0 || s == !0x204u32,
    ;
    assert forall|v: u64| v < 32 && v != 2 && v != 9 implies #[trigger] exception_exits(c, v, false)
        == bit((y | s) as u64, v) by {
        assert(((w as u64) & (1u64 << v) != 0) == (((y | s) as u64) & (1u64 << v) != 0))
            by (bit_vector)
            requires
                w == (y & !0x204) | s,
                v < 32,
                v != 2,
                v != 9,
        ;
    }
}

/// Controls `c` that have the intercepts of hv's ownership of CR0's bits `cr0` and CR4's bits `cr4`
/// (`view::spec::cr_intercepts`) catch every access that the ownership needs, by hv-hwspec's model.
proof fn lemma_owned(c: Control, cr0: Owned, cr4: Owned, v0: u64, v4: u64)
    requires
        c.intercept_cr & cr_intercepts(cr0, cr4, v0, v4).0 == cr_intercepts(cr0, cr4, v0, v4).0,
        c.intercept_misc1 & cr_intercepts(cr0, cr4, v0, v4).1 == cr_intercepts(cr0, cr4, v0, v4).1,
    ensures
        owned_exits(c, cr0, cr4, v0, v4),
{
    let (d0, d4) = (differs(cr0, v0), differs(cr4, v4));
    assert(CR0_READ == 1 && CR4_READ == 0x10 && CR0_WRITE == 0x1_0000 && CR4_WRITE == 0x10_0000)
        by (compute_only);
    assert(CR0_SELECTIVE == 0x20 && MP_TS == 0xa) by (compute_only);
    let (w, r0, r4, w0, w4) = (
        c.intercept_cr,
        flag(d0, CR0_READ),
        flag(d4, CR4_READ),
        flag(cr0.mask & MP_TS != 0 || d0, CR0_WRITE),
        flag(cr4.mask != 0, CR4_WRITE),
    );
    assert({
        let w = w as u64;
        &&& r0 != 0 ==> w & (1u64 << 0u64) != 0
        &&& r4 != 0 ==> w & (1u64 << 4u64) != 0
        &&& w0 != 0 ==> w & (1u64 << 16u64) != 0
        &&& w4 != 0 ==> w & (1u64 << 20u64) != 0
    }) by (bit_vector)
        requires
            w & (r0 | r4 | w0 | w4) == (r0 | r4 | w0 | w4),
            r0 == 0 || r0 == 1,
            r4 == 0 || r4 == 0x10,
            w0 == 0 || w0 == 0x1_0000,
            w4 == 0 || w4 == 0x10_0000,
    ;
    let (w, s) = (c.intercept_misc1, flag(cr0.mask != 0, CR0_SELECTIVE));
    assert(s != 0 ==> (w as u64) & (1u64 << 5u64) != 0) by (bit_vector)
        requires
            w & s == s,
            s == 0 || s == 0x20,
    ;
    let (m, h) = (cr0.mask, cr0.shadow);
    assert forall|value: u64| #[trigger] cr0.write_exits(value) implies write_caught(
        c,
        0,
        false,
        false,
        (value ^ v0) & !MP_TS != 0,
    ) by {
        assert(m != 0 && (m & 0xa != 0 || (h ^ v0) & m != 0 || (value ^ v0) & !0xau64 != 0))
            by (bit_vector)
            requires
                (value ^ h) & m != 0,
        ;
    }
    assert forall|source: u16, other: bool|
        #![trigger cr0.lmsw_exits(source), write_caught(c, 0, false, true, other)]
        cr0.lmsw_exits(source) implies write_caught(c, 0, false, true, other) by {
        let v = source as u64;
        assert(m != 0) by (bit_vector)
            requires
                m & 1 != 0 || (v ^ h) & m & 0xe != 0,
        ;
    }
    assert(m & 8 != 0 ==> m & 0xa != 0) by (bit_vector);
    let (m4, h4) = (cr4.mask, cr4.shadow);
    assert forall|value: u64, other: bool|
        #![trigger cr4.write_exits(value), write_caught(c, 4, false, false, other)]
        cr4.write_exits(value) implies write_caught(c, 4, false, false, other) by {
        assert(m4 != 0) by (bit_vector)
            requires
                (value ^ h4) & m4 != 0,
        ;
    }
    assert((h ^ v0) & m == 0 ==> (v0 & !m) | (h & m) == v0) by (bit_vector);
    assert((h4 ^ v4) & m4 == 0 ==> (v4 & !m4) | (h4 & m4) == v4) by (bit_vector);
}

/// The guest's writes of CR0 and CR4 that controls `c` don't catch leave the bits that hv owns as
/// the registers hold them (`v0`, `v4`), so that these bits stay as they were at the entry for the
/// whole run, as `lemma_vmrun` takes them: a MOV of `value`, LMSW of `source`, and CLTS. A hardware
/// task switch sets CR0.TS without such a write, and hv intercepts none, so this holds for a run as
/// long as hv doesn't own TS, which it doesn't.
pub proof fn lemma_owned_kept(
    c: Control,
    cr0: Owned,
    cr4: Owned,
    v0: u64,
    v4: u64,
    value: u64,
    source: u16,
    other: bool,
)
    requires
        owned_exits(c, cr0, cr4, v0, v4),
    ensures
        write_caught(c, 0, false, false, (value ^ v0) & !MP_TS != 0) || value & cr0.mask == v0
            & cr0.mask,
        write_caught(c, 0, false, true, other) || ((v0 & !0xe) | (source as u64 & 0xf)) & cr0.mask
            == v0 & cr0.mask,
        write_caught(c, 0, true, false, false) || (v0 & !8) & cr0.mask == v0 & cr0.mask,
        write_caught(c, 4, false, false, other) || value & cr4.mask == v4 & cr4.mask,
{
    let (m, h, m4, h4, s) = (cr0.mask, cr0.shadow, cr4.mask, cr4.shadow, source as u64);
    // Where the guest reads an owned bit otherwise than the register holds it, even a MOV of the
    // register's own value must exit, so every write does.
    if (v0 ^ h) & m != 0 {
        assert(cr0.write_exits(v0));
        assert((v0 ^ v0) & !0xau64 == 0) by (bit_vector);
        assert(write_caught(c, 0, false, false, false));
    }
    if (v4 ^ h4) & m4 != 0 {
        assert(cr4.write_exits(v4));
        assert(write_caught(c, 4, false, false, false));
    }
    let _ = (cr0.write_exits(value), cr4.write_exits(value), cr0.lmsw_exits(source));
    assert((v0 ^ h) & m == 0 && (value ^ h) & m == 0 ==> value & m == v0 & m) by (bit_vector);
    assert((v4 ^ h4) & m4 == 0 && (value ^ h4) & m4 == 0 ==> value & m4 == v4 & m4) by (bit_vector);
    assert((v0 ^ h) & m == 0 && !(m & 1 != 0 && s & 1 != 0 && h & 1 == 0) && (s ^ h) & m & 0xe == 0
        ==> ((v0 & !0xe) | (s & 0xf)) & m == v0 & m) by (bit_vector);
    assert((v0 ^ h) & m == 0 && !(m & 8 != 0 && h & 8 != 0) ==> (v0 & !8) & m == v0 & m)
        by (bit_vector);
}

/// The intercepts that an entry of block `b` adds for hv's ownership of CR0's and CR4's bits and for
/// the windows are those of CR0's and CR4's accesses, of the selective CR0 write, of VINTR, and of
/// IRET, none of them hv-virt's; IRET's where hv waits for the end of NMI blocking (`nmi_waits`).
proof fn lemma_added(b: Block)
    ensures
        ({
            let g = b.guest();
            let o = cr_intercepts(g.cr0_owned, g.cr4_owned, g.reg(Reg::Cr0), g.reg(Reg::Cr4));
            let w = window_intercepts(g, b.spec_iret_step());
            &&& o.0 & 0x11_0011 == o.0 && (o.1 | w.0) & 0x10_0030 == o.1 | w.0 && w.1 == 0
            &&& ((o.1 | w.0) & IRET != 0) == nmi_waits(b)
        }),
{
    let g = b.guest();
    let (cr0, cr4) = (g.cr0_owned, g.cr4_owned);
    let (d0, d4) = (differs(cr0, g.reg(Reg::Cr0)), differs(cr4, g.reg(Reg::Cr4)));
    assert(CR0_READ == 1 && CR4_READ == 0x10 && CR0_WRITE == 0x1_0000 && CR4_WRITE == 0x10_0000)
        by (compute_only);
    assert(CR0_SELECTIVE == 0x20 && VINTR == 0x10 && IRET == 0x10_0000) by (compute_only);
    let (r0, r4, w0, w4) = (
        flag(d0, CR0_READ),
        flag(d4, CR4_READ),
        flag(cr0.mask & MP_TS != 0 || d0, CR0_WRITE),
        flag(cr4.mask != 0, CR4_WRITE),
    );
    assert((r0 | r4 | w0 | w4) & 0x11_0011 == (r0 | r4 | w0 | w4)) by (bit_vector)
        requires
            r0 == 0 || r0 == 1,
            r4 == 0 || r4 == 0x10,
            w0 == 0 || w0 == 0x1_0000,
            w4 == 0 || w4 == 0x10_0000,
    ;
    let w = window_intercepts(g, b.spec_iret_step());
    let (s, vi, ir) = (
        flag(cr0.mask != 0, CR0_SELECTIVE),
        flag(g.interrupt_window, VINTR),
        flag((g.nmi_blocked || g.injection == Some(Injection::Nmi)) && !b.spec_iret_step(), IRET),
    );
    assert(w.0 == vi | ir);
    assert((s | (vi | ir)) & 0x10_0030 == s | (vi | ir) && ((s | (vi | ir)) & 0x10_0000 != 0) == (ir
        != 0)) by (bit_vector)
        requires
            s == 0 || s == 0x20,
            vi == 0 || vi == 0x10,
            ir == 0 || ir == 0x10_0000,
    ;
}

/// By hv-hwspec's model, under the VMCB with which VMRUN enters block `b`, for a step or not
/// (`armed`), the guest exits by exactly hv-virt's intercepts that the block has (during a step, by
/// physical interrupts and by every exception too), by what every VMCB intercepts, by SMIs exactly
/// where the guest is a child (unless HWCR.SMMLOCK has the processor ignore that intercept,
/// §15.13.3), at IRET where hv waits for the end of NMI blocking (`nmi_waits`), and at every access to
/// CR0 and CR4 that hv's ownership of their bits needs, while the registers hold these bits as they
/// did at the entry, whatever the guest does to the others (`v0`, `v4`). They do for the whole run
/// (`lemma_owned_kept`).
pub proof fn lemma_vmrun(caps: SvmCaps, b: Block, invlpgb: bool, armed: bool, asid: u32, tlb: u8)
    ensures
        ({
            let c = at_vmrun(caps, b, invlpgb, step::vectors(armed), asid, tlb).control;
            let x = b.guest().intercepts;
            &&& exits_by(
                c,
                Intercepts {
                    external_interrupt: x.external_interrupt || armed,
                    exceptions: x.exceptions | flag(armed, !RESERVED_VECTORS),
                    ..x
                },
            )
            &&& always_exits(c, invlpgb)
            &&& intercepted(c, VMEXIT_SMI) == b.placement().child
            &&& exits_if(c, Instruction::Iret, nmi_waits(b))
            &&& forall|v0: u64, v4: u64|
                {
                    let g = b.guest();
                    &&& v0 & g.cr0_owned.mask == g.reg(Reg::Cr0) & g.cr0_owned.mask
                    &&& v4 & g.cr4_owned.mask == g.reg(Reg::Cr4) & g.cr4_owned.mask
                } ==> #[trigger] owned_exits(c, b.guest().cr0_owned, b.guest().cr4_owned, v0, v4)
            &&& intercepts_modeled(c, invlpgb)
        }),
{
    let c = at_vmrun(caps, b, invlpgb, step::vectors(armed), asid, tlb).control;
    let g = b.guest();
    let v = vectors(g.intercepts, false);
    let o = cr_intercepts(g.cr0_owned, g.cr4_owned, g.reg(Reg::Cr0), g.reg(Reg::Cr4));
    let w = window_intercepts(g, b.spec_iret_step());
    lemma_added(b);
    let (m1, m2, o1, w0, i, s) = (
        v.misc1,
        v.misc2,
        o.1,
        w.0,
        flag(b.placement().child, SMI),
        flag(armed, INTR),
    );
    assert(SMI == 0x4 && IRET == 0x10_0000) by (compute_only);
    assert((m1 | o1 | w0 | i) | s == m1 | (o1 | w0 | i) | s && m2 | 1 | 0 == m2 | 1)
        by (bit_vector);
    assert({
        &&& (o1 | w0 | i) & 0x10_0034 == (o1 | w0 | i)
        &&& (o1 | w0 | i) & 0x10_0000 == (o1 | w0) & 0x10_0000
        &&& ((o1 | w0 | i) & 0x4 != 0) == (i != 0)
    }) by (bit_vector)
        requires
            (o1 | w0) & 0x10_0030 == o1 | w0,
            i == 0 || i == 0x4,
    ;
    lemma_exits(c, g.intercepts, invlpgb, armed, o.0, o.1 | w.0 | i);
    let (cr, o0) = (v.cr, o.0);
    assert((cr | o0) & o0 == o0 && ((m1 | o1 | w0 | i) | s) & o1 == o1) by (bit_vector);
    let (cr0, cr4, r0, r4) = (g.cr0_owned, g.cr4_owned, g.reg(Reg::Cr0), g.reg(Reg::Cr4));
    assert forall|v0: u64, v4: u64|
        v0 & cr0.mask == r0 & cr0.mask && v4 & cr4.mask == r4
            & cr4.mask implies #[trigger] owned_exits(c, cr0, cr4, v0, v4) by {
        let (m0, h0, m4, h4) = (cr0.mask, cr0.shadow, cr4.mask, cr4.shadow);
        assert((h0 ^ v0) & m0 == (h0 ^ r0) & m0) by (bit_vector)
            requires
                v0 & m0 == r0 & m0,
        ;
        assert((h4 ^ v4) & m4 == (h4 ^ r4) & m4) by (bit_vector)
            requires
                v4 & m4 == r4 & m4,
        ;
        lemma_owned(c, cr0, cr4, v0, v4);
    }
}

} // verus!
