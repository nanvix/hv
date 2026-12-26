// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The entry checks split into the checks on a block's controls and those on its view's guest
//! state, which hv-virt's `Processor` asks of every backend (T7, T8); the controls that hv keeps
//! well formed pass; and a valid entry meets what the round trip of hv-hwspec's state model needs.

use hv_hwspec::bits::mask;
use hv_hwspec::svm::caps::{SvmCaps, canonical, np};
use hv_hwspec::svm::state::vmrun_cpl;
use hv_hwspec::svm::vmcb::{Control, Save};
use hv_hwspec::svm::vmrun::{map_ok, save_ok, vintr_modeled, vmrun_checks_pass};
use hv_virt::block::ControlBlock;
use hv_virt::block::spec::controls_wf;
use hv_virt::caps::Caps as Shared;
use hv_virt::event::Injection;
use hv_virt::guest::proofs::lemma_regs;
use hv_virt::guest::spec::{GuestState, cr0_switch};
use hv_virt::guest::{Reg, Segment as Name};
use vstd::prelude::*;

use crate::block::events::spec::{virtual_interrupt, window_intercepts};
use crate::block::spec::frame_ok;
use crate::block::{Block, SVME};
use crate::intercepts::spec::{flag, vectors};
use crate::intercepts::{IRET, SMI, VINTR};
use crate::view::spec::{attributes, cr_intercepts, vmcb_attributes};

use super::spec::*;

pub mod exits;

verus! {

/// What the view of a canonical block `b` reads of its VMCB's state-save area: the registers that
/// VMRUN's checks read, EFER with SVME set, CS's attributes in the VMCB's form, and SS's DPL as the
/// CPL.
proof fn lemma_view(b: Block)
    requires
        b.canonical(),
    ensures
        ({
            let (r, v) = (b.guest().state().reg, b.page().save);
            &&& r(Reg::Efer) | SVME == v.efer && r(Reg::Cr0) == v.cr0 && r(Reg::Cr3) == v.cr3
            &&& r(Reg::Cr4) == v.cr4 && r(Reg::Dr6) == v.dr6 && r(Reg::Dr7) == v.dr7
            &&& r(Reg::Rflags) == v.rflags && r(Reg::Pat) == v.g_pat
            &&& r(Reg::GdtrBase) == v.gdtr.base && r(Reg::IdtrBase) == v.idtr.base
            &&& vmcb_attributes(r(Reg::Attributes(Name::Cs))) as u16 == v.cs.attributes
            &&& ((r(Reg::Attributes(Name::Ss)) >> 5) & 3) as u8 == v.cpl
        }),
{
    let v = b.page().save;
    lemma_regs(Reg::Efer);
    let (e, own) = (
        v.efer,
        if b.svme {
            0x1000u64
        } else {
            0
        },
    );
    assert(((e & !0x1000u64) | own) | 0x1000 == e) by (bit_vector)
        requires
            e & 0x1000 != 0,
            own == 0 || own == 0x1000,
    ;
    lemma_regs(Reg::Cr0);
    lemma_regs(Reg::Cr3);
    lemma_regs(Reg::Cr4);
    lemma_regs(Reg::Dr6);
    lemma_regs(Reg::Dr7);
    lemma_regs(Reg::Rflags);
    lemma_regs(Reg::Pat);
    lemma_regs(Reg::GdtrBase);
    lemma_regs(Reg::IdtrBase);
    lemma_regs(Reg::Attributes(Name::Cs));
    lemma_regs(Reg::Attributes(Name::Ss));
    let (x, k) = (v.cs.attributes as u64, b.reserved[1] as u64);
    let a = attributes(x, k);
    assert((a & 0xff) | ((a >> 4) & 0xf00) == x) by (bit_vector)
        requires
            x <= 0xfff,
            a == (x & 0xff) | ((x & 0xf00) << 4) | ((k & 0xf) << 8),
    ;
    let (y, c) = (attributes(v.ss.attributes as u64, b.reserved[2] as u64), v.cpl);
    assert((((y & !0x60u64) | (((c as u64) & 3) << 5)) >> 5) & 3 == c as u64) by (bit_vector)
        requires
            c <= 3,
    ;
}

/// hv-virt's `Processor::lemma_valid_splits`: the entry checks on a canonical block `b` with no
/// injection are the checks on its controls and those on its view's guest state, since the view
/// holds the VMCB's fields that VMRUN's checks on the guest state read (`lemma_view`).
pub proof fn lemma_valid_splits(caps: SvmCaps, b: Block)
    requires
        b.canonical(),
        b.guest().injection is None,
    ensures
        valid(caps, b) == (controls_ok(caps, b) && accepts(caps, b.guest().state())),
{
    let (v, w) = (entered(caps, b), save_of(b.guest().state()));
    lemma_view(b);
    assert(v.control == Control { event_injection: 0, ..v.control });
    assert(w.efer == v.save.efer && w.cr0 == v.save.cr0 && w.cr3 == v.save.cr3 && w.cr4
        == v.save.cr4);
    assert(w.dr6 == v.save.dr6 && w.dr7 == v.save.dr7 && w.rflags == v.save.rflags && w.s_cet
        == v.save.s_cet);
    assert(w.cs.attributes == v.save.cs.attributes && w.g_pat == v.save.g_pat);
}

/// A permission map of `size` bytes from `base`, whose first 4-KByte frame and the frame right after
/// it lie below 2^`width` (`block::spec::maps_ok`), ends below the maximum physical address of a
/// processor whose addresses are at least as wide, as VMRUN checks (`vmrun::map_ok`).
proof fn lemma_map_ok(caps: SvmCaps, base: u64, size: u64, width: u64)
    requires
        size == 0x2000 || size == 0x3000,
        frame_ok(base, width),
        frame_ok((base + size) as u64, width),
        12 <= width <= caps.phys_width <= 52,
    ensures
        map_ok(caps, base, size),
{
    let (pw, end) = (caps.phys_width, (base + size) as u64);
    assert(base < 0x10_0000_0000_0000 && base & !0xfffu64 == base) by (bit_vector)
        requires
            base >> width == 0,
            base & 0xfff == 0,
            width <= 52,
    ;
    assert(end >> pw == 0) by (bit_vector)
        requires
            end >> width == 0,
            width <= pw,
    ;
}

/// The virtual-interrupt word with which block `b` enters sets only bits that hv-hwspec's models
/// cover (`vmrun::vintr_modeled`): V_IRQ, V_IGN_TPR, and V_INTR_MASKING.
proof fn lemma_virtual_interrupt_modeled(b: Block)
    ensures
        virtual_interrupt(b.guest()) & !vintr_modeled() == 0,
{
    let g = b.guest();
    let masking = if g.intercepts.external_interrupt {
        0x100_0000u64
    } else {
        0
    };
    let window = if g.interrupt_window {
        0x10_0100u64
    } else {
        0
    };
    assert(0x100u64 | 0x10_0000u64 == 0x10_0100u64) by (bit_vector);
    assert(virtual_interrupt(g) == masking | window);
    assert(((u64::MAX >> 60u64) & (u64::MAX << 0u64)) | ((u64::MAX >> 55u64) & (u64::MAX << 8u64))
        | ((u64::MAX >> 43u64) & (u64::MAX << 16u64)) | ((u64::MAX >> 39u64) & (u64::MAX << 24u64))
        | ((u64::MAX >> 24u64) & (u64::MAX << 32u64)) == 0xff_011f_010fu64) by (bit_vector);
    assert(vintr_modeled() == 0xff_011f_010fu64);
    assert((masking | window) & !0xff_011f_010fu64 == 0) by (bit_vector)
        requires
            masking == 0 || masking == 0x100_0000,
            window == 0 || window == 0x10_0100,
    ;
}

/// hv-virt's `Processor::lemma_apic_unvirtualized`: block `b` enters with every APIC feature off,
/// on any processor, since each entry writes the virtual-interrupt word and the window's intercepts
/// itself (`entered`): V_INTR_MASKING for a child's block, V_IRQ with V_IGN_TPR and VINTR for an
/// interrupt window, and nothing else.
pub proof fn lemma_apic_unvirtualized(caps: SvmCaps, b: Block)
    ensures
        apic_unvirtualized(entered(caps, b)),
{
    let g = b.guest();
    let masking = if g.intercepts.external_interrupt {
        0x100_0000u64
    } else {
        0
    };
    let window = if g.interrupt_window {
        0x10_0100u64
    } else {
        0
    };
    assert(0x100u64 | 0x10_0000u64 == 0x10_0100u64) by (bit_vector);
    assert(virtual_interrupt(g) == masking | window);
    let vi = masking | window;
    assert(vi & !(0x100_0000u64 | 0x10_0000u64 | 0x100u64) == 0 && (vi & 0x100 != 0 ==> window
        == 0x10_0100 && vi & 0x10_0000 != 0)) by (bit_vector)
        requires
            vi == masking | window,
            masking == 0 || masking == 0x100_0000,
            window == 0 || window == 0x10_0100,
    ;
    if g.interrupt_window {
        let x = vectors(g.intercepts, false);
        let o = cr_intercepts(g.cr0_owned, g.cr4_owned, g.reg(Reg::Cr0), g.reg(Reg::Cr4));
        let iret = if (g.nmi_blocked || g.injection == Some(Injection::Nmi))
            && !b.spec_iret_step() {
            IRET
        } else {
            0
        };
        let smi = flag(b.placement().child, SMI);
        assert(entered(caps, b).control.intercept_misc1 == x.misc1 | o.1 | (VINTR | iret) | smi);
        let (p, i) = (x.misc1 | o.1, iret);
        assert(VINTR == 0x10u32) by (compute_only);
        assert((p | (0x10u32 | i) | smi) & 0x10u32 != 0) by (bit_vector);
    }
}

/// VMRUN's VMCB for block `b` leaves every APIC feature off too, whatever an entry adds to it
/// (`at_vmrun`): it keeps `entered`'s virtual-interrupt word and only adds intercepts.
pub proof fn lemma_apic_unvirtualized_at_vmrun(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
)
    ensures
        apic_unvirtualized(at_vmrun(caps, b, invlpgb, step, asid, tlb)),
{
    lemma_apic_unvirtualized(caps, b);
    let (e, v) = (entered(caps, b), at_vmrun(caps, b, invlpgb, step, asid, tlb));
    assert(v.control.virtual_interrupt == e.control.virtual_interrupt);
    assert(v.control.intercept_misc1 == e.control.intercept_misc1 | step.1);
    let (m, s) = (e.control.intercept_misc1, step.1);
    assert(VINTR == 0x10u32) by (compute_only);
    assert(m & 0x10u32 != 0 ==> (m | s) & 0x10u32 != 0) by (bit_vector);
}

/// hv-virt's `Processor::lemma_controls_ok`, on a processor with capabilities `caps` that has
/// nested paging and ASIDs beyond 0, whose addresses are at least as wide as those of the
/// capabilities that hv-virt sees, `shared`: the controls of a canonical block that hv keeps well
/// formed for `shared` pass, since each entry composes the rest (`entered`). The maps that the block
/// names lie below 2^`shared.phys_width` (`ControlBlock::filter_ok`), which is so at least 12.
pub proof fn lemma_controls_ok(caps: SvmCaps, shared: Shared, b: Block)
    requires
        b.canonical(),
        controls_wf(&b, shared),
        np(caps),
        2 <= caps.nasid,
        shared.phys_width <= caps.phys_width <= 52,
    ensures
        controls_ok(caps, b),
{
    let c = b.page().control;
    let (m, root, w, pw) = (
        vectors(b.guest().intercepts, false).misc2,
        c.nested_cr3,
        shared.phys_width,
        caps.phys_width,
    );
    let io = c.iopm_base_pa;
    assert(add(io, 0x2000) == (io + 0x2000) as u64);
    assert(12 <= w) by (bit_vector)
        requires
            io & 0xfff == 0,
            io >> w == 0,
            add(io, 0x2000) >> w == 0,
    ;
    lemma_map_ok(caps, c.iopm_base_pa, 0x3000, w);
    lemma_map_ok(caps, c.msrpm_base_pa, 0x2000, w);
    // The windows add nothing at 010h, so VMRUN's intercept is the one that each entry sets.
    assert(window_intercepts(b.guest(), b.spec_iret_step()).1 == 0u32);
    assert((((m | 1) | 0u32) as u64) & (1u64 << 0u64) != 0 && 0u64 & (1u64 << 31u64) == 0)
        by (bit_vector);
    assert(0u64 & !1u64 == 0 && 1u64 & !1u64 == 0) by (bit_vector);
    lemma_virtual_interrupt_modeled(b);
    assert(((u64::MAX >> 0u64) & (u64::MAX << 52u64)) | ((u64::MAX >> 52u64) & (u64::MAX << 0u64))
        == 0xfff0_0000_0000_0fffu64) by (bit_vector);
    assert(root & 0xfff0_0000_0000_0fffu64 == 0 && root >> pw == 0) by (bit_vector)
        requires
            root % 4096 == 0,
            root >> w == 0,
            w <= pw,
            pw <= 52,
    ;
}

/// The VMCB with which a valid canonical block `b` enters meets what hv-hwspec's round trip asks
/// of it (`state::proofs::lemma_round_trip`): its CPL field is the CPL that VMRUN gives the guest,
/// and its GDTR and IDTR bases are canonical. So, where the processor's state at the exit is still
/// the one that VMRUN loaded, as `lemma_round_trip` takes it, the exit gives back the guest state
/// that the entry loaded, on the bits that the registers hold (V8). That takes more than an exit
/// before the guest's first instruction: an injected event's delivery changes RIP, RSP, and the
/// CPL before it, and the saved state is defined only as hv-hwspec's `svm::state` says (#1431).
pub proof fn lemma_round_trip_ready(caps: SvmCaps, b: Block)
    requires
        b.canonical(),
        valid(caps, b),
    ensures
        entered(caps, b).save.cpl == vmrun_cpl(entered(caps, b).save),
        canonical(caps, entered(caps, b).save.gdtr.base),
        canonical(caps, entered(caps, b).save.idtr.base),
{
    let (v, w) = (entered(caps, b).save, save_of(b.guest().state()));
    lemma_view(b);
    assert(w.cr0 == v.cr0 && w.rflags == v.rflags && w.efer == v.efer && w.cpl == v.cpl);
}

/// VMRUN's checks pass on the VMCB with which VMRUN enters block `b` (`at_vmrun`) exactly when
/// they pass on `entered`'s, for an ASID `asid` that the processor has and a TLB_CONTROL `tlb` that
/// needs no flush by ASID: the two differ only in intercept vectors other than VMRUN's, which the
/// checks don't read, and in the ASID and TLB_CONTROL, which the checks read only for their range.
pub proof fn lemma_composed_checks(
    caps: SvmCaps,
    b: Block,
    invlpgb: bool,
    step: (u32, u32),
    asid: u32,
    tlb: u8,
)
    requires
        0 < asid < caps.nasid,
        tlb <= 1,
    ensures
        vmrun_checks_pass(caps, at_vmrun(caps, b, invlpgb, step, asid, tlb)) == vmrun_checks_pass(
            caps,
            entered(caps, b),
        ),
{
    let (r, e) = (at_vmrun(caps, b, invlpgb, step, asid, tlb), entered(caps, b));
    assert(r.save == e.save);
    assert(r.control.intercept_misc2 == e.control.intercept_misc2);
}

/// The entry checks on block `b` pass only where those on its controls do (`controls_ok`): those
/// read what the entry checks read, but the injection, and VMRUN's checks accept an EVENTINJ of 0.
pub proof fn lemma_valid_controls(caps: SvmCaps, b: Block)
    requires
        valid(caps, b),
    ensures
        controls_ok(caps, b),
{
    assert(0u64 & (1u64 << 31u64) == 0) by (bit_vector);
}

/// A mode switch (`cr0_switch`) takes CR0 from `o` to `p` and EFER, SVME set, from `ef` to `et`, by
/// an LMSW or a MOV to CR0, with CR3 `cr3`, CR4 `c4`, and CS.L and CS.D `csl` and `csd`. Where
/// VMRUN's checks pass with `o` and `ef` on a processor that supports EFER bits `supp`, LMA among
/// them, long mode if `lm`, and physical addresses of `w` bits, at least 32, they pass with `p` and
/// `et`, if CR3's bits 63:32 are clear wherever the switch leaves long mode: the switch enters long
/// mode only with PAE outside 64-bit code, from a CR3 below 4 GiB, and keeps 64-bit code's mode.
proof fn lemma_switch_bits(
    supp: u64,
    lm: bool,
    w: u64,
    o: u64,
    p: u64,
    ef: u64,
    et: u64,
    cr3: u64,
    c4: u64,
    csl: bool,
    csd: bool,
)
    requires
        ef & !supp == 0 && supp & 0x400 != 0,
        !lm ==> ef & 0x100 == 0 && ef & 0x400 == 0,
        (ef & 0x400 != 0) == (ef & 0x100 != 0 && o & 0x8000_0000 != 0),
        o >> 32 == 0 && (o & 0x2000_0000 != 0 ==> o & 0x4000_0000 != 0),
        if ef & 0x400 != 0 {
            cr3 & 0xfff0_0000_0000_0000 == 0 && cr3 >> w == 0
        } else {
            cr3 >> 32 == 0
        },
        ef & 0x100 != 0 && o & 0x8000_0000 != 0 ==> c4 & 0x20 != 0 && o & 1 != 0 && !(csl && csd),
        c4 & 0x80_0000 != 0 ==> o & 0x1_0000 != 0,
        32 <= w,
        ef & 0x400 != 0 && et & 0x400 == 0 ==> cr3 >> 32 == 0,
        ({
            ||| p & !0xf == o & !0xf && (o & 1 != 0 ==> p & 1 != 0) && et == ef
            ||| {
                &&& p & !0xc005_000f == 0x30
                &&& p & 0x8000_0000 != 0 ==> p & 1 != 0
                &&& c4 & 0x80_0000 != 0 ==> p & 0x1_0000 != 0
                &&& et & !0x400 == ef & !0x400
                &&& (et & 0x400 != 0) == (ef & 0x100 != 0 && p & 0x8000_0000 != 0)
                &&& ef & 0x100 != 0 && o & 0x8000_0000 == 0 && p & 0x8000_0000 != 0 ==> c4 & 0x20
                    != 0 && !csl
            }
        }),
    ensures
        et & !supp == 0,
        !lm ==> et & 0x100 == 0 && et & 0x400 == 0,
        (et & 0x400 != 0) == (et & 0x100 != 0 && p & 0x8000_0000 != 0),
        p >> 32 == 0 && (p & 0x2000_0000 != 0 ==> p & 0x4000_0000 != 0),
        if et & 0x400 != 0 {
            cr3 & 0xfff0_0000_0000_0000 == 0 && cr3 >> w == 0
        } else {
            cr3 >> 32 == 0
        },
        et & 0x100 != 0 && p & 0x8000_0000 != 0 ==> c4 & 0x20 != 0 && p & 1 != 0 && !(csl && csd),
        c4 & 0x80_0000 != 0 ==> p & 0x1_0000 != 0,
{
    if p & !0xf == o & !0xf && (o & 1 != 0 ==> p & 1 != 0) && et == ef {
        assert({
            &&& p >> 32 == 0 && (p & 0x2000_0000 != 0 ==> p & 0x4000_0000 != 0)
            &&& (p & 0x8000_0000 != 0) == (o & 0x8000_0000 != 0)
            &&& (p & 0x1_0000 != 0) == (o & 0x1_0000 != 0)
        }) by (bit_vector)
            requires
                o >> 32 == 0 && (o & 0x2000_0000 != 0 ==> o & 0x4000_0000 != 0),
                p & !0xf == o & !0xf,
        ;
    } else {
        assert(p >> 32 == 0 && p & 0x2000_0000 == 0) by (bit_vector)
            requires
                p & !0xc005_000f == 0x30,
        ;
        assert(et & !supp == 0 && (et & 0x100 != 0) == (ef & 0x100 != 0)) by (bit_vector)
            requires
                et & !0x400 == ef & !0x400,
                ef & !supp == 0,
                supp & 0x400 != 0,
        ;
        if et & 0x400 != 0 && ef & 0x400 == 0 {
            assert(cr3 & 0xfff0_0000_0000_0000 == 0 && cr3 >> w == 0) by (bit_vector)
                requires
                    cr3 >> 32 == 0,
                    32 <= w,
            ;
        }
    }
}

/// hv-virt's `Processor::lemma_cr0_switch` for capabilities that discovery accepts, with physical
/// addresses of at least 36 bits and EFER.LMA supported: the entry checks accept the guest state
/// that a mode switch at CPL 0 leaves (`cr0_switch`) if they accepted the one that it left, and,
/// where it leaves long mode, CR3 is below 4 GiB, which VMRUN's checks, read conservatively, ask
/// for outside long mode (hv-hwspec's `svm::vmrun::cr3_ok`, #2563). The switch keeps the CPL at 0
/// outside virtual-8086 mode, and every segment register as it was (`lemma_switch_bits`).
pub proof fn lemma_cr0_switch(caps: SvmCaps, s: GuestState, t: GuestState)
    requires
        36 <= caps.phys_width && caps.efer_supported & 0x400 != 0,
        accepts(caps, s),
        cr0_switch(s, t),
        (s.reg)(Reg::Efer) & 0x400 != 0 && (t.reg)(Reg::Efer) & 0x400 == 0 ==> (s.reg)(Reg::Cr3)
            >> 32 == 0,
    ensures
        accepts(caps, t),
{
    let (ss, st) = (save_of(s), save_of(t));
    let (f, e) = ((s.reg)(Reg::Efer), (t.reg)(Reg::Efer));
    let (ef, et, a, ss_a, rf) = (
        ss.efer,
        st.efer,
        (s.reg)(Reg::Attributes(Name::Cs)),
        (s.reg)(Reg::Attributes(Name::Ss)),
        (s.reg)(Reg::Rflags),
    );
    let csa = ss.cs.attributes;
    assert({
        &&& 1u64 << 0u64 == 1 && 1u64 << 5u64 == 0x20 && 1u64 << 8u64 == 0x100
        &&& 1u64 << 9u64 == 0x200 && 1u64 << 10u64 == 0x400 && 1u64 << 12u64 == 0x1000
        &&& 1u64 << 16u64 == 0x1_0000 && 1u64 << 17u64 == 0x2_0000 && 1u64 << 23u64 == 0x80_0000
        &&& 1u64 << 29u64 == 0x2000_0000 && 1u64 << 30u64 == 0x4000_0000
        &&& 1u64 << 31u64 == 0x8000_0000
    }) by (bit_vector);
    assert(mask(63, 52) == 0xfff0_0000_0000_0000) by (compute);
    assert({
        &&& (ef & 0x100 != 0) == (f & 0x100 != 0) && (ef & 0x400 != 0) == (f & 0x400 != 0)
        &&& (et & 0x400 != 0) == (e & 0x400 != 0) && ef & 0x1000 != 0 && et & 0x1000 != 0
        &&& e & !0x400 == f & !0x400 ==> et & !0x400 == ef & !0x400 && e & 0x1000 == f & 0x1000
        &&& e == f ==> et == ef
        &&& ((csa as u64) & 0x200 != 0) == (a & 0x2000 != 0)
        &&& ss_a & 0x60 == 0 ==> (ss_a >> 5) & 3 == 0
    }) by (bit_vector)
        requires
            ef == f | 0x1000 && et == e | 0x1000,
            csa == (((a & 0xff) | ((a >> 4) & 0xf00)) as u16),
    ;
    lemma_switch_bits(
        caps.efer_supported,
        caps.long_mode,
        caps.phys_width,
        ss.cr0,
        st.cr0,
        ef,
        et,
        ss.cr3,
        ss.cr4,
        (csa as u64) & 0x200 != 0,
        (csa as u64) & 0x400 != 0,
    );
    assert(save_ok(caps, st));
    assert(st.cpl == vmrun_cpl(st));
    assert forall|n: Name| #[trigger] segment_holds(caps, t, n) by {
        assert(segment_holds(caps, s, n));
    }
}

} // verus!
