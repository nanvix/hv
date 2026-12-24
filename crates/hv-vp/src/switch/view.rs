// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! T6's refinement of the register split (`spec::switched`): what the world switch must load into
//! each register that a child reaches is the value that hv-spec's model of the VP (`Record::view`)
//! gives it. That the processor then holds it, so that the VP runs on its own registers, is for
//! the switch's own contracts to say.
//!
//! The world switch loads each such register from the VP's record (`loaded`):
//! - a VM entry, from the control block's guest state;
//! - the backend and hv's software, the general registers, CR2, DR0 to DR3, and DR6, from the
//!   control block, which holds the registers that the hardware's control structure lacks;
//! - DispatchVp's glue, XCR0 and `SWITCHED_MSRS`, from the record, and the XSAVE components with
//!   XRSTORS from the record's XSAVE area, with the VP's components as the requested-feature
//!   bitmap.
//!
//! `lemma_loaded` shows that each value is the one that the VP's registers in its view give
//! (`hw`). The model leaves two registers out (`modeled`): IA32_SPEC_CTRL, which the backend keeps
//! beside the control block, and IA32_DEBUGCTL, which the control block holds and the ABI doesn't
//! name. Both are the VP's own, which only its runs and hv change.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::regs::{
    IA32_DEBUGCTL, IA32_EFER, IA32_FS_BASE, IA32_GS_BASE, IA32_PAT, IA32_SYSENTER_CS,
    IA32_SYSENTER_EIP, IA32_SYSENTER_ESP, Reg as HwReg, SegmentReg,
};
use hv_partition::ports::vps::TSC;
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::reg_value;
use hv_spec::abi::xsave::{XSAVE_REST, rest};
use hv_spec::prim::Regs;
use hv_spec::state::Event;
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::guest::{CHILD_CR0, Fixed, Owned, Reg, Segment};

use super::spec::*;
use super::*;
use crate::exits::{OWNED_CR0, OWNED_CR4};
use crate::record::Record;
use crate::record::spec::settled;
use crate::vps::regs::Loc;
use crate::vps::regs::spec::{
    area, at, held, loc, names, segment_at, segment_bits, segment_index, table_bits, xmm_bits,
};

verus! {

/// hv's ownership of the CR0 and CR4 bits of a child's VP, as `vps::regs`'s writes, CreateVp's
/// block, and `exits::mov_to_cr0` set it, and as a run keeps it (`hv_virt::guest::spec::ran`):
/// CR0's CD, NW, NE, and PG (`exits::OWNED_CR0`), which the child runs with clear, clear, set
/// where the backend keeps it set (`ControlBlock::fixed`; VMX does) and else as it reads it, and as
/// it reads it (its shadow's PG), and CR4's `exits::OWNED_CR4`, which it reads as 0 and runs with
/// only the backend's fixed bits set (VMX: VMXE).
pub open spec fn hv_owned<B: ControlBlock>(rec: Record<B>) -> bool {
    let g = rec.block.guest();
    &&& g.cr0_owned.mask == OWNED_CR0
    &&& g.reg(Reg::Cr0) == (g.cr0_owned.visible(g.reg(Reg::Cr0)) & !CHILD_CR0) | B::spec_fixed().cr0
    &&& g.cr4_owned == (Owned { mask: OWNED_CR4, shadow: 0 })
    &&& g.reg(Reg::Cr4) & OWNED_CR4 == B::spec_fixed().cr4
}

/// Register `r` is one that hv-spec's model of a VP holds: every register that a child reaches
/// but IA32_SPEC_CTRL and IA32_DEBUGCTL, which the ABI doesn't name.
pub open spec fn modeled(r: HwReg) -> bool {
    r != HwReg::Msr(IA32_SPEC_CTRL) && r != HwReg::Msr(IA32_DEBUGCTL)
}

/// hv-virt's name for hv-hwspec's segment register `s`.
pub open spec fn segment_of(s: SegmentReg) -> Segment {
    match s {
        SegmentReg::Es => Segment::Es,
        SegmentReg::Cs => Segment::Cs,
        SegmentReg::Ss => Segment::Ss,
        SegmentReg::Ds => Segment::Ds,
        SegmentReg::Fs => Segment::Fs,
        SegmentReg::Gs => Segment::Gs,
        SegmentReg::Ldtr => Segment::Ldtr,
        SegmentReg::Tr => Segment::Tr,
    }
}

/// The TLFS name of segment register `s`.
pub open spec fn segment_name(s: Segment) -> nat {
    (name::ES.0 + segment_index(s)) as nat
}

/// The CR0 that a child that reads CR0 as `v` runs with, on a backend that keeps the bits `fixed`
/// set, but CD and NW, which hv clears: the fixed bits set (VMX: NE, which VMX operation needs),
/// and PG as the child reads it.
pub open spec fn cr0_run(v: int, fixed: Fixed) -> int {
    (((v as u64) & !CHILD_CR0) | fixed.cr0) as int
}

/// The CR4 that a child that reads CR4 as `v` runs with, on a backend that keeps the bits `fixed`
/// set: the fixed bits set (VMX: VMXE, which VMX operation needs), and hv's other bits clear.
pub open spec fn cr4_run(v: int, fixed: Fixed) -> int {
    (((v as u64) & !OWNED_CR4) | fixed.cr4) as int
}

/// The place in the record's `msrs` of MSR `index`, one of `SWITCHED_MSRS`.
pub open spec fn msr_slot(index: u32) -> int {
    if index == IA32_STAR {
        0
    } else if index == IA32_LSTAR {
        1
    } else if index == IA32_CSTAR {
        2
    } else if index == IA32_FMASK {
        3
    } else if index == IA32_KERNEL_GS_BASE {
        4
    } else if index == IA32_TSC_AUX {
        5
    } else {
        6
    }
}

/// The TLFS name of MSR `index`, one that a child reaches and the model holds. The FS and GS
/// bases are parts of their segment registers.
pub open spec fn msr_name(index: u32) -> nat {
    if index == IA32_FS_BASE {
        segment_name(Segment::Fs)
    } else if index == IA32_GS_BASE {
        segment_name(Segment::Gs)
    } else if index == IA32_SYSENTER_CS {
        name::SYSENTER_CS.0 as nat
    } else if index == IA32_SYSENTER_EIP {
        name::SYSENTER_EIP.0 as nat
    } else if index == IA32_SYSENTER_ESP {
        name::SYSENTER_ESP.0 as nat
    } else if index == IA32_PAT {
        name::PAT.0 as nat
    } else if index == IA32_EFER {
        name::EFER.0 as nat
    } else if index == IA32_STAR {
        name::STAR.0 as nat
    } else if index == IA32_LSTAR {
        name::LSTAR.0 as nat
    } else if index == IA32_CSTAR {
        name::CSTAR.0 as nat
    } else if index == IA32_FMASK {
        name::SFMASK.0 as nat
    } else if index == IA32_KERNEL_GS_BASE {
        name::KERNEL_GS_BASE.0 as nat
    } else if index == IA32_TSC_AUX {
        name::TSC_AUX.0 as nat
    } else {
        name::XSS.0 as nat
    }
}

/// The values that hardware register `r`, one that a child reaches and the model holds, has
/// while a child's VP whose registers are `regs` runs, on a backend that keeps the bits `fixed`
/// set. They're the TLFS values of the registers that hold it:
/// - CR0 and CR4 as the child runs with them (`cr0_run`, `cr4_run`);
/// - the FS and GS bases' segment registers;
/// - for an XSAVE component, the XSAVE state, which XRSTORS loads as a whole: `XSAVE_REST`, then
///   XMM0 to XMM15.
pub open spec fn hw(regs: Regs, r: HwReg, fixed: Fixed) -> Seq<int> {
    match r {
        HwReg::Gpr(n) => seq![reg_value(regs, (name::RAX.0 + n) as nat)],
        HwReg::Rip => seq![reg_value(regs, name::RIP.0 as nat)],
        HwReg::Rflags => seq![reg_value(regs, name::RFLAGS.0 as nat)],
        HwReg::Cr0 => seq![cr0_run(reg_value(regs, name::CR0.0 as nat), fixed)],
        HwReg::Cr2 => seq![reg_value(regs, name::CR2.0 as nat)],
        HwReg::Cr3 => seq![reg_value(regs, name::CR3.0 as nat)],
        HwReg::Cr4 => seq![cr4_run(reg_value(regs, name::CR4.0 as nat), fixed)],
        HwReg::Dr(n) => seq![
            reg_value(
                regs,
                if n < 4 {
                    (name::DR0.0 + n) as nat
                } else {
                    name::DR6.0 as nat
                },
            ),
        ],
        HwReg::Dr7 => seq![reg_value(regs, name::DR7.0 as nat)],
        HwReg::Segment(s) => seq![reg_value(regs, segment_name(segment_of(s)))],
        HwReg::Gdtr => seq![reg_value(regs, name::GDTR.0 as nat)],
        HwReg::Idtr => seq![reg_value(regs, name::IDTR.0 as nat)],
        HwReg::Xcr0 => seq![reg_value(regs, name::XFEM.0 as nat)],
        HwReg::Xstate(_) => seq![reg_value(regs, XSAVE_REST)] + Seq::new(
            16,
            |k: int| reg_value(regs, (name::XMM0.0 + k) as nat),
        ),
        HwReg::Msr(index) => seq![reg_value(regs, msr_name(index))],
        _ => seq![],
    }
}

/// The TLFS value of segment register `s` in guest state `g`.
pub open spec fn segment_value(g: hv_virt::guest::spec::Guest, s: Segment) -> int {
    segment_bits(
        g.reg(Reg::Base(s)),
        g.reg(Reg::Limit(s)),
        g.reg(Reg::Selector(s)),
        g.reg(Reg::Attributes(s)),
    ) as int
}

/// The values that the world switch loads into hardware register `r`, one that a child reaches,
/// from record `rec` for its VP's runs (`spec::switched`), in `hw`'s format. IA32_SPEC_CTRL has
/// none here: the backend keeps it beside the control block, outside hv-virt's view of it.
pub open spec fn loaded<B: ControlBlock>(rec: Record<B>, r: HwReg) -> Seq<int> {
    let g = rec.block.guest();
    match r {
        HwReg::Gpr(n) => seq![g.reg(Reg::Gpr(n)) as int],
        HwReg::Rip => seq![g.reg(Reg::Rip) as int],
        HwReg::Rflags => seq![g.reg(Reg::Rflags) as int],
        HwReg::Cr0 => seq![(g.reg(Reg::Cr0) & !CHILD_CR0) as int],
        HwReg::Cr2 => seq![g.reg(Reg::Cr2) as int],
        HwReg::Cr3 => seq![g.reg(Reg::Cr3) as int],
        HwReg::Cr4 => seq![g.reg(Reg::Cr4) as int],
        HwReg::Dr(n) => seq![
            g.reg(
                if n < 4 {
                    Reg::Dr(n)
                } else {
                    Reg::Dr6
                },
            ) as int,
        ],
        HwReg::Dr7 => seq![g.reg(Reg::Dr7) as int],
        HwReg::Segment(s) => seq![segment_value(g, segment_of(s))],
        HwReg::Gdtr => seq![table_bits(g.reg(Reg::GdtrBase), g.reg(Reg::GdtrLimit)) as int],
        HwReg::Idtr => seq![table_bits(g.reg(Reg::IdtrBase), g.reg(Reg::IdtrLimit)) as int],
        HwReg::Xcr0 => seq![rec.xcr0 as int],
        HwReg::Xstate(_) => seq![rest(rec.limits.features, area(rec)) as int] + Seq::new(
            16,
            |k: int| xmm_bits(area(rec), k) as int,
        ),
        HwReg::Msr(index) => if index == IA32_FS_BASE {
            seq![segment_value(g, Segment::Fs)]
        } else if index == IA32_GS_BASE {
            seq![segment_value(g, Segment::Gs)]
        } else if index == IA32_SYSENTER_CS {
            seq![g.reg(Reg::SysenterCs) as int]
        } else if index == IA32_SYSENTER_EIP {
            seq![g.reg(Reg::SysenterEip) as int]
        } else if index == IA32_SYSENTER_ESP {
            seq![g.reg(Reg::SysenterEsp) as int]
        } else if index == IA32_PAT {
            seq![g.reg(Reg::Pat) as int]
        } else if index == IA32_EFER {
            seq![g.reg(Reg::Efer) as int]
        } else if index == IA32_DEBUGCTL {
            seq![g.reg(Reg::DebugCtl) as int]
        } else if software_msr(index) {
            seq![rec.msrs[msr_slot(index)] as int]
        } else {
            seq![]
        },
        _ => seq![],
    }
}

/// The view of record `rec` holds its register `id`, as the record has it.
pub proof fn lemma_held<B: ControlBlock>(rec: Record<B>, events: Set<Event>, id: nat)
    requires
        known_register(id),
        id != TSC,
    ensures
        reg_value(rec.view(events).regs, id) == at(rec, loc(id)),
{
    assert(names().contains(id));
    assert(rec.view(events).regs == held(rec, rec.limits.features));
}

/// hv owns the CR0 and CR4 bits of a child's VP as `hv_owned` says: the record's invariant
/// (`Record::wf`) says which bits, and a settled block what they hold (`record::spec::settled`,
/// `determined`). Every parked record has both (`Record::parkable`, as a checkable block is
/// settled), and a run keeps both at each of its entries, where it may have planned an injection.
pub proof fn lemma_hv_owned<B: ControlBlock>(rec: Record<B>, caps: Caps)
    requires
        rec.wf(),
        settled(rec.block, caps),
    ensures
        hv_owned(rec),
{
    B::lemma_fixed();
    let (cr4, f4) = (rec.block.guest().reg(Reg::Cr4), B::spec_fixed().cr4);
    assert(OWNED_CR4 == 0x1_0388_6000) by (compute_only);
    assert(cr4 & 0x1_0388_6000u64 == f4) by (bit_vector)
        requires
            cr4 == (((cr4 & !0x1_0388_6000u64) | (0u64 & 0x1_0388_6000u64)) & !0x1_0388_6000u64)
                | f4,
            f4 & !0x2000u64 == 0,
    ;
}

/// What CR0 and CR4 read as, under hv's ownership, gives the values that the child runs with.
proof fn lemma_owned_crs<B: ControlBlock>(rec: Record<B>)
    requires
        hv_owned(rec),
    ensures
        cr0_run(at(rec, Loc::Cr0), B::spec_fixed()) == (rec.block.guest().reg(Reg::Cr0)
            & !CHILD_CR0) as int,
        cr4_run(at(rec, Loc::Cr4), B::spec_fixed()) == rec.block.guest().reg(Reg::Cr4) as int,
{
    let g = rec.block.guest();
    let (cr0, cr4, f) = (g.reg(Reg::Cr0), g.reg(Reg::Cr4), B::spec_fixed());
    let (vis, f0, f4) = (g.cr0_owned.visible(cr0), f.cr0, f.cr4);
    B::lemma_fixed();
    assert(CHILD_CR0 == 0x6000_0000 && OWNED_CR4 == 0x1_0388_6000) by (compute_only);
    assert((vis & !0x6000_0000u64) | f0 == cr0 & !0x6000_0000u64) by (bit_vector)
        requires
            cr0 == (vis & !0x6000_0000u64) | f0,
            f0 & !0x20u64 == 0,
    ;
    assert((((cr4 & !0x1_0388_6000u64) | (0u64 & 0x1_0388_6000u64)) & !0x1_0388_6000u64) | f4
        == cr4) by (bit_vector)
        requires
            cr4 & 0x1_0388_6000u64 == f4,
            f4 & !0x2000u64 == 0,
    ;
}

/// A segment register's TLFS name is where the record holds it.
pub proof fn lemma_segment_name(s: Segment)
    ensures
        loc(segment_name(s)) == Loc::Segment(s),
{
    match s {
        Segment::Es => assert(segment_at(0) == s),
        Segment::Cs => assert(segment_at(1) == s),
        Segment::Ss => assert(segment_at(2) == s),
        Segment::Ds => assert(segment_at(3) == s),
        Segment::Fs => assert(segment_at(4) == s),
        Segment::Gs => assert(segment_at(5) == s),
        Segment::Ldtr => assert(segment_at(6) == s),
        Segment::Tr => assert(segment_at(7) == s),
    }
}

/// What the world switch must load into each register that a child reaches and the model holds is
/// the value that the VP's registers in its view give it (T6): the switch loads it from the VP's
/// record, and the view reads it there. CR0 and CR4 read as the child reads them, and hv's
/// ownership fixes the bits that it doesn't read. The model doesn't hold IA32_SPEC_CTRL, so whether
/// hv switches it doesn't matter here: `reachable` takes the case where it does, which reaches the
/// most.
pub proof fn lemma_loaded<B: ControlBlock>(rec: Record<B>, caps: Caps, events: Set<Event>, r: HwReg)
    requires
        rec.wf(),
        settled(rec.block, caps),
        reachable(r, true),
        modeled(r),
    ensures
        loaded(rec, r) == hw(rec.view(events).regs, r, B::spec_fixed()),
{
    let regs = rec.view(events).regs;
    lemma_hv_owned(rec, caps);
    match r {
        HwReg::Gpr(n) => lemma_held(rec, events, (name::RAX.0 + n) as nat),
        HwReg::Rip => lemma_held(rec, events, name::RIP.0 as nat),
        HwReg::Rflags => lemma_held(rec, events, name::RFLAGS.0 as nat),
        HwReg::Cr0 => {
            lemma_held(rec, events, name::CR0.0 as nat);
            lemma_owned_crs(rec);
        },
        HwReg::Cr2 => lemma_held(rec, events, name::CR2.0 as nat),
        HwReg::Cr3 => lemma_held(rec, events, name::CR3.0 as nat),
        HwReg::Cr4 => {
            lemma_held(rec, events, name::CR4.0 as nat);
            lemma_owned_crs(rec);
        },
        HwReg::Dr(n) => if n < 4 {
            lemma_held(rec, events, (name::DR0.0 + n) as nat);
        } else {
            lemma_held(rec, events, name::DR6.0 as nat);
        },
        HwReg::Dr7 => lemma_held(rec, events, name::DR7.0 as nat),
        HwReg::Segment(s) => {
            lemma_held(rec, events, segment_name(segment_of(s)));
            lemma_segment_name(segment_of(s));
        },
        HwReg::Gdtr => lemma_held(rec, events, name::GDTR.0 as nat),
        HwReg::Idtr => lemma_held(rec, events, name::IDTR.0 as nat),
        HwReg::Xcr0 => lemma_held(rec, events, name::XFEM.0 as nat),
        HwReg::Xstate(_) => {
            assert(names().contains(XSAVE_REST));
            assert(regs == held(rec, rec.limits.features));
            assert forall|k: int| 0 <= k < 16 implies #[trigger] reg_value(
                regs,
                (name::XMM0.0 + k) as nat,
            ) == xmm_bits(area(rec), k) as int by {
                lemma_held(rec, events, (name::XMM0.0 + k) as nat);
            }
            assert(loaded(rec, r) =~= hw(regs, r, B::spec_fixed()));
        },
        HwReg::Msr(index) => {
            lemma_held(rec, events, msr_name(index));
            if index == IA32_FS_BASE {
                lemma_segment_name(Segment::Fs);
            } else if index == IA32_GS_BASE {
                lemma_segment_name(Segment::Gs);
            } else if software_msr(index) {
                assert(loc(msr_name(index)) == Loc::Msr(msr_slot(index) as usize));
            }
        },
        _ => {},
    }
}

} // verus!
