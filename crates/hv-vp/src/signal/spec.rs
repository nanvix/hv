// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What INIT and SIPI do to a root vCPU's guest state, and what a CPU does with the signals that
//! its root vCPU got.

use vstd::prelude::*;

use hv_hwspec::init::Value;
use hv_hwspec::regs::{self, Reg as HwReg, SegmentReg};
use hv_partition::root::cr::spec::{actual_cr0, actual_cr4, visible_cr4};
use hv_partition::root::cr::{CR0_NE, CR4_VMXE};
use hv_virt::event::Plan;
use hv_virt::guest::spec::{Guest, real_mode};
use hv_virt::guest::{Activity, Fixed, Reg, Segment};
use hv_virt::signal::ApSignal;

use super::*;

verus! {

/// `g` with segment register `s` set to these parts.
pub open spec fn with_segment(
    g: Guest,
    s: Segment,
    selector: u64,
    base: u64,
    limit: u64,
    attributes: u64,
) -> Guest {
    g.with_reg(Reg::Selector(s), selector).with_reg(Reg::Base(s), base).with_reg(
        Reg::Limit(s),
        limit,
    ).with_reg(Reg::Attributes(s), attributes)
}

/// The general registers after INIT: EDX holds the processor's signature, and the others are 0.
pub open spec fn init_gprs(g: Guest, signature: u32) -> Guest {
    g.with_reg(Reg::Gpr(0), 0).with_reg(Reg::Gpr(1), 0).with_reg(
        Reg::Gpr(2),
        signature as u64,
    ).with_reg(Reg::Gpr(3), 0).with_reg(Reg::Gpr(4), 0).with_reg(Reg::Gpr(5), 0).with_reg(
        Reg::Gpr(6),
        0,
    ).with_reg(Reg::Gpr(7), 0).with_reg(Reg::Gpr(8), 0).with_reg(Reg::Gpr(9), 0).with_reg(
        Reg::Gpr(10),
        0,
    ).with_reg(Reg::Gpr(11), 0).with_reg(Reg::Gpr(12), 0).with_reg(Reg::Gpr(13), 0).with_reg(
        Reg::Gpr(14),
        0,
    ).with_reg(Reg::Gpr(15), 0)
}

impl Init {
    /// What hv-virt's `real_mode` and the root's CR policy take: the backend fixes no CR4 bit but
    /// VMXE (hv-virt's `ControlBlock::lemma_fixed`, `proofs::lemma_init_wf`), and CS's attributes
    /// are 93H or 9BH.
    pub open spec fn wf(self) -> bool {
        &&& self.cr4 == CR4_VMXE || self.cr4 == 0
        &&& self.cs == SEGMENT_ATTRIBUTES || self.cs == CODE_ATTRIBUTES
    }
}

/// RIP, RFLAGS, and the control and debug registers after INIT: RIP FFF0H, RFLAGS 2, CR0 with
/// ET and the old CD and NW, CR2 to CR4 0, DR0 to DR3 0, DR6 FFFF_0FF0H, DR7 400H, no pending
/// debug exceptions, and IA32_EFER 0, as the root sees them. The control block holds the CR0 and
/// CR4 that the root runs with, which also have NE, and the CR4 bits that its backend fixes
/// (`i.cr4`).
pub open spec fn init_control(g: Guest, i: Init) -> Guest {
    g.with_reg(Reg::Rip, 0xfff0).with_reg(Reg::Rflags, 2).with_reg(
        Reg::Cr0,
        actual_cr0(0x10 | (g.reg(Reg::Cr0) & CR0_CACHE)),
    ).with_reg(Reg::Cr2, 0).with_reg(Reg::Cr3, 0).with_reg(Reg::Cr4, actual_cr4(0, i.cr4)).with_reg(
        Reg::Dr(0),
        0,
    ).with_reg(Reg::Dr(1), 0).with_reg(Reg::Dr(2), 0).with_reg(Reg::Dr(3), 0).with_reg(
        Reg::Dr6,
        0xffff_0ff0,
    ).with_reg(Reg::Dr7, 0x400).with_reg(Reg::PendingDebug, 0).with_reg(Reg::Efer, 0)
}

/// The segment and descriptor-table registers after INIT: CS F000H with base FFFF_0000H and the
/// attributes `i.cs`, the other segments 0 with base 0, all with limit FFFFH, and GDTR and IDTR
/// with base 0 and limit FFFFH.
pub open spec fn init_segments(g: Guest, i: Init) -> Guest {
    let g = with_segment(g, Segment::Cs, 0xf000, 0xffff_0000, 0xffff, i.cs);
    let g = with_segment(g, Segment::Ss, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    let g = with_segment(g, Segment::Ds, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    let g = with_segment(g, Segment::Es, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    let g = with_segment(g, Segment::Fs, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    let g = with_segment(g, Segment::Gs, 0, 0, 0xffff, SEGMENT_ATTRIBUTES);
    let g = with_segment(g, Segment::Ldtr, 0, 0, 0xffff, LDTR_ATTRIBUTES);
    let g = with_segment(g, Segment::Tr, 0, 0, 0xffff, TR_ATTRIBUTES);
    g.with_reg(Reg::GdtrBase, 0).with_reg(Reg::GdtrLimit, 0xffff).with_reg(
        Reg::IdtrBase,
        0,
    ).with_reg(Reg::IdtrLimit, 0xffff)
}

/// A vCPU's guest state after INIT, on a processor whose signature is `signature`, with what its
/// backend decides, `i`: the INIT state, waiting for a SIPI, with nothing in delivery and nothing
/// blocked. INIT keeps the other state, such as hv's intercepts and the vCPU's translation.
pub open spec fn after_init(g: Guest, signature: u32, i: Init) -> Guest {
    let r = init_segments(init_control(init_gprs(g, signature), i), i);
    Guest { activity: Activity::WaitForSipi, shadow: false, nmi_blocked: false, ..r }.with_plan(
        Plan { inject: None, interrupt_window: false, nmi_window: false },
    )
}

/// A vCPU's guest state after a SIPI with `vector`, with what its backend decides, `i`: a vCPU that
/// waits for one starts in real mode at physical address `vector << 12`, and any other ignores it.
pub open spec fn after_sipi(g: Guest, vector: u8, i: Init) -> Guest {
    if g.activity is WaitForSipi {
        let page = vector as u64;
        let s = with_segment(g, Segment::Cs, page << 8u64, page << 12u64, 0xffff, i.cs);
        Guest { activity: Activity::Active, ..s.with_reg(Reg::Rip, 0) }
    } else {
        g
    }
}

/// A root AP's vCPU after signal `s`.
pub open spec fn step(g: Guest, s: ApSignal, signature: u32, i: Init) -> Guest {
    match s {
        ApSignal::Init => after_init(g, signature, i),
        ApSignal::Sipi { vector } => after_sipi(g, vector, i),
    }
}

/// A root AP's vCPU after the signals `signals`, in order, with no instruction in between.
pub open spec fn run(g: Guest, signals: Seq<ApSignal>, signature: u32, i: Init) -> Guest
    decreases signals.len(),
{
    if signals.len() == 0 {
        g
    } else {
        step(run(g, signals.drop_last(), signature, i), signals.last(), signature, i)
    }
}

/// What a latch holds after the signals `signals`, from no signals.
pub open spec fn summary(signals: Seq<ApSignal>) -> Pending
    decreases signals.len(),
{
    if signals.len() == 0 {
        Pending::NONE
    } else {
        summary(signals.drop_last()).then(signals.last())
    }
}

/// A root AP's vCPU after `apply` applies `p`: INIT if `p` has one, then the SIPI if it has one.
pub open spec fn applied(g: Guest, p: Pending, signature: u32, i: Init) -> Guest {
    let g = if p.init {
        after_init(g, signature, i)
    } else {
        g
    };
    match p.sipi {
        Some(vector) => after_sipi(g, vector, i),
        None => g,
    }
}

/// What a CPU does once it has applied `p` to its root vCPU, whose state is `g`.
pub open spec fn next(g: Guest, bsp: bool, p: Pending, signature: u32, i: Init) -> Next {
    if bsp && p.init {
        Next::Reset
    } else if applied(g, p, signature, i).activity is WaitForSipi {
        Next::Park
    } else {
        Next::Enter
    }
}

/// The bits that a root vCPU's actual CR0 and CR4 keep set (`actual_cr0`, `actual_cr4`): CR0.NE on
/// every backend, which VMX fixes to 1 and hv's root CR policy keeps set under SVM too, and which
/// the root sees, since its read shadow keeps it set; and the CR4 bits that its backend fixes,
/// `i.cr4`, VMXE under VMX, which hv owns, so the root reads it clear. IA32_EFER has none.
pub open spec fn root_fixed(i: Init) -> Fixed {
    Fixed { cr0: CR0_NE, cr4: i.cr4, efer: 0 }
}

/// A root vCPU that INIT left waiting for its SIPI: in real mode as hv-virt's `real_mode` says,
/// but waiting.
pub open spec fn waiting(g: Guest, i: Init) -> bool {
    &&& g.activity is WaitForSipi
    &&& real_mode(Guest { activity: Activity::Active, ..g }, root_fixed(i))
}

/// The control-block segment register for hv-hwspec's segment register `s`.
pub open spec fn segment(s: SegmentReg) -> Segment {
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

/// The value in `g` of hv-hwspec's register `r` as the root sees it, for the registers that a
/// control block holds: CR4 through its read shadow. The others (CR8, XCR0, the XSAVE state, the
/// shadow-stack pointer, and the other MSRs) live outside it: INIT keeps them, except CR8, the
/// TPR, which `Local::init` clears in the APIC, and MPX's state, which the root never has.
pub open spec fn value(g: Guest, r: HwReg) -> Option<Value> {
    match r {
        HwReg::Gpr(n) => if n < 16 {
            Some(Value::Bits(g.reg(Reg::Gpr(n))))
        } else {
            None
        },
        HwReg::Rip => Some(Value::Bits(g.reg(Reg::Rip))),
        HwReg::Rflags => Some(Value::Bits(g.reg(Reg::Rflags))),
        HwReg::Cr0 => Some(Value::Bits(g.reg(Reg::Cr0) & !CR0_CACHE)),
        HwReg::Cr0CacheControl => Some(Value::Bits(g.reg(Reg::Cr0) & CR0_CACHE)),
        HwReg::Cr2 => Some(Value::Bits(g.reg(Reg::Cr2))),
        HwReg::Cr3 => Some(Value::Bits(g.reg(Reg::Cr3))),
        HwReg::Cr4 => Some(Value::Bits(visible_cr4(g.reg(Reg::Cr4)))),
        HwReg::Dr(n) => if n < 4 {
            Some(Value::Bits(g.reg(Reg::Dr(n))))
        } else if n == 6 {
            Some(Value::Bits(g.reg(Reg::Dr6)))
        } else {
            None
        },
        HwReg::Dr7 => Some(Value::Bits(g.reg(Reg::Dr7))),
        HwReg::Segment(s) => Some(
            Value::Segment {
                selector: g.reg(Reg::Selector(segment(s))) as u16,
                base: g.reg(Reg::Base(segment(s))),
                limit: g.reg(Reg::Limit(segment(s))) as u32,
                attributes: g.reg(Reg::Attributes(segment(s))) as u32,
            },
        ),
        HwReg::Gdtr => Some(
            Value::Table { base: g.reg(Reg::GdtrBase), limit: g.reg(Reg::GdtrLimit) as u32 },
        ),
        HwReg::Idtr => Some(
            Value::Table { base: g.reg(Reg::IdtrBase), limit: g.reg(Reg::IdtrLimit) as u32 },
        ),
        HwReg::Msr(index) => msr(g, index),
        _ => None,
    }
}

/// The value in `g` of MSR `index`, for the MSRs that a control block holds.
pub open spec fn msr(g: Guest, index: u32) -> Option<Value> {
    if index == regs::IA32_EFER {
        Some(Value::Bits(g.reg(Reg::Efer)))
    } else if index == regs::IA32_PAT {
        Some(Value::Bits(g.reg(Reg::Pat)))
    } else if index == regs::IA32_DEBUGCTL {
        Some(Value::Bits(g.reg(Reg::DebugCtl)))
    } else if index == regs::IA32_SYSENTER_CS {
        Some(Value::Bits(g.reg(Reg::SysenterCs)))
    } else if index == regs::IA32_SYSENTER_ESP {
        Some(Value::Bits(g.reg(Reg::SysenterEsp)))
    } else if index == regs::IA32_SYSENTER_EIP {
        Some(Value::Bits(g.reg(Reg::SysenterEip)))
    } else if index == regs::IA32_FS_BASE {
        Some(Value::Bits(g.reg(Reg::Base(Segment::Fs))))
    } else if index == regs::IA32_GS_BASE {
        Some(Value::Bits(g.reg(Reg::Base(Segment::Gs))))
    } else {
        None
    }
}

} // verus!
