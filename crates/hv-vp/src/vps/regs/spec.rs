// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::register::interrupt_state;
use hv_abi_verus::register::register_name as name;
use hv_hwspec::lapic::cr8_from_tpr;
use hv_partition::ports::spec::stage_b;
use hv_partition::ports::vps::TSC;
use hv_spec::abi::apic::{apic_names, vlapic_names, written_regs};
use hv_spec::abi::decode::vp::known_register;
use hv_spec::abi::decode::{le_u64, le_u128};
use hv_spec::abi::registers::pending_external;
use hv_spec::abi::xsave::{XSAVE_REST, mxcsr_byte, mxcsr_init, rest};
use hv_spec::abi::{reg, reg_value};
use hv_spec::prim::{RegId, Regs};
use hv_spec::state::{Activity, Event, RunState, Vp};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Caps;
use hv_virt::event::Injection;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};

use super::super::xsave::spec::mxcsr_loaded;
use super::Loc;
use crate::apic::history::LocalView;
use crate::apic::regs::fold::lemma_side_class;
use crate::apic::regs::setup::lemma_names;
use crate::apic::regs::spec::{side_name, side_regs, tpr_class};
use crate::exits::OWNED_CR4;
use crate::record::Record;
use crate::record::spec::{child_exits, determined};

verus! {

/// The view of a new VP with run page `run_page`, whose record `regs::build` made: idle and
/// active, in its reset state, with nothing pending, an empty CPUID table, and no window request.
pub open spec fn reset_vp(run_page: [u64; 2]) -> Vp {
    Vp {
        run: RunState::Idle,
        activity: Activity::Active,
        regs: Map::empty(),
        events: Set::empty(),
        cpuid: Map::empty(),
        run_page: set![run_page[0] as nat, run_page[1] as nat],
        window: false,
    }
}

/// The view of a new VP, VP `index` of its partition, with run page `run_page`: `reset_vp`'s, and
/// in a stage B partition (`apic`), the defaults of its APIC's base and ID too, as hv-spec's
/// CreateVp gives them (`abi::apic::defaults`).
pub open spec fn new_vp(run_page: [u64; 2], apic: bool, index: nat) -> Vp {
    Vp {
        regs: if apic {
            hv_spec::abi::apic::defaults(index)
        } else {
            Map::empty()
        },
        ..reset_vp(run_page)
    }
}

/// The bytes of record `rec`'s XSAVE area.
pub open spec fn area<B>(rec: Record<B>) -> Seq<u8> {
    rec.xsave_perm@.value()@
}

/// The segment register `k` places after ES in the TLFS order: ES, CS, SS, DS, FS, GS, LDTR, and
/// TR.
pub open spec fn segment_at(k: int) -> Segment {
    if k == 0 {
        Segment::Es
    } else if k == 1 {
        Segment::Cs
    } else if k == 2 {
        Segment::Ss
    } else if k == 3 {
        Segment::Ds
    } else if k == 4 {
        Segment::Fs
    } else if k == 5 {
        Segment::Gs
    } else if k == 6 {
        Segment::Ldtr
    } else {
        Segment::Tr
    }
}

/// Where a VP's record holds register `n`, by its TLFS name (`regs::locate`). The registers that
/// v0 holds at zero, and the names that it doesn't know, are nowhere (`Loc::Zero`).
pub open spec fn loc(n: nat) -> Loc {
    if n == name::CR0.0 {
        Loc::Cr0
    } else if n == name::CR4.0 {
        Loc::Cr4
    } else if name::RAX.0 <= n <= name::R15.0 {
        Loc::Block(Reg::Gpr((n - name::RAX.0) as u8))
    } else if n == name::RIP.0 {
        Loc::Block(Reg::Rip)
    } else if n == name::RFLAGS.0 {
        Loc::Block(Reg::Rflags)
    } else if n == name::CR2.0 {
        Loc::Block(Reg::Cr2)
    } else if n == name::CR3.0 {
        Loc::Block(Reg::Cr3)
    } else if name::DR0.0 <= n <= name::DR3.0 {
        Loc::Block(Reg::Dr((n - name::DR0.0) as u8))
    } else if n == name::DR6.0 {
        Loc::Block(Reg::Dr6)
    } else if n == name::DR7.0 {
        Loc::Block(Reg::Dr7)
    } else if n == name::EFER.0 {
        Loc::Block(Reg::Efer)
    } else if n == name::PAT.0 {
        Loc::Block(Reg::Pat)
    } else if n == name::SYSENTER_CS.0 {
        Loc::Block(Reg::SysenterCs)
    } else if n == name::SYSENTER_EIP.0 {
        Loc::Block(Reg::SysenterEip)
    } else if n == name::SYSENTER_ESP.0 {
        Loc::Block(Reg::SysenterEsp)
    } else if n == name::PENDING_DEBUG_EXCEPTION.0 {
        Loc::Block(Reg::PendingDebug)
    } else if name::ES.0 <= n <= name::TR.0 {
        Loc::Segment(segment_at(n - name::ES.0))
    } else if n == name::IDTR.0 {
        Loc::Table(false)
    } else if n == name::GDTR.0 {
        Loc::Table(true)
    } else if n == name::INTERRUPT_STATE.0 {
        Loc::Interrupt
    } else if n == name::STAR.0 {
        Loc::Msr(0)
    } else if n == name::LSTAR.0 {
        Loc::Msr(1)
    } else if n == name::CSTAR.0 {
        Loc::Msr(2)
    } else if n == name::SFMASK.0 {
        Loc::Msr(3)
    } else if n == name::KERNEL_GS_BASE.0 {
        Loc::Msr(4)
    } else if n == name::TSC_AUX.0 {
        Loc::Msr(5)
    } else if n == name::XSS.0 {
        Loc::Msr(6)
    } else if n == name::MTRR_DEF_TYPE.0 {
        Loc::Mtrr(0)
    } else if name::MTRR_PHYS_BASE0.0 <= n <= name::MTRR_PHYS_BASE0.0 + 7 {
        Loc::Mtrr((1 + n - name::MTRR_PHYS_BASE0.0) as usize)
    } else if name::MTRR_PHYS_MASK0.0 <= n <= name::MTRR_PHYS_MASK0.0 + 7 {
        Loc::Mtrr((9 + n - name::MTRR_PHYS_MASK0.0) as usize)
    } else if name::MTRR_FIX64K_00000.0 <= n <= name::MTRR_FIX64K_00000.0 + 10 {
        Loc::Mtrr((17 + n - name::MTRR_FIX64K_00000.0) as usize)
    } else if name::XMM0.0 <= n <= name::XMM0.0 + 15 {
        Loc::Xmm((n - name::XMM0.0) as usize)
    } else if n == name::CR8.0 {
        Loc::Cr8
    } else if n == name::XFEM.0 {
        Loc::Xcr0
    } else if n == name::PENDING_INTERRUPTION.0 {
        Loc::Pending
    } else if n == name::PENDING_EVENT0.0 {
        Loc::Event
    } else {
        Loc::Zero
    }
}

/// The control block's registers that `Loc::Block` names: the general registers, RIP, RFLAGS,
/// CR2, CR3, the debug registers, the pending debug exceptions, EFER, PAT, and the SYSENTER MSRs,
/// but none that another kind of place reaches.
pub open spec fn plain(r: Reg) -> bool {
    match r {
        Reg::Gpr(k) => k < 16,
        Reg::Dr(k) => k < 4,
        Reg::Rip
        | Reg::Rflags
        | Reg::Cr2
        | Reg::Cr3
        | Reg::Dr6
        | Reg::Dr7
        | Reg::PendingDebug
        | Reg::Efer
        | Reg::Pat
        | Reg::SysenterCs
        | Reg::SysenterEip
        | Reg::SysenterEsp => true,
        _ => false,
    }
}

/// `l` is a place where `loc` puts some register.
pub open spec fn placed(l: Loc) -> bool {
    match l {
        Loc::Block(r) => plain(r),
        Loc::Msr(k) => k < 7,
        Loc::Mtrr(k) => k < 28,
        Loc::Xmm(k) => k < 16,
        _ => true,
    }
}

/// The attributes of segment register `s` in the reset state (Intel SDM Vol. 3A, Table 10-1):
/// present and accessed, a read/write data segment, but CS, a read/execute code segment, LDTR, an
/// LDT, and TR, a busy 32-bit TSS.
pub open spec fn reset_attributes(s: Segment) -> u64 {
    match s {
        Segment::Cs => 0x9b,
        Segment::Ldtr => 0x82,
        Segment::Tr => 0x8b,
        _ => 0x93,
    }
}

/// The control block's register `r` in the reset state (Intel SDM Vol. 3A, Table 10-1): RIP at the
/// reset vector, CS's base FFFF_0000h and selector F000h, every segment and descriptor table with
/// limit FFFFh, RFLAGS, DR6, DR7, and PAT at their power-up values, and every other one 0.
pub open spec fn reset_reg(r: Reg) -> u64 {
    match r {
        Reg::Rip => 0xfff0,
        Reg::Rflags => 2,
        Reg::Dr6 => 0xffff_0ff0,
        Reg::Dr7 => 0x400,
        Reg::Pat => 0x0007_0406_0007_0406,
        Reg::Selector(Segment::Cs) => 0xf000,
        Reg::Base(Segment::Cs) => 0xffff_0000,
        Reg::Limit(_) | Reg::GdtrLimit | Reg::IdtrLimit => 0xffff,
        Reg::Attributes(s) => reset_attributes(s),
        _ => 0,
    }
}

/// The control block's registers that `regs::reset` sets: every one but CR0 and CR4, which
/// `child_block` sets, and IA32_DEBUGCTL, which no register of v0's holds.
pub open spec fn resettable(r: Reg) -> bool {
    match r {
        Reg::Cr0 | Reg::Cr4 | Reg::DebugCtl => false,
        _ => r.wf(),
    }
}

/// The control block's registers that hold the segment registers' fields.
pub open spec fn segment_field(r: Reg) -> bool {
    r is Base || r is Limit || r is Selector || r is Attributes
}

/// Segment register `s` of guest `g` is in its reset state.
pub open spec fn segment_reset(g: Guest, s: Segment) -> bool {
    &&& g.reg(Reg::Base(s)) == reset_reg(Reg::Base(s))
    &&& g.reg(Reg::Limit(s)) == reset_reg(Reg::Limit(s))
    &&& g.reg(Reg::Selector(s)) == reset_reg(Reg::Selector(s))
    &&& g.reg(Reg::Attributes(s)) == reset_reg(Reg::Attributes(s))
}

/// The control block's registers that `regs::reset_misc` sets: those that neither the general,
/// debug-address, nor segment registers' loops of `regs::reset` reach.
pub open spec fn misc(r: Reg) -> bool {
    match r {
        Reg::Rip
        | Reg::Rflags
        | Reg::Cr2
        | Reg::Cr3
        | Reg::Dr6
        | Reg::Dr7
        | Reg::PendingDebug
        | Reg::Efer
        | Reg::Pat
        | Reg::SysenterCs
        | Reg::SysenterEip
        | Reg::SysenterEsp
        | Reg::GdtrBase
        | Reg::GdtrLimit
        | Reg::IdtrBase
        | Reg::IdtrLimit => true,
        _ => false,
    }
}

/// The TLFS place of segment register `s` after ES (`segment_at`'s inverse).
pub open spec fn segment_index(s: Segment) -> nat {
    match s {
        Segment::Es => 0,
        Segment::Cs => 1,
        Segment::Ss => 2,
        Segment::Ds => 3,
        Segment::Fs => 4,
        Segment::Gs => 5,
        Segment::Ldtr => 6,
        Segment::Tr => 7,
    }
}

/// The TLFS name of the register that place `l` holds (`loc`'s inverse), or 0 if none.
pub open spec fn name_of(l: Loc) -> nat {
    match l {
        Loc::Cr0 => name::CR0.0 as nat,
        Loc::Cr4 => name::CR4.0 as nat,
        Loc::Block(r) => match r {
            Reg::Gpr(k) => (name::RAX.0 + k) as nat,
            Reg::Rip => name::RIP.0 as nat,
            Reg::Rflags => name::RFLAGS.0 as nat,
            Reg::Cr2 => name::CR2.0 as nat,
            Reg::Cr3 => name::CR3.0 as nat,
            Reg::Dr(k) => (name::DR0.0 + k) as nat,
            Reg::Dr6 => name::DR6.0 as nat,
            Reg::Dr7 => name::DR7.0 as nat,
            Reg::PendingDebug => name::PENDING_DEBUG_EXCEPTION.0 as nat,
            Reg::Efer => name::EFER.0 as nat,
            Reg::Pat => name::PAT.0 as nat,
            Reg::SysenterCs => name::SYSENTER_CS.0 as nat,
            Reg::SysenterEip => name::SYSENTER_EIP.0 as nat,
            Reg::SysenterEsp => name::SYSENTER_ESP.0 as nat,
            _ => 0,
        },
        Loc::Segment(s) => (name::ES.0 + segment_index(s)) as nat,
        Loc::Table(gdtr) => if gdtr {
            name::GDTR.0 as nat
        } else {
            name::IDTR.0 as nat
        },
        Loc::Interrupt => name::INTERRUPT_STATE.0 as nat,
        Loc::Msr(k) => if k == 0 {
            name::STAR.0 as nat
        } else if k == 1 {
            name::LSTAR.0 as nat
        } else if k == 2 {
            name::CSTAR.0 as nat
        } else if k == 3 {
            name::SFMASK.0 as nat
        } else if k == 4 {
            name::KERNEL_GS_BASE.0 as nat
        } else if k == 5 {
            name::TSC_AUX.0 as nat
        } else {
            name::XSS.0 as nat
        },
        Loc::Mtrr(k) => if k == 0 {
            name::MTRR_DEF_TYPE.0 as nat
        } else if k < 9 {
            (name::MTRR_PHYS_BASE0.0 + k - 1) as nat
        } else if k < 17 {
            (name::MTRR_PHYS_MASK0.0 + k - 9) as nat
        } else {
            (name::MTRR_FIX64K_00000.0 + k - 17) as nat
        },
        Loc::Xmm(k) => (name::XMM0.0 + k) as nat,
        Loc::Cr8 => name::CR8.0 as nat,
        Loc::Xcr0 => name::XFEM.0 as nat,
        Loc::Pending => name::PENDING_INTERRUPTION.0 as nat,
        Loc::Event => name::PENDING_EVENT0.0 as nat,
        Loc::Zero => 0,
    }
}

/// A segment register's TLFS value (hv-abi's `SegmentRegister`): `base` in bits 63:0, `limit` in
/// bits 95:64, `selector` in bits 111:96, and `attributes` in bits 127:112.
pub open spec fn segment_bits(base: u64, limit: u64, selector: u64, attributes: u64) -> u128 {
    (base as u128) | ((limit as u128) << 64u128) | ((selector as u128) << 96u128) | ((
    attributes as u128) << 112u128)
}

/// A table register's TLFS value (hv-abi's `TableRegister`): `limit` in bits 63:48, and `base` in
/// bits 127:64.
pub open spec fn table_bits(base: u64, limit: u64) -> u128 {
    ((limit as u128) << 48u128) | ((base as u128) << 64u128)
}

/// The TLFS interrupt state for the interrupt shadow `shadow` and NMI blocking `nmi`.
pub open spec fn interrupt_bits(shadow: bool, nmi: bool) -> u64 {
    (if shadow {
        interrupt_state::INTERRUPT_SHADOW
    } else {
        0u64
    }) | (if nmi {
        interrupt_state::NMI_MASKED
    } else {
        0u64
    })
}

/// XMM register `k` in XSAVE area `area`: its bytes if XSTATE_BV has SSE's state, else zero, its
/// initial configuration (hv-spec's `xsave::xmms`).
pub open spec fn xmm_bits(area: Seq<u8>, k: int) -> u128 {
    if le_u64(area, 512) & 2 != 0 {
        le_u128(area, 160 + 16 * k)
    } else {
        0
    }
}

/// The TLFS pending interruption of type `kind`, with `vector` and instruction length `insn_len`,
/// and no error code.
pub open spec fn event_bits(kind: u64, vector: u8, insn_len: u8) -> u64 {
    1u64 | (kind << 1u64) | (((insn_len & 0xf) as u64) << 5u64) | ((vector as u64) << 16u64)
}

/// The TLFS pending interruption of type `kind`, with `vector`, error code `error_code`, and
/// instruction length `insn_len`.
pub open spec fn pending_bits(kind: u64, vector: u8, error_code: Option<u32>, insn_len: u8) -> u64 {
    match error_code {
        Some(code) => event_bits(kind, vector, insn_len) | 0x10u64 | ((code as u64) << 32u64),
        None => event_bits(kind, vector, insn_len),
    }
}

/// The TLFS pending-interruption value of delivery `redo`, which the VP's next entry makes first:
/// a software exception is privileged (type 5) for vector 1, INT1, as VMX encodes it.
pub open spec fn interruption(redo: Option<Injection>) -> u64 {
    match redo {
        None => 0,
        Some(Injection::Interrupt { vector }) => pending_bits(0, vector, None, 0),
        Some(Injection::Nmi) => pending_bits(2, 2, None, 0),
        Some(Injection::Exception { vector, error_code }) => pending_bits(3, vector, error_code, 0),
        Some(Injection::Software { vector, insn_len, exception }) => pending_bits(
            if !exception {
                4
            } else if vector == 1 {
                5
            } else {
                6
            },
            vector,
            None,
            insn_len,
        ),
    }
}

/// The delivery that TLFS pending-interruption value `v` asks for (`regs::pending_of`).
pub open spec fn delivery(v: u64) -> Option<Injection> {
    let kind = (v >> 1u64) & 7;
    let vector = (v >> 16u64) as u8;
    if v & 1 == 0 {
        None
    } else if kind == 0 {
        Some(Injection::Interrupt { vector })
    } else if kind == 2 {
        Some(Injection::Nmi)
    } else if kind == 3 {
        Some(
            Injection::Exception {
                vector,
                error_code: if v & 0x10 != 0 {
                    Some((v >> 32u64) as u32)
                } else {
                    None
                },
            },
        )
    } else {
        Some(
            Injection::Software {
                vector,
                insn_len: ((v >> 5u64) & 0xf) as u8,
                exception: kind != 4,
            },
        )
    }
}

/// TLFS pending-interruption value `v` is one that a delivery gives (`interruption`): zero, or
/// pending with bits 15:9 clear, an 8-bit vector, a type but 1 and 7, vector 2 for an NMI, an
/// error code only for an exception that delivers one, an instruction length only for the
/// software types, and vector 1, and only it, for a privileged software exception.
pub open spec fn pending_wf(v: u64) -> bool {
    let kind = (v >> 1u64) & 7;
    let vector = (v >> 16u64) & 0xff;
    if v & 1 == 0 {
        v == 0
    } else {
        &&& (v >> 9u64) & 0x7f == 0
        &&& (v >> 24u64) & 0xff == 0
        &&& kind != 1 && kind != 7
        &&& kind == 2 ==> vector == 2
        &&& v & 0x10 != 0 ==> kind == 3
        &&& v & 0x10 == 0 ==> v >> 32u64 == 0
        &&& kind < 4 ==> (v >> 5u64) & 0xf == 0
        &&& kind == 5 ==> vector == 1
        &&& kind == 6 ==> vector != 1
    }
}

/// XSAVE area `after` is `before` with SSE's state in XSTATE_BV: unchanged if it was there, else
/// with the XMM registers' bytes zeroed and MXCSR's set to its initial value, 1F80h, their initial
/// configuration, and SSE's bit set.
pub open spec fn sse_held(before: Seq<u8>, after: Seq<u8>) -> bool {
    &&& before.len() == 4096 ==> after.len() == 4096
    &&& le_u64(after, 512) & 2 != 0
    &&& le_u64(before, 512) & 2 != 0 ==> after == before
    &&& le_u64(before, 512) & 2 == 0 ==> forall|i: int| 160 <= i < 416 ==> after[i] == 0
    &&& le_u64(before, 512) & 2 == 0 ==> forall|i: int|
        #![trigger after[i]]
        mxcsr_byte(i) ==> after[i] == mxcsr_init(i)
    &&& forall|i: int|
        0 <= i < 4096 && !(160 <= i < 416) && i != 512 && !mxcsr_byte(i) ==> #[trigger] after[i]
            == before[i]
    &&& after[512] & 0xfd == before[512] & 0xfd
}

/// The value that place `l` of record `rec` holds, in the TLFS format. CR0 and CR4 read as the
/// child reads them: the bits that hv owns from their shadows.
pub open spec fn at<B: ControlBlock>(rec: Record<B>, l: Loc) -> int {
    let g = rec.block.guest();
    match l {
        Loc::Cr0 => g.cr0_owned.visible(g.reg(Reg::Cr0)) as int,
        Loc::Cr4 => g.cr4_owned.visible(g.reg(Reg::Cr4)) as int,
        Loc::Block(r) => g.reg(r) as int,
        Loc::Segment(s) => segment_bits(
            g.reg(Reg::Base(s)),
            g.reg(Reg::Limit(s)),
            g.reg(Reg::Selector(s)),
            g.reg(Reg::Attributes(s)),
        ) as int,
        Loc::Table(gdtr) => if gdtr {
            table_bits(g.reg(Reg::GdtrBase), g.reg(Reg::GdtrLimit)) as int
        } else {
            table_bits(g.reg(Reg::IdtrBase), g.reg(Reg::IdtrLimit)) as int
        },
        Loc::Interrupt => interrupt_bits(g.shadow, g.nmi_blocked) as int,
        Loc::Msr(k) => rec.msrs[k as int] as int,
        Loc::Mtrr(k) => rec.mtrrs[k as int] as int,
        Loc::Xmm(k) => xmm_bits(area(rec), k as int) as int,
        Loc::Cr8 => rec.cr8 as int,
        Loc::Xcr0 => rec.xcr0 as int,
        Loc::Pending => interruption(rec.redo) as int,
        Loc::Event => rec.event0 as int,
        Loc::Zero => 0,
    }
}

/// The value of register `n`, by its TLFS name, in record `rec`.
pub open spec fn value<B: ControlBlock>(rec: Record<B>, n: nat) -> int {
    at(rec, loc(n))
}

/// Place `l` can hold `value` as it is: a 64-bit place holds 64 bits, a control-block register
/// what it fits, CR4 none of the bits that hv owns, a table register no bits below its limit,
/// CR8 four bits, the interruption state two, the pending interruption what a delivery gives
/// (`pending_wf`), and the registers that v0 holds at zero only zero.
pub open spec fn fits(l: Loc, value: int) -> bool {
    match l {
        Loc::Cr0 | Loc::Msr(_) | Loc::Mtrr(_) | Loc::Xcr0 => 0 <= value < 0x1_0000_0000_0000_0000,
        Loc::Cr4 => 0 <= value < 0x1_0000_0000_0000_0000 && value as u64 & OWNED_CR4 == 0,
        Loc::Block(r) => 0 <= value < 0x1_0000_0000_0000_0000 && r.fits(value as u64),
        Loc::Segment(_) | Loc::Xmm(_) | Loc::Event => 0 <= value
            < 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
        Loc::Table(_) => 0 <= value < 0x1_0000_0000_0000_0000_0000_0000_0000_0000 && value
            % 0x1_0000_0000_0000 == 0,
        Loc::Interrupt => 0 <= value < 4,
        Loc::Cr8 => 0 <= value < 16,
        Loc::Pending => 0 <= value < 0x1_0000_0000_0000_0000 && pending_wf(value as u64),
        Loc::Zero => value == 0,
    }
}

/// The record's parts that a register write keeps: its stage and the APIC side that it holds in
/// setup, where its control block stands, its intercepts and activity, hv's ownership of the
/// child's CR0 and CR4 bits and how the child exits (`record::spec::child_exits`), CR8's range,
/// its areas and its VP tag (`Record::keeps_areas`), and the
/// bytes of its XSAVE area that no XMM register holds, but SSE's bit of XSTATE_BV, which only turns
/// on, and MXCSR's, which keep the value that XSAVE_REST reads; the control block's other controls
/// (the root of the nested tables, the guest timer, and whether its filter is usable), its planned
/// injection, the block's being canonical where it is, and a guest state that the record's view
/// determines (`record::spec::determined`), which a write of CR0 or CR4 keeps too; and the control
/// block's registers that no register name reaches, IA32_DEBUGCTL and the ones that don't exist. So
/// a register write keeps a checkable record checkable (`inputs::lemma_kept_idle`).
pub open spec fn kept<B: ControlBlock>(old: Record<B>, new: Record<B>) -> bool {
    let (g, h) = (old.block.guest(), new.block.guest());
    &&& new.apic == old.apic
    &&& new.side == old.side
    &&& new.block.placement() == old.block.placement()
    &&& h.activity == g.activity
    &&& h.intercepts == g.intercepts
    &&& g.child_owned() ==> h.child_owned()
    &&& child_exits(g) ==> child_exits(h)
    &&& old.cr8 < 16 ==> new.cr8 < 16
    &&& new.run_page == old.run_page
    &&& new.last_cpu == old.last_cpu
    &&& new.limits == old.limits
    &&& new.keeps_areas(old)
    &&& new.cpuid_perm == old.cpuid_perm
    &&& area(new).len() == area(old).len()
    &&& forall|k: int|
        0 <= k < area(old).len() && !(160 <= k < 416) && k != 512 && !mxcsr_byte(k)
            ==> #[trigger] area(new)[k] == area(old)[k]
    &&& area(new)[512] & 0xfd == area(old)[512] & 0xfd
    &&& forall|k: int|
        24 <= k < 28 ==> #[trigger] mxcsr_loaded(area(new), k) == mxcsr_loaded(area(old), k)
    &&& h.nested_root == g.nested_root
    &&& h.timer == g.timer
    &&& forall|c: Caps| #[trigger] new.block.filter_ok(c) == old.block.filter_ok(c)
    &&& h.injection == g.injection
    &&& old.block.canonical() ==> new.block.canonical()
    &&& determined(g, B::spec_fixed()) ==> determined(h, B::spec_fixed())
    &&& h.reg(Reg::DebugCtl) == g.reg(Reg::DebugCtl)
    &&& forall|r: Reg| !r.wf() ==> #[trigger] h.reg(r) == g.reg(r)
}

/// Record `new` is `old` with place `l` set to `value`, which it fits: every other place reads as
/// before, and a write to another place leaves CR0 and CR4 as the control block holds them, with
/// hv's ownership of their bits.
pub open spec fn moved<B: ControlBlock>(
    old: Record<B>,
    new: Record<B>,
    l: Loc,
    value: int,
) -> bool {
    let (g, h) = (old.block.guest(), new.block.guest());
    &&& at(new, l) == value
    &&& forall|m: Loc| #![trigger at(new, m)] placed(m) && m != l ==> at(new, m) == at(old, m)
    &&& l != Loc::Cr0 ==> h.reg(Reg::Cr0) == g.reg(Reg::Cr0) && h.cr0_owned == g.cr0_owned
    &&& l != Loc::Cr4 ==> h.reg(Reg::Cr4) == g.reg(Reg::Cr4) && h.cr4_owned == g.cr4_owned
    &&& kept(old, new)
}

/// Record `new` is `old` with register `n` set to `value`, which its place fits.
pub open spec fn written<B: ControlBlock>(
    old: Record<B>,
    new: Record<B>,
    n: nat,
    value: int,
) -> bool {
    moved(old, new, loc(n), value)
}

/// The names of the registers that a record holds: every register of v0's but the TSC, whose
/// value is its partition's, the XSAVE state but its XMM registers (`xsave::XSAVE_REST`), and the
/// pending interruption's PIC origin (`origin`).
pub open spec fn names() -> Set<RegId> {
    Set::<nat>::range(0, 0x9_0000).filter(|n: nat| known_register(n) && n != TSC).insert(
        XSAVE_REST,
    ).insert(name::PENDING_INTERRUPTION_ORIGIN.0 as nat)
}

/// The PIC origin of record `rec`'s pending interruption (hv-abi's `PENDING_INTERRUPTION_ORIGIN`):
/// 1 for a stage B VP whose delivery to redo is an external interrupt from vector 16, which the
/// record marks the PIC's, as the VP's run takes the PIC's vector (`child::pic_of`), and 0
/// otherwise. It reads the delivery as the pending interruption's value, which the record's
/// writes of other places keep (`moved`).
pub open spec fn origin<B: ControlBlock>(rec: Record<B>) -> int {
    if rec.apic && rec.redo_pic && pending_external(at(rec, Loc::Pending)) {
        1
    } else {
        0
    }
}

/// The registers that record `rec`, whose XSAVE area holds components `features`, holds.
pub open spec fn held<B: ControlBlock>(rec: Record<B>, features: u64) -> Regs {
    Map::new(
        names(),
        |n: RegId|
            if n == XSAVE_REST {
                rest(features, area(rec)) as int
            } else if n == name::PENDING_INTERRUPTION_ORIGIN.0 {
                origin(rec)
            } else {
                value(rec, n)
            },
    )
}

/// Record `rec`, whose XSAVE area holds components `features`, holds registers `regs`: each
/// register of v0's but the TSC, the rest of the XSAVE state, and the pending interruption's PIC
/// origin, reads from it as `regs` has it, or as its reset value if `regs` doesn't hold it. A
/// stage B VP's IA32_TSC_DEADLINE is its APIC side's, which its record doesn't hold
/// (`refreshed_b`).
pub open spec fn holds<B: ControlBlock>(rec: Record<B>, features: u64, regs: Regs) -> bool {
    &&& forall|n: nat| #[trigger]
        known_register(n) && n != TSC && !(rec.apic && n == name::TSC_DEADLINE.0) ==> value(rec, n)
            == reg_value(regs, n)
    &&& rest(features, area(rec)) == reg_value(regs, XSAVE_REST)
    &&& origin(rec) == reg_value(regs, name::PENDING_INTERRUPTION_ORIGIN.0 as nat)
}

/// VP `vp`'s registers and activity are those of record `rec`, whose XSAVE area holds components
/// `features`: each register of v0 but the TSC reads from the record as the view has it (its
/// value, or its reset value if the view doesn't hold it), but a stage B VP's IA32_TSC_DEADLINE
/// (`holds`). A stage A VP's activity is its record's. A stage B VP's is its APIC side's, which hv
/// keeps rather than its control block (`apic::Activity`), but for a shutdown, which only its
/// record holds.
pub closed spec fn agrees<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>) -> bool {
    &&& holds(rec, features, vp.regs)
    &&& if rec.apic {
        (rec.block.guest().activity@ is Shutdown) == (vp.activity is Shutdown)
    } else {
        rec.block.guest().activity@ == vp.activity
    }
}

/// View `vp` of a VP whose record is `rec`, refreshed from the record: its registers and activity
/// are the record's.
pub closed spec fn refreshed<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>) -> Vp {
    Vp { regs: held(rec, features), activity: rec.block.guest().activity@, ..vp }
}

/// View `vp` of a stage B VP whose record is `rec` and whose APIC side is `side`, refreshed from
/// both, as hv-vp's model of the VP has them (`Record::view_b`), but for the PIC's event, which the
/// VP's run page holds, and a shutdown, which only the record holds: the record's registers, with
/// the vLAPIC's in place of the APIC's names and its x2APIC ID as `InitialApicId`
/// (`abi::apic::written_regs`); the side's activity, or Shutdown if the record's is; and the
/// side's pending events.
pub closed spec fn refreshed_b<B: ControlBlock>(
    vp: Vp,
    features: u64,
    rec: Record<B>,
    side: LocalView,
) -> Vp {
    Vp {
        regs: written_regs(held(rec, features), side.apic, side.base, side.deadline).insert(
            reg(name::INITIAL_APIC_ID),
            side.apic.x2apic_id as int,
        ),
        activity: if rec.block.guest().activity@ is Shutdown {
            Activity::Shutdown
        } else {
            side.activity
        },
        events: side.events,
        ..vp
    }
}

/// What `agrees` says.
pub proof fn lemma_agrees<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>)
    ensures
        agrees(vp, features, rec) == (holds(rec, features, vp.regs) && if rec.apic {
            (rec.block.guest().activity@ is Shutdown) == (vp.activity is Shutdown)
        } else {
            rec.block.guest().activity@ == vp.activity
        }),
{
}

/// A refreshed view agrees with its record, and differs from the view only in its registers and
/// activity. It marks no stage B VP (`ports::spec::stage_b`): a record holds no IA32_APIC_BASE.
pub proof fn lemma_refreshed<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>)
    ensures
        agrees(refreshed(vp, features, rec), features, rec),
        refreshed(vp, features, rec) == (Vp {
            regs: refreshed(vp, features, rec).regs,
            activity: refreshed(vp, features, rec).activity,
            ..vp
        }),
        !stage_b(refreshed(vp, features, rec)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let regs = held(rec, features);
    assert forall|n: nat| #[trigger] known_register(n) && n != TSC implies value(rec, n)
        == reg_value(regs, n) by {
        assert(names().contains(n));
    }
    assert(names().contains(XSAVE_REST));
    assert(!names().contains(reg(name::APIC_BASE)));
}

/// A stage B VP's view refreshed from its record and its APIC side, whose activity is never a
/// shutdown, agrees with the record, and differs from the view only in its registers, its
/// activity, and its pending events, which are the side's. Its activity is a shutdown exactly when
/// the record's is. It marks a stage B VP (`ports::spec::stage_b`), and its CR8 reads as the side's
/// (`apic::regs::spec::tpr_class`).
pub proof fn lemma_refreshed_b<B: ControlBlock>(
    vp: Vp,
    features: u64,
    rec: Record<B>,
    side: LocalView,
)
    requires
        rec.apic,
        !(side.activity is Shutdown),
    ensures
        agrees(refreshed_b(vp, features, rec, side), features, rec),
        refreshed_b(vp, features, rec, side) == (Vp {
            regs: refreshed_b(vp, features, rec, side).regs,
            activity: refreshed_b(vp, features, rec, side).activity,
            events: side.events,
            ..vp
        }),
        refreshed_b(vp, features, rec, side).activity is Shutdown
            <==> rec.block.guest().activity@ is Shutdown,
        reg_value(refreshed_b(vp, features, rec, side).regs, name::TSC_DEADLINE.0 as nat)
            == side.deadline as int,
        tpr_class(refreshed_b(vp, features, rec, side).regs) == cr8_from_tpr(
            side.apic.ints.tpr,
        ) as int,
        refreshed_b(vp, features, rec, side).regs == side_regs(held(rec, features), side),
        refreshed_b(vp, features, rec, side).activity
            == if rec.block.guest().activity@ is Shutdown {
            Activity::Shutdown
        } else {
            side.activity
        },
        stage_b(refreshed_b(vp, features, rec, side)),
{
    broadcast use vstd::set_lib::range_set_properties;

    let regs = refreshed_b(vp, features, rec, side).regs;
    assert forall|n: nat| #[trigger]
        known_register(n) && n != TSC && n != name::TSC_DEADLINE.0 implies value(rec, n)
        == reg_value(regs, n) by {
        assert(names().contains(n));
        assert(!apic_names().contains(n));
    }
    assert(names().contains(XSAVE_REST));
    assert(!apic_names().contains(XSAVE_REST));
    lemma_side_class(held(rec, features), side);
}

/// The registers that a held stage B VP's view keeps under its APIC side's when a call refreshes
/// it from the side (`refreshed_side`): its own but its vLAPIC's (hv-spec's
/// `abi::apic::vlapic_names`) if its record is shut down, and its record's otherwise.
pub open spec fn side_base<B: ControlBlock>(vp: Vp, features: u64, rec: Record<B>) -> Regs {
    if rec.block.guest().activity@ is Shutdown {
        vp.regs.remove_keys(vlapic_names())
    } else {
        held(rec, features)
    }
}

/// View `vp` of a held stage B VP whose record is `rec` and whose APIC side is `side`, as a call
/// refreshes it from the side: as `refreshed_b` does, but a VP that its record shows shut down
/// keeps its registers but its vLAPIC's, which the side's replace. No dispatch runs such a VP, so
/// nothing changes its record until a call revives it, while IPIs still reach its side.
pub closed spec fn refreshed_side<B: ControlBlock>(
    vp: Vp,
    features: u64,
    rec: Record<B>,
    side: LocalView,
) -> Vp {
    if rec.block.guest().activity@ is Shutdown {
        Vp { regs: side_regs(side_base(vp, features, rec), side), events: side.events, ..vp }
    } else {
        refreshed_b(vp, features, rec, side)
    }
}

/// A held stage B VP's view that agrees with its record, refreshed from its APIC side
/// (`refreshed_side`), agrees with the record too, and differs from the view only in its
/// registers, which are the side's over `side_base`'s, its activity, which is the side's, or a
/// shutdown if the record's is, and its pending events, which are the side's. So a shut-down VP
/// keeps every register but its vLAPIC's, and its CR8 reads as the side's
/// (`apic::regs::spec::tpr_class`). It marks a stage B VP (`ports::spec::stage_b`).
pub proof fn lemma_refreshed_side<B: ControlBlock>(
    vp: Vp,
    features: u64,
    rec: Record<B>,
    side: LocalView,
)
    requires
        rec.apic,
        !(side.activity is Shutdown),
        agrees(vp, features, rec),
    ensures
        ({
            let r = refreshed_side(vp, features, rec, side);
            let shut = rec.block.guest().activity@ is Shutdown;
            &&& agrees(r, features, rec)
            &&& r == (Vp { regs: r.regs, activity: r.activity, events: side.events, ..vp })
            &&& r.regs == side_regs(side_base(vp, features, rec), side)
            &&& r.activity == if shut {
                Activity::Shutdown
            } else {
                side.activity
            }
            &&& reg_value(r.regs, name::TSC_DEADLINE.0 as nat) == side.deadline as int
            &&& tpr_class(r.regs) == cr8_from_tpr(side.apic.ints.tpr) as int
            &&& stage_b(r)
            &&& shut ==> r.regs.remove_keys(vlapic_names()) == vp.regs.remove_keys(vlapic_names())
        }),
{
    broadcast use vstd::set_lib::range_set_properties;

    lemma_refreshed_b(vp, features, rec, side);
    lemma_side_class(side_base(vp, features, rec), side);
    if rec.block.guest().activity@ is Shutdown {
        let r = refreshed_side(vp, features, rec, side);
        // Outside the vLAPIC's names, the side's registers are the view's own.
        assert forall|n: nat| !#[trigger] vlapic_names().contains(n) implies r.regs.contains_key(n)
            == vp.regs.contains_key(n) && (vp.regs.contains_key(n) ==> r.regs[n] == vp.regs[n]) by {
            assert(!apic_names().contains(n));
        }
        assert(r.regs.remove_keys(vlapic_names()) =~= vp.regs.remove_keys(vlapic_names()));
        lemma_agrees(vp, features, rec);
        assert forall|n: nat| #[trigger]
            known_register(n) && n != TSC && n != name::TSC_DEADLINE.0 implies value(rec, n)
            == reg_value(r.regs, n) by {
            assert(!apic_names().contains(n));
            assert(!vlapic_names().contains(n));
        }
        assert(!vlapic_names().contains(XSAVE_REST));
        lemma_agrees(r, features, rec);
    }
}

/// A new VP's view agrees with a record whenever `reset_vp`'s does: the APIC's base and ID that a
/// stage B one holds besides are none of the registers that a record holds (`holds`).
pub proof fn lemma_agrees_new_vp<B: ControlBlock>(
    run_page: [u64; 2],
    apic: bool,
    index: nat,
    features: u64,
    rec: Record<B>,
)
    ensures
        agrees(new_vp(run_page, apic, index), features, rec) == agrees(
            reset_vp(run_page),
            features,
            rec,
        ),
{
    let (regs, none) = (new_vp(run_page, apic, index).regs, Map::<RegId, int>::empty());
    assert forall|n: nat| #[trigger] known_register(n) && n != TSC implies reg_value(regs, n)
        == reg_value(none, n) by {}
    assert(reg_value(regs, XSAVE_REST) == reg_value(none, XSAVE_REST));
}

/// Whether a view agrees with its record doesn't depend on its pending events, which the VP's
/// slot holds.
pub proof fn lemma_agrees_events<B: ControlBlock>(
    vp: Vp,
    events: Set<Event>,
    features: u64,
    rec: Record<B>,
)
    ensures
        agrees(Vp { events, ..vp }, features, rec) == agrees(vp, features, rec),
{
}

/// A stage B VP's view agrees with its record whatever activity, but a shutdown, it has: its APIC
/// side holds that activity, and the record only whether the VP shut down.
pub proof fn lemma_agrees_activity<B: ControlBlock>(
    vp: Vp,
    activity: Activity,
    features: u64,
    rec: Record<B>,
)
    requires
        rec.apic,
        !(vp.activity is Shutdown),
        !(activity is Shutdown),
    ensures
        agrees(Vp { activity, ..vp }, features, rec) == agrees(vp, features, rec),
{
}

/// A stage B VP's view `after` agrees with its record as view `vp` does when it reads every
/// register that the record holds as `vp` does, which it does if it differs from `vp` only in
/// registers that the APIC side holds (`apic::regs::spec::side_name`), and it shuts down when
/// `vp` does.
pub proof fn lemma_agrees_names<B: ControlBlock>(vp: Vp, after: Vp, features: u64, rec: Record<B>)
    requires
        agrees(vp, features, rec),
        rec.apic,
        (after.activity is Shutdown) == (vp.activity is Shutdown),
        forall|id: RegId|
            #![trigger after.regs.contains_key(id)]
            #![trigger vp.regs.contains_key(id)]
            !side_name(id) ==> after.regs.contains_key(id) == vp.regs.contains_key(id) && (
            vp.regs.contains_key(id) ==> after.regs[id] == vp.regs[id]),
    ensures
        agrees(after, features, rec),
{
    lemma_names();
    assert forall|n: nat| #[trigger]
        known_register(n) && n != TSC && !(rec.apic && n == name::TSC_DEADLINE.0) implies value(
        rec,
        n,
    ) == reg_value(after.regs, n) by {
        assert(!side_name(n));
    }
    assert(!side_name(XSAVE_REST));
}

} // verus!
