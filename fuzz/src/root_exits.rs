// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `root-exits` target: the root's exits through hv-vp's handler (`hv_vp::root::handle`), on
//! a root VP, policies, exits, and CPU answers that the input chooses. The policies' answers come
//! from hv-partition, which the `root` target checks against root-partition.md; this target checks
//! what hv-vp does with them, against a model of the instructions as the SDM has them:
//! - an instruction that hv completes leaves its results where the SDM puts them, as CPUID does
//!   in EAX, EBX, ECX, and EDX, zero-extended. hv moves RIP past the instruction, wrapping at 32
//!   bits outside 64-bit mode, ends the STI or MOV SS blocking, makes the single-step trap pending
//!   under RFLAGS.TF without IA32_DEBUGCTL.BTF, and clears RFLAGS.RF;
//! - CPUID takes EAX and ECX, and XSETBV ECX and EDX:EAX;
//! - a fault leaves RIP on the instruction and sets RFLAGS.RF: #GP with error code 0, or none in
//!   real mode, and #UD;
//! - the instructions that the root's policies decide raise #UD, run as WBINVD, halt the VP in
//!   the HLT activity state where the backend has it and leave it active past the HLT otherwise,
//!   or reset the platform; WBINVD and PAUSE complete;
//! - a MOV to CR0 that exits writes CR0 as the processor does (SDM Vol. 2B, MOV): the bits that
//!   CR0 defines, of the register's low 32 bits outside 64-bit mode, with ET set, and
//!   IA32_EFER.LMA becomes LME ANDed with PG. It raises #GP where the processor does, and where it
//!   would clear NE, which VMX operation fixes; a switch to PAE paging resets the platform, and a
//!   write that toggles PG has hv flush the VP's translations. LMSW loads PE, MP, EM, and TS, but
//!   never clears PE;
//! - a CR4 write that exits raises #GP, and any other control-register access that exits resets
//!   the platform;
//! - the CPU is asked for what the exit needs and no more, as `Platform`'s preconditions allow;
//! - the hypercall, resets, and the exits that aren't the root's instructions go to the caller,
//!   with the VP unchanged;
//! - no register changes but these.
//!
//! The VP is hv-virt's mock control block (crates/hv-virt/tests/mock), which asserts the trait's
//! preconditions, as hv-vp's own tests of children use it.

use arbitrary::Arbitrary;
use hv_partition::root::cpuid::{self, Regs};
use hv_partition::root::exits::{self as decisions, Effect};
use hv_partition::root::{io, msr};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::exit::{CrOp, Exit, ExitInfo};
use hv_virt::guest::{Activity, Reg, Segment};
use hv_vp::root::{Next, Platform, Policy, handle};

use crate::root::Config;

#[path = "../../crates/hv-virt/tests/mock/mod.rs"]
#[allow(dead_code)]
mod mock;
mod seeds;
#[cfg(test)]
mod tests;

pub use seeds::seeds;

/// RFLAGS.TF and RF, and IA32_DEBUGCTL.BTF.
const TF: u64 = 1 << 8;
const RF: u64 = 1 << 16;
const BTF: u64 = 1 << 1;

/// CR0's bits (SDM Vol. 3A, 2.5): PE, MP, EM, TS, ET, NE, WP, AM, NW, CD, and PG.
const PE: u64 = 1;
const ET: u64 = 1 << 4;
const NE: u64 = 1 << 5;
const WP: u64 = 1 << 16;
const NW: u64 = 1 << 29;
const CD: u64 = 1 << 30;
const PG: u64 = 1 << 31;
const CR0_BITS: u64 = PE | 0b1110 | ET | NE | WP | (1 << 18) | NW | CD | PG;

/// CR4.PAE, PCIDE, and CET, IA32_EFER.LME and LMA, and CS.L, in CS's attributes.
const PAE: u64 = 1 << 5;
const PCIDE: u64 = 1 << 17;
const CET: u64 = 1 << 23;
const LME: u64 = 1 << 8;
const LMA: u64 = 1 << 10;
const CS_L: u64 = 1 << 13;

/// The instructions whose exits the root's policies decide, and WBINVD and PAUSE, which hv
/// completes, by `Kind::Instruction`'s index.
const INSTRUCTIONS: [Exit; 9] = [
    Exit::Invd,
    Exit::Getsec,
    Exit::VirtInstruction,
    Exit::Hlt,
    Exit::Monitor,
    Exit::Mwait,
    Exit::TripleFault,
    Exit::Wbinvd,
    Exit::Pause,
];

/// The exits that hv hands to its caller, by `Kind::Event`'s index: the hypercall, the exits that
/// aren't the root's instructions, and those that reset the platform.
const EVENTS: [Exit; 13] = [
    Exit::Hypercall,
    Exit::ExternalInterrupt,
    Exit::Nmi,
    Exit::InterruptWindow,
    Exit::NmiWindow,
    Exit::TimerExpired,
    Exit::Init,
    Exit::Rdpmc,
    Exit::Gated,
    Exit::MachineCheck { entry: false },
    Exit::Exception {
        vector: 14,
        error_code: Some(2),
        payload: 0,
        software: false,
    },
    Exit::NestedMisconfig { gpa: 0x1000 },
    Exit::Unsupported { reason: 0x30 },
];

/// A run: the root VP when it starts, the root's policies, and its exits, in order.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
pub struct Input {
    vp: Start,
    policies: Policies,
    steps: Vec<Step>,
}

/// The root VP when the run starts: the registers that its exits read (RIP, RFLAGS, CR0, CR4,
/// IA32_EFER, CS's attributes, RAX, RCX, RDX, RBX, IA32_DEBUGCTL, and the pending debug
/// exceptions), and its blocking by STI or MOV SS and of NMIs. Its other registers are 0.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
struct Start {
    rip: u64,
    rflags: u64,
    cr0: u64,
    cr4: u64,
    efer: u64,
    cs: u16,
    gprs: [u64; 4],
    debugctl: u64,
    pending: u8,
    shadow: bool,
    nmi_blocked: bool,
}

/// The root's CPUID and XCR0 policies (`Policy`), the XCR0 states that the CPU supports, which the
/// root's view takes its own from, and whether the backend enters a VP in the HLT activity state.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
struct Policies {
    cpuid: Config,
    xcr0: u64,
    supported: u64,
    discovery: [[u32; 4]; 6],
    halt_state: bool,
}

/// An exit: the RAX, RCX, and RDX that the root sets first, if it sets them, what exits, the
/// instruction's length, and the CPU's CPUID results.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
struct Step {
    operands: Option<[u64; 3]>,
    kind: Kind,
    len: u8,
    native: [u32; 4],
}

/// What exits: CPUID, XSETBV, one of `EVENTS` or of `INSTRUCTIONS`, mod their number, or a
/// control-register access.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Kind {
    Cpuid,
    Xsetbv,
    Event(u8),
    Instruction(u8),
    Cr { cr: u8, op: Op },
}

/// A control-register access (`CrOp`): a MOV to or from it, with the general register, CLTS, or
/// LMSW, with its source operand.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Op {
    Write(u8),
    Read(u8),
    Clts,
    Lmsw(u16),
}

impl Start {
    /// The root VP's control block.
    fn block(&self) -> mock::Block {
        let none = Intercepts {
            external_interrupt: false,
            nmi: false,
            hlt: false,
            mwait: false,
            monitor: false,
            pause: false,
            wbinvd: false,
            rdpmc: false,
            cr8: false,
            exceptions: 0,
        };
        let mut block = mock::Block::new(1, none);
        let [rax, rcx, rdx, rbx] = self.gprs;
        let regs = [
            (Reg::Rip, self.rip),
            (Reg::Rflags, self.rflags),
            (Reg::Cr0, self.cr0),
            (Reg::Cr4, self.cr4),
            (Reg::Efer, self.efer),
            (Reg::Attributes(Segment::Cs), u64::from(self.cs)),
            (Reg::Gpr(0), rax),
            (Reg::Gpr(1), rcx),
            (Reg::Gpr(2), rdx),
            (Reg::Gpr(3), rbx),
            (Reg::DebugCtl, self.debugctl),
            (Reg::PendingDebug, u64::from(self.pending % 0x20)),
        ];
        for (r, v) in regs {
            block.set_reg(r, v);
        }
        block.set_blocking(self.shadow, self.nmi_blocked);
        block
    }
}

impl Policies {
    /// The root's policies, with the MSR and port policies of a CPU without the MSRs that they
    /// report and of a platform without ports that hv owns or polices: no exit here reaches them.
    fn policy(&self) -> Policy {
        let discovery = self
            .discovery
            .map(|[eax, ebx, ecx, edx]| Regs { eax, ebx, ecx, edx });
        Policy {
            cpuid: self.cpuid.cpuid(),
            msr: msr::Env {
                feature_control: 0,
                arch_capabilities: 0,
                core_capabilities: None,
                misc_enable: 0,
                apic_base: 0,
                xss: None,
            },
            io: io::Config {
                com1: false,
                pm1a: None,
                pm1b: None,
                s5: None,
                smi: None,
            },
            xcr0: self.xcr0 & self.supported,
            discovery,
            halt_state: self.halt_state,
        }
    }
}

impl Kind {
    fn exit(self) -> Exit {
        match self {
            Kind::Cpuid => Exit::Cpuid,
            Kind::Xsetbv => Exit::Xsetbv,
            Kind::Event(n) => EVENTS[usize::from(n) % EVENTS.len()],
            Kind::Instruction(n) => INSTRUCTIONS[usize::from(n) % INSTRUCTIONS.len()],
            Kind::Cr { cr, op } => Exit::CrAccess {
                cr,
                op: match op {
                    Op::Write(gpr) => CrOp::Write { gpr },
                    Op::Read(gpr) => CrOp::Read { gpr },
                    Op::Clts => CrOp::Clts,
                    Op::Lmsw(source) => CrOp::Lmsw { source },
                },
            },
        }
    }
}

/// What the CPU is asked.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Call {
    Cpuid(u32, u32),
    WriteMsr(u32, u64),
    Xsetbv(u64),
    Wbinvd,
    In(u16, u32),
    Out(u16, u32, u32),
}

/// The CPU under the root VP: it answers as the step says, records what hv asks of it, and asserts
/// `Platform`'s preconditions.
struct Cpu<'a> {
    step: &'a Step,
    supported: u64,
    calls: Vec<Call>,
}

impl Platform for Cpu<'_> {
    fn cpuid(&mut self, leaf: u32, subleaf: u32) -> Regs {
        self.calls.push(Call::Cpuid(leaf, subleaf));
        let [eax, ebx, ecx, edx] = self.step.native;
        Regs { eax, ebx, ecx, edx }
    }

    fn write_msr(&mut self, msr: u32, value: u64) -> bool {
        self.calls.push(Call::WriteMsr(msr, value));
        true
    }

    fn xsetbv(&mut self, value: u64) {
        // `Platform::xsetbv`'s precondition: the CPU takes the value, as `exits::xsetbv` says
        // exactly where XSETBV of XCR0 doesn't fault.
        let takes = decisions::xsetbv(0, value, self.supported) == Effect::SetXcr0(value);
        assert!(
            takes,
            "XSETBV of {value:#x} where {:#x} are",
            self.supported
        );
        self.calls.push(Call::Xsetbv(value));
    }

    fn wbinvd(&mut self) {
        self.calls.push(Call::Wbinvd);
    }

    fn port_in(&mut self, port: u16, size: u32) -> u32 {
        assert!(matches!(size, 1 | 2 | 4), "IN of {size} bytes");
        self.calls.push(Call::In(port, size));
        0
    }

    fn port_out(&mut self, port: u16, size: u32, value: u32) {
        assert!(matches!(size, 1 | 2 | 4), "OUT of {size} bytes");
        self.calls.push(Call::Out(port, size, value));
    }
}

/// What the model has of the root VP: every register (`Reg`), its activity, and its blocking.
#[derive(Clone, Debug, PartialEq)]
struct Vp {
    regs: Vec<(Reg, u64)>,
    activity: Activity,
    shadow: bool,
    nmi_blocked: bool,
}

impl Vp {
    fn of(block: &mock::Block) -> Vp {
        let segments = [
            Segment::Es,
            Segment::Cs,
            Segment::Ss,
            Segment::Ds,
            Segment::Fs,
            Segment::Gs,
            Segment::Ldtr,
            Segment::Tr,
        ];
        let mut all: Vec<Reg> = (0..16).map(Reg::Gpr).chain((0..4).map(Reg::Dr)).collect();
        all.extend([
            Reg::Rip,
            Reg::Rflags,
            Reg::Cr0,
            Reg::Cr2,
            Reg::Cr3,
            Reg::Cr4,
        ]);
        all.extend([
            Reg::Dr6,
            Reg::Dr7,
            Reg::PendingDebug,
            Reg::Efer,
            Reg::Pat,
            Reg::DebugCtl,
        ]);
        all.extend([Reg::SysenterCs, Reg::SysenterEsp, Reg::SysenterEip]);
        all.extend([Reg::GdtrBase, Reg::GdtrLimit, Reg::IdtrBase, Reg::IdtrLimit]);
        for s in segments {
            all.extend([
                Reg::Selector(s),
                Reg::Base(s),
                Reg::Limit(s),
                Reg::Attributes(s),
            ]);
        }
        let blocking = block.interruptibility();
        Vp {
            regs: all.into_iter().map(|r| (r, block.reg(r))).collect(),
            activity: block.activity(),
            shadow: blocking.shadow,
            nmi_blocked: blocking.nmi_blocked,
        }
    }

    fn reg(&self, r: Reg) -> u64 {
        self.regs
            .iter()
            .find(|(x, _)| *x == r)
            .map_or(0, |&(_, v)| v)
    }

    fn set(&mut self, r: Reg, v: u64) {
        if let Some(entry) = self.regs.iter_mut().find(|(x, _)| *x == r) {
            entry.1 = v;
        }
    }

    /// hv completes the VP's instruction of `len` bytes.
    fn complete(&mut self, len: u8) {
        let lma = self.reg(Reg::Efer) & (1 << 10) != 0;
        let long = lma && self.reg(Reg::Attributes(Segment::Cs)) & (1 << 13) != 0;
        let rip = self.reg(Reg::Rip).wrapping_add(u64::from(len));
        self.set(Reg::Rip, if long { rip } else { rip & 0xffff_ffff });
        let steps = self.reg(Reg::Rflags) & TF != 0 && self.reg(Reg::DebugCtl) & BTF == 0;
        let pending = self.reg(Reg::PendingDebug) & 0xf;
        self.set(Reg::PendingDebug, pending | if steps { 0x10 } else { 0 });
        self.set(Reg::Rflags, self.reg(Reg::Rflags) & !RF);
        self.shadow = false;
    }

    /// The VP's instruction raises exception `vector`, with an error code of 0 if `code`, but for
    /// real mode (CR0.PE clear), where exceptions push none.
    fn fault(&mut self, vector: u8, code: bool) -> Next {
        let real = self.reg(Reg::Cr0) & 1 == 0;
        self.set(Reg::Rflags, self.reg(Reg::Rflags) | RF);
        let error_code = (code && !real).then_some(0);
        let raise = Some(Injection::Exception { vector, error_code });
        Next::Enter { raise }
    }
}

const ENTER: Next = Next::Enter { raise: None };

/// What hv does with exit `info` of the VP `vp`, by the policies `p`, on a CPU that answers as
/// `step` says: what comes next, and what it asks of the CPU.
fn model(vp: &mut Vp, info: ExitInfo, p: &Policy, step: &Step) -> (Next, Vec<Call>) {
    let len = info.insn_len;
    let rax = vp.reg(Reg::Gpr(0));
    let edx_eax = ((vp.reg(Reg::Gpr(2)) & 0xffff_ffff) << 32) | (rax & 0xffff_ffff);
    match info.exit {
        Exit::Cpuid => {
            let (leaf, subleaf) = (rax as u32, vp.reg(Reg::Gpr(1)) as u32);
            let (r, calls) = if (0x4000_0000..0x4000_0006).contains(&leaf) {
                (p.discovery[(leaf - 0x4000_0000) as usize], vec![])
            } else {
                let [eax, ebx, ecx, edx] = step.native;
                let native = Regs { eax, ebx, ecx, edx };
                let r = cpuid::view(leaf, subleaf, native, vp.reg(Reg::Cr4), p.cpuid);
                (r, vec![Call::Cpuid(leaf, subleaf)])
            };
            for (n, v) in [(0, r.eax), (3, r.ebx), (1, r.ecx), (2, r.edx)] {
                vp.set(Reg::Gpr(n), u64::from(v));
            }
            vp.complete(len);
            (ENTER, calls)
        }
        Exit::Xsetbv => match decisions::xsetbv(vp.reg(Reg::Gpr(1)) as u32, edx_eax, p.xcr0) {
            Effect::SetXcr0(v) => {
                vp.complete(len);
                (ENTER, vec![Call::Xsetbv(v)])
            }
            _ => (vp.fault(13, true), vec![]),
        },
        Exit::CrAccess {
            cr: 4,
            op: CrOp::Write { .. },
        } => (vp.fault(13, true), vec![]),
        Exit::CrAccess {
            cr: 0,
            op: CrOp::Write { gpr },
        } if gpr < 16 => (mov_to_cr0(vp, len, gpr), vec![]),
        Exit::CrAccess {
            cr: 0,
            op: CrOp::Lmsw { source },
        } => (lmsw(vp, len, source), vec![]),
        Exit::Invd => decided(vp, len, decisions::Exit::Invd, p.halt_state),
        Exit::Getsec => decided(vp, len, decisions::Exit::Getsec, p.halt_state),
        Exit::VirtInstruction => decided(vp, len, decisions::Exit::Vmx, p.halt_state),
        Exit::Hlt => decided(vp, len, decisions::Exit::Hlt, p.halt_state),
        Exit::Monitor => decided(vp, len, decisions::Exit::Monitor, p.halt_state),
        Exit::Mwait => decided(vp, len, decisions::Exit::Mwait, p.halt_state),
        Exit::TripleFault => decided(vp, len, decisions::Exit::TripleFault, p.halt_state),
        Exit::Wbinvd => {
            vp.complete(len);
            (ENTER, vec![Call::Wbinvd])
        }
        Exit::Pause => {
            vp.complete(len);
            (ENTER, vec![])
        }
        Exit::Hypercall => (Next::Hypercall, vec![]),
        Exit::CrAccess { .. }
        | Exit::NestedFault { .. }
        | Exit::NestedMisconfig { .. }
        | Exit::Unsupported { .. }
        | Exit::Exception { .. } => (Next::Reset, vec![]),
        _ => (Next::Other, vec![]),
    }
}

/// What hv does with the root's MOV to CR0 from general register `gpr`, as the processor does it
/// (SDM Vol. 2B, MOV, and Vol. 3A, on IA-32e mode): #GP for a reserved bit, PG without PE, NW
/// without CD, IA-32e mode activated without CR4.PAE, from 64-bit code, or with a 16-bit TSS, PG
/// cleared in 64-bit mode or under CR4.PCIDE, or WP cleared under CR4.CET, and for NE cleared,
/// since VMX operation fixes it. A switch to PAE paging resets the platform. Any other write
/// completes, and hv flushes the VP's translations if it toggles PG.
fn mov_to_cr0(vp: &mut Vp, len: u8, gpr: u8) -> Next {
    let (cr0, cr4, efer) = (vp.reg(Reg::Cr0), vp.reg(Reg::Cr4), vp.reg(Reg::Efer));
    let cs_l = vp.reg(Reg::Attributes(Segment::Cs)) & CS_L != 0;
    // A 16-bit TSS, available (type 1) or busy (type 3).
    let tss16 = matches!(vp.reg(Reg::Attributes(Segment::Tr)) & 0xf, 1 | 3);
    let long = efer & LMA != 0 && cs_l;
    let source = vp.reg(Reg::Gpr(gpr));
    let value = if long { source } else { source & 0xffff_ffff };
    let set = |bit: u64| value & bit != 0;
    let paging = cr0 & PG != 0;
    let activates = !paging && set(PG) && efer & LME != 0;
    let gp = value >> 32 != 0
        || (set(PG) && !set(PE))
        || (set(NW) && !set(CD))
        || (activates && (cr4 & PAE == 0 || cs_l || tss16))
        || (!set(PG) && (long || cr4 & PCIDE != 0))
        || (!set(WP) && cr4 & CET != 0)
        || !set(NE);
    if gp {
        return vp.fault(13, true);
    }
    if !paging && set(PG) && cr4 & PAE != 0 && efer & LME == 0 {
        return Next::Reset;
    }
    vp.complete(len);
    vp.set(Reg::Cr0, (value & CR0_BITS) | ET);
    let lma = if efer & LME != 0 && set(PG) { LMA } else { 0 };
    vp.set(Reg::Efer, (efer & !LMA) | lma);
    if set(PG) == paging {
        ENTER
    } else {
        Next::Flush
    }
}

/// What hv does with the root's LMSW of `source`: PE, MP, EM, and TS from its low 4 bits, except
/// that LMSW never clears PE (SDM Vol. 2A, LMSW).
fn lmsw(vp: &mut Vp, len: u8, source: u16) -> Next {
    let cr0 = vp.reg(Reg::Cr0);
    vp.complete(len);
    vp.set(
        Reg::Cr0,
        (cr0 & !0xf) | (u64::from(source) & 0xf) | (cr0 & PE),
    );
    ENTER
}

/// What hv does with exit `e`, which the root's policies decide: #UD, WBINVD for INVD, a halt in
/// the HLT activity state where the backend has it (`halt_state`) and otherwise past the HLT, or
/// a reset.
fn decided(vp: &mut Vp, len: u8, e: decisions::Exit, halt_state: bool) -> (Next, Vec<Call>) {
    match decisions::decide(e) {
        Effect::Ud => (vp.fault(6, false), vec![]),
        Effect::Wbinvd => {
            vp.complete(len);
            (ENTER, vec![Call::Wbinvd])
        }
        Effect::Halt => {
            vp.complete(len);
            vp.activity = if halt_state {
                Activity::Halted
            } else {
                Activity::Active
            };
            (ENTER, vec![])
        }
        Effect::Reset => (Next::Reset, vec![]),
        _ => (vp.fault(13, true), vec![]),
    }
}

/// Runs `input`'s exits through hv-vp's handler, and checks each against the model.
pub fn run(input: Input) {
    let policy = input.policies.policy();
    let mut block = input.vp.block();
    for step in &input.steps {
        if let Some([rax, rcx, rdx]) = step.operands {
            for (n, v) in [(0, rax), (1, rcx), (2, rdx)] {
                block.set_reg(Reg::Gpr(n), v);
            }
        }
        let info = ExitInfo {
            exit: step.kind.exit(),
            insn_len: step.len,
            interrupted: None,
            reason: 0,
        };
        let mut vp = Vp::of(&block);
        let (next, calls) = model(&mut vp, info, &policy, step);
        let mut cpu = Cpu {
            step,
            supported: input.policies.supported,
            calls: Vec::new(),
        };
        let answer = handle(&mut block, info, &policy, &mut cpu).0;
        assert_eq!(answer, next, "{info:?}");
        assert_eq!(cpu.calls, calls, "{info:?}");
        assert_eq!(Vp::of(&block), vp, "{info:?}");
    }
}
