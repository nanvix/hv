// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `root-exits` target: the root's exits through hv-vp's handler (`hv_vp::root::handle`), on
//! a root VP, policies, exits, and CPU answers that the input chooses. The policies' answers come
//! from hv-partition, which the `root` target checks against root-partition.md; this target checks
//! what hv-vp does with them, against a model of the instructions as the SDM has them:
//! - an instruction that hv completes leaves its results where the SDM puts them: CPUID's in EAX,
//!   EBX, ECX, and EDX, and RDMSR's in EDX:EAX, zero-extended; IN's in AL or AX, or zero-extended
//!   in EAX. hv moves RIP past the instruction, wrapping at 32 bits outside 64-bit mode, ends the
//!   STI or MOV SS blocking, makes the single-step trap pending under RFLAGS.TF without
//!   IA32_DEBUGCTL.BTF, and clears RFLAGS.RF. TF and BTF count as they were before the
//!   instruction, as the SDM says of TF (Vol. 3B §18.3.1.4), so a WRMSR to IA32_DEBUGCTL steps by
//!   the BTF that it replaces; which BTF the hardware uses is one of #2073's checks;
//! - CPUID takes EAX and ECX, XSETBV ECX and EDX:EAX, WRMSR EDX:EAX, and OUT AL, AX, or EAX;
//! - a fault leaves RIP on the instruction and sets RFLAGS.RF: #GP with error code 0, or none in
//!   real mode, and #UD;
//! - the instructions that the root's policies decide raise #UD, run as WBINVD, halt the VP in
//!   the HLT activity state where the backend has it and leave it active past the HLT otherwise,
//!   or reset the platform; WBINVD and PAUSE complete;
//! - a MOV to CR0 that exits writes CR0 as the processor does (SDM Vol. 2B, MOV): the bits that
//!   CR0 defines, of the register's low 32 bits outside 64-bit mode, with ET set, and
//!   IA32_EFER.LMA becomes LME ANDed with PG. NW goes to CR0's read shadow only, with PE and PG,
//!   where the root reads it back: the CPU never has it, since with CD it would stop the caches'
//!   coherency (SDM Vol. 3A, table 12-5). It raises #GP where the processor does, and where it
//!   would clear NE, which VMX operation fixes; a write that would leave the root in PAE paging,
//!   switching to it or keeping it, resets the platform, and a write that toggles PG has hv flush
//!   the VP's translations. LMSW loads PE, MP, EM, and TS, but
//!   never clears PE;
//! - a CR4 write that exits raises #GP, and any other control-register access that exits resets
//!   the platform;
//! - a WRMSR that hv makes for the root completes if the CPU takes it, and raises #GP otherwise;
//!   an access of an MSR that doesn't exit, string I/O that hv forwards, and port I/O of a size
//!   that no instruction has go to the caller;
//! - an access to the SMI command port takes the VP's general-purpose registers and CF to the
//!   firmware's SMI handler, and the VP gets what the handler leaves there, but in RSP;
//! - the CPU is asked for what the exit needs and no more, as `Platform`'s preconditions allow;
//! - the hypercall, the ICR, the MTRRs, resets, and the exits that aren't the root's instructions
//!   go to the caller, with the VP unchanged;
//! - no register changes but these.
//!
//! The VP is hv-virt's mock control block (crates/hv-virt/tests/mock), which asserts the trait's
//! preconditions, as hv-vp's own tests of children use it.

use core::array;

use arbitrary::Arbitrary;
use hv_partition::root::cpuid::{self, Regs};
use hv_partition::root::exits::{self as decisions, Effect};
use hv_partition::root::{io, msr};
use hv_virt::block::ControlBlock;
use hv_virt::caps::Intercepts;
use hv_virt::event::Injection;
use hv_virt::exit::{CrOp, Exit, ExitInfo};
use hv_virt::guest::{Activity, Reg, Segment};
use hv_vp::root::{Next, Platform, Policy, SmiRegs, handle};

use crate::root::Config;
use crate::root::io::{Port, Ports};
use crate::root::msrs::{Env, Msr};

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

/// The root's policies (`Policy`), the XCR0 states that the CPU supports, which the root's view
/// takes its own from, and whether the backend enters a VP in the HLT activity state.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
struct Policies {
    cpuid: Config,
    msr: Env,
    io: Ports,
    xcr0: u64,
    supported: u64,
    discovery: [[u32; 4]; 7],
    halt_state: bool,
}

/// An exit: the RAX, RCX, and RDX that the root sets first, if it sets them, what exits, the
/// instruction's length, and what the CPU answers: CPUID's results, whether it takes a WRMSR or a
/// RDMSR, which reads CPUID's EDX:EAX, and what an IN reads.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
struct Step {
    operands: Option<[u64; 3]>,
    kind: Kind,
    len: u8,
    native: [u32; 4],
    taken: bool,
    input: u32,
}

impl Step {
    /// What a RDMSR that the CPU takes reads: CPUID's EDX:EAX.
    fn read(&self) -> u64 {
        (u64::from(self.native[3]) << 32) | u64::from(self.native[0])
    }

    /// What the firmware's SMI handler leaves in the registers: a value of its own in each, made from
    /// CPUID's EDX:EAX, and CF as `taken` says.
    fn smi(&self) -> SmiRegs {
        SmiRegs {
            gpr: array::from_fn(|i| self.read().rotate_left(4 * i as u32) ^ i as u64),
            carry: self.taken,
        }
    }
}

/// What exits: CPUID, XSETBV, one of `EVENTS` or of `INSTRUCTIONS`, mod their number, a
/// control-register access, an MSR access, or port I/O.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Kind {
    Cpuid,
    Xsetbv,
    Event(u8),
    Instruction(u8),
    Cr {
        cr: u8,
        op: Op,
    },
    Msr {
        msr: Msr,
        write: bool,
    },
    Io {
        port: Port,
        size: Width,
        write: bool,
        string: bool,
        rep: bool,
    },
}

/// A port access's size, as the backend decodes it: 1, 2, or 4 bytes, or another that no
/// instruction has.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Width {
    Byte,
    Word,
    Dword,
    Odd(u8),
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
    fn policy(&self) -> Policy {
        let discovery = self
            .discovery
            .map(|[eax, ebx, ecx, edx]| Regs { eax, ebx, ecx, edx });
        Policy {
            cpuid: self.cpuid.cpuid(),
            msr: self.msr.env(),
            msr_config: self.msr.config(),
            io: self.io.config(),
            xcr0: self.xcr0 & self.supported,
            discovery,
            halt_state: self.halt_state,
        }
    }
}

impl Kind {
    fn exit(self, ports: &io::Config) -> Exit {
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
            Kind::Msr { msr, write } => Exit::Msr {
                msr: msr.value(),
                write,
            },
            Kind::Io {
                port,
                size,
                write,
                string,
                rep,
            } => Exit::PortIo {
                port: port.value(ports),
                size: match size {
                    Width::Byte => 1,
                    Width::Word => 2,
                    Width::Dword => 4,
                    Width::Odd(n) => n,
                },
                write,
                string,
                rep,
            },
        }
    }
}

/// What the CPU is asked.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Call {
    Cpuid(u32, u32),
    WriteMsr(u32, u64),
    ReadMsr(u32),
    Xsetbv(u64),
    Wbinvd,
    In(u16, u32),
    Out(u16, u32, u32),
    Config(u16, u32, Option<u32>),
    Smi(u16, u32, bool, SmiRegs),
}

/// The CPU under the root VP: it answers as the step says, records what hv asks of it, and asserts
/// `Platform`'s preconditions, for the root's `policy`.
struct Cpu<'a> {
    step: &'a Step,
    policy: &'a Policy,
    supported: u64,
    calls: Vec<Call>,
}

impl Cpu<'_> {
    /// Asserts that the root's MSR policy answers its RDMSR (`value` is `None`) or WRMSR of `value`
    /// with `outcome`.
    fn msr_passes(&self, msr: u32, value: Option<u64>, outcome: msr::Outcome) {
        let answer = msr::handle(msr, value, &self.policy.msr, &self.policy.msr_config);
        assert_eq!(answer, outcome, "MSR {msr:#x}, {value:#x?}");
    }

    /// Asserts that the root's port policy answers its access of `size` bytes, which an instruction
    /// has, with `outcome`: an IN if `write` is `None`, and an OUT of `write` otherwise.
    fn port_passes(&self, port: u16, size: u32, write: Option<u32>, outcome: io::Outcome) {
        assert!(matches!(size, 1 | 2 | 4), "{size} bytes at {port:#x}");
        let answer = io::handle(port, size, write, false, &self.policy.io);
        assert_eq!(answer, outcome, "{size} bytes at {port:#x}, {write:#x?}");
    }
}

impl Platform for Cpu<'_> {
    fn cpuid(&mut self, leaf: u32, subleaf: u32) -> Regs {
        self.calls.push(Call::Cpuid(leaf, subleaf));
        let [eax, ebx, ecx, edx] = self.step.native;
        Regs { eax, ebx, ecx, edx }
    }

    fn write_msr(&mut self, msr: u32, value: u64) -> bool {
        self.msr_passes(msr, Some(value), msr::Outcome::WriteMsr(value));
        self.calls.push(Call::WriteMsr(msr, value));
        self.step.taken
    }

    fn read_msr(&mut self, msr: u32) -> Option<u64> {
        self.msr_passes(msr, None, msr::Outcome::ReadMsr);
        self.calls.push(Call::ReadMsr(msr));
        self.step.taken.then(|| self.step.read())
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
        self.port_passes(port, size, None, io::Outcome::Forward);
        self.calls.push(Call::In(port, size));
        self.step.input
    }

    fn port_out(&mut self, port: u16, size: u32, value: u32) {
        self.port_passes(port, size, Some(value), io::Outcome::Forward);
        self.calls.push(Call::Out(port, size, value));
    }

    fn config_port(&mut self, port: u16, size: u32, write: Option<u32>) -> u32 {
        self.port_passes(port, size, write, io::Outcome::Config);
        self.calls.push(Call::Config(port, size, write));
        self.step.input
    }

    fn smi(&mut self, port: u16, size: u32, write: bool, regs: SmiRegs) -> SmiRegs {
        let value = write.then_some((regs.gpr[0] & operand(size)) as u32);
        self.port_passes(port, size, value, io::Outcome::Smi);
        self.calls.push(Call::Smi(port, size, write, regs));
        self.step.smi()
    }
}

/// What the model has of the root VP: every register (`Reg`), its activity, its blocking, and
/// CR0's read shadow.
#[derive(Clone, Debug, PartialEq)]
struct Vp {
    regs: Vec<(Reg, u64)>,
    activity: Activity,
    shadow: bool,
    nmi_blocked: bool,
    cr0_shadow: u64,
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
            cr0_shadow: block.cr_ownership().0.shadow,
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
            let (r, calls) = if (0x4000_0000..0x4000_0007).contains(&leaf) {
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
        Exit::Msr { msr: m, write } => model_msr(vp, len, m, write.then_some(edx_eax), p, step),
        Exit::PortIo {
            port,
            size,
            write,
            string,
            ..
        } => model_io(vp, len, (port, u32::from(size), write, string), p, step),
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
/// since VMX operation fixes it. A write that would leave the root in PAE paging, switching to it
/// or keeping it, resets the platform. Any other write completes, and hv flushes the VP's
/// translations if it toggles PG.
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
    if set(PG) && cr4 & PAE != 0 && efer & LME == 0 {
        return Next::Reset;
    }
    vp.complete(len);
    let cr0 = (value & CR0_BITS) | ET;
    vp.set(Reg::Cr0, cr0 & !NW);
    vp.cr0_shadow = cr0 & (PE | NE | NW | PG);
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

/// What hv does with the root's RDMSR (`value` is `None`) or WRMSR of `value` to MSR `m`: an MSR
/// that doesn't exit goes to the caller, and the policy's answer otherwise says whether hv
/// completes the instruction, writes the MSR on the CPU, hands it to the MTRRs' shadow or the
/// ICR's emulation, or raises #GP.
fn model_msr(
    vp: &mut Vp,
    len: u8,
    m: u32,
    value: Option<u64>,
    p: &Policy,
    step: &Step,
) -> (Next, Vec<Call>) {
    if !msr::exits(m, value.is_some(), &p.msr_config) {
        return (Next::Other, vec![]);
    }
    match msr::handle(m, value, &p.msr, &p.msr_config) {
        msr::Outcome::Value(v) => {
            vp.set(Reg::Gpr(0), v & 0xffff_ffff);
            vp.set(Reg::Gpr(2), v >> 32);
            vp.complete(len);
            (ENTER, vec![])
        }
        msr::Outcome::Done => {
            vp.complete(len);
            (ENTER, vec![])
        }
        msr::Outcome::DebugCtl(v) => {
            vp.complete(len);
            vp.set(Reg::DebugCtl, v);
            (ENTER, vec![])
        }
        msr::Outcome::WriteMsr(v) => {
            let next = if step.taken {
                vp.complete(len);
                ENTER
            } else {
                vp.fault(13, true)
            };
            (next, vec![Call::WriteMsr(m, v)])
        }
        msr::Outcome::ReadMsr => {
            let next = if step.taken {
                vp.set(Reg::Gpr(0), step.read() & 0xffff_ffff);
                vp.set(Reg::Gpr(2), step.read() >> 32);
                vp.complete(len);
                ENTER
            } else {
                vp.fault(13, true)
            };
            (next, vec![Call::ReadMsr(m)])
        }
        msr::Outcome::Mtrr => (Next::Mtrr { msr: m, value }, vec![]),
        // Only a write gets here: the policy leaves the ICR's reads native.
        msr::Outcome::Icr => (Next::Icr(value.unwrap_or_default()), vec![]),
        msr::Outcome::Gp => (vp.fault(13, true), vec![]),
    }
}

/// The bits of RAX that port I/O of `size` bytes (1, 2, or 4) names: AL, AX, or EAX.
fn operand(size: u32) -> u64 {
    u64::MAX >> (64 - 8 * size)
}

/// What hv does with the root's port access `(port, size, write, string)`: an access of a size
/// that no instruction has goes to the caller, and the policy's answer otherwise says whether hv
/// raises #GP, leaves string I/O to the caller, answers an IN or drops an OUT itself, forwards the
/// access to the CPU, or makes it with the root's registers, for the firmware's SMI handler.
fn model_io(
    vp: &mut Vp,
    len: u8,
    (port, size, write, string): (u16, u32, bool, bool),
    p: &Policy,
    step: &Step,
) -> (Next, Vec<Call>) {
    if !matches!(size, 1 | 2 | 4) {
        return (Next::Other, vec![]);
    }
    // An IN of EAX zero-extends into RAX, and one of AL or AX keeps the rest.
    let mask = operand(size);
    let rax = vp.reg(Reg::Gpr(0));
    let into = |v: u32| match size {
        4 => u64::from(v),
        _ => (rax & !mask) | (u64::from(v) & mask),
    };
    let value = write.then_some((rax & mask) as u32);
    match io::handle(port, size, value, string, &p.io) {
        io::Outcome::Gp => (vp.fault(13, true), vec![]),
        _ if string => (Next::Other, vec![]),
        io::Outcome::Config => {
            if value.is_none() {
                vp.set(Reg::Gpr(0), into(step.input));
            }
            vp.complete(len);
            (ENTER, vec![Call::Config(port, size, value)])
        }
        io::Outcome::Smi => {
            let flags = vp.reg(Reg::Rflags);
            let found = SmiRegs {
                gpr: array::from_fn(|i| vp.reg(Reg::Gpr(i as u8))),
                carry: flags & 1 != 0,
            };
            let answer = step.smi();
            for (i, &left) in (0..).zip(&answer.gpr).filter(|&(i, _)| i != 4) {
                vp.set(Reg::Gpr(i), left);
            }
            vp.set(Reg::Rflags, flags & !1 | u64::from(answer.carry));
            vp.complete(len);
            (ENTER, vec![Call::Smi(port, size, write, found)])
        }
        io::Outcome::Value(v) => {
            vp.set(Reg::Gpr(0), into(v));
            vp.complete(len);
            (ENTER, vec![])
        }
        io::Outcome::Dropped => {
            vp.complete(len);
            (ENTER, vec![])
        }
        io::Outcome::Forward => {
            let call = match value {
                Some(v) => Call::Out(port, size, v),
                None => {
                    vp.set(Reg::Gpr(0), into(step.input));
                    Call::In(port, size)
                }
            };
            vp.complete(len);
            (ENTER, vec![call])
        }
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
            exit: step.kind.exit(&policy.io),
            insn_len: step.len,
            interrupted: None,
            reason: 0,
        };
        let mut vp = Vp::of(&block);
        let (next, calls) = model(&mut vp, info, &policy, step);
        let mut cpu = Cpu {
            step,
            policy: &policy,
            supported: input.policies.supported,
            calls: Vec::new(),
        };
        let answer = handle(&mut block, info, &policy, &mut cpu).0;
        assert_eq!(answer, next, "{info:?}");
        assert_eq!(cpu.calls, calls, "{info:?}");
        assert_eq!(Vp::of(&block), vp, "{info:?}");
    }
}
