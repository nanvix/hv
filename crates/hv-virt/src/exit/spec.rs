// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

use hv_hwspec::vmx::exit_info::{
    EXIT_EXCEPTION_OR_NMI, EXIT_GETSEC, EXIT_INVD, EXIT_MONITOR, EXIT_MWAIT, EXIT_PAUSE,
    EXIT_RDPMC, EXIT_WBINVD, cr_access,
};
use hv_spec::abi::apic::apic_msr;
use hv_spec::abi::field;
use hv_spec::exit as model;
use hv_spec::exit::handled::reflect;
use hv_spec::prim::CpuId;
use hv_spec::state::{State, Vp};

use crate::guest::Reg;
use crate::guest::spec::Guest;
use crate::nested::spec::perms;
use crate::reflect::DEBUG_CONDITIONS;

use super::*;

verus! {

impl Exit {
    /// An exit as a backend decodes it: general registers numbered 0 to 15, port I/O of 1, 2,
    /// or 4 bytes, and exception vectors below 32 but 18, since a machine check is
    /// `Exit::MachineCheck`. Only #DB and #PF carry a payload, and #DB's holds only debug
    /// conditions. Only INT1, INT3, and INTO are software exceptions.
    pub open spec fn wf(self) -> bool {
        match self {
            Exit::CrAccess { op, .. } => match op {
                CrOp::Write { gpr } => gpr < 16,
                CrOp::Read { gpr } => gpr < 16,
                _ => true,
            },
            Exit::PortIo { size, .. } => size == 1 || size == 2 || size == 4,
            Exit::Exception { vector, error_code, payload, software } => {
                &&& vector < 32 && vector != 18
                &&& vector == 1 ==> payload & !DEBUG_CONDITIONS == 0
                &&& vector != 1 && vector != 14 ==> payload == 0
                &&& software ==> (vector == 1 || vector == 3 || vector == 4) && error_code is None
                    && payload == 0
            },
            _ => true,
        }
    }

    /// The guest ran: every exit but a gated entry and a machine check that failed the entry,
    /// which run nothing and leave the block's launch state as it was (`Processor::enter`).
    pub open spec fn entered(self) -> bool {
        match self {
            Exit::Gated => false,
            Exit::MachineCheck { entry } => !entry,
            _ => true,
        }
    }

    /// hv-spec's report `m` describes the exit in VMX's form, as far as hv-spec's effect of an
    /// exit that hv handles itself reads it (`model::handled_effect`, #2232): the basic exit reason
    /// of the exits that hv-spec has as `Local`, a control register access's qualification
    /// (`cr_reported`), and an exception's basic reason 0, with its vector, its type, a hardware
    /// (3) or a software (5 or 6) exception's, and its error code, if it has one, in its
    /// interruption information, and a hardware #DB's conditions or #PF's address in its
    /// qualification. It says nothing of the other exits.
    pub open spec fn described(self, m: model::ExitInfo) -> bool {
        match self {
            Exit::CrAccess { cr, op } => cr_reported(m, cr, op),
            Exit::Rdpmc => m.reason == EXIT_RDPMC as nat,
            Exit::Mwait => m.reason == EXIT_MWAIT as nat,
            Exit::Monitor => m.reason == EXIT_MONITOR as nat,
            Exit::Getsec => m.reason == EXIT_GETSEC as nat,
            Exit::Invd => m.reason == EXIT_INVD as nat,
            Exit::Wbinvd => m.reason == EXIT_WBINVD as nat,
            Exit::Pause => m.reason == EXIT_PAUSE as nat,
            Exit::Exception { vector, error_code, payload, software } => {
                let q = field(m.qualification, 0, pow2(64));
                &&& m.reason == EXIT_EXCEPTION_OR_NMI as nat
                &&& reflect::vector(m) == vector as nat
                &&& reflect::software(m) == software
                &&& (field(m.interruption_info, 11, 2) == 1) == (error_code is Some)
                &&& error_code matches Some(code) ==> field(
                    m.interruption_error_code,
                    0,
                    0x1_0000_0000,
                ) == code as nat
                &&& vector == 1 && !software ==> q as u64 & reflect::DEBUG_CONDITIONS == payload
                &&& vector == 14 && !software ==> q == payload as nat
            },
            _ => true,
        }
    }

    /// Report `r` with this exit's own fields in VMX's form, as `described` reads them (#2232):
    /// the basic exit reason of the exits that hv-spec has as `Local`, a control register access's
    /// `qualification`, and an exception's basic reason 0, its interruption information, valid
    /// (bit 31), with its vector, its type, 3 for a hardware exception and 6 for a software one,
    /// and its error-code bit, its error code, and its payload as the qualification. It keeps
    /// the rest of `r`, as for every other exit (`proofs::lemma_encoded`).
    pub open spec fn encoded(self, r: model::ExitInfo) -> model::ExitInfo {
        match self {
            Exit::CrAccess { cr, op } => model::ExitInfo {
                qualification: qualification(cr, op) as nat,
                ..r
            },
            Exit::Rdpmc => model::ExitInfo { reason: EXIT_RDPMC as nat, ..r },
            Exit::Mwait => model::ExitInfo { reason: EXIT_MWAIT as nat, ..r },
            Exit::Monitor => model::ExitInfo { reason: EXIT_MONITOR as nat, ..r },
            Exit::Getsec => model::ExitInfo { reason: EXIT_GETSEC as nat, ..r },
            Exit::Invd => model::ExitInfo { reason: EXIT_INVD as nat, ..r },
            Exit::Wbinvd => model::ExitInfo { reason: EXIT_WBINVD as nat, ..r },
            Exit::Pause => model::ExitInfo { reason: EXIT_PAUSE as nat, ..r },
            Exit::Exception { vector, error_code, payload, software } => model::ExitInfo {
                reason: EXIT_EXCEPTION_OR_NMI as nat,
                qualification: payload as nat,
                interruption_info: 0x8000_0000nat + vector as nat + 0x100 * (if software {
                    6nat
                } else {
                    3
                }) + (if error_code is Some {
                    0x800nat
                } else {
                    0
                }),
                interruption_error_code: match error_code {
                    Some(code) => code as nat,
                    None => 0,
                },
                ..r
            },
            _ => r,
        }
    }
}

/// The qualification of an access `op` to control register `cr`, as `cr_reported` decodes it:
/// the register in bits 3:0, the kind of access in bits 5:4, and a MOV's general register in
/// bits 11:8 (SDM Vol. 3C Table 30-3).
pub open spec fn qualification(cr: u8, op: CrOp) -> u64 {
    let (kind, gpr) = match op {
        CrOp::Write { gpr } => (0u64, gpr),
        CrOp::Read { gpr } => (1u64, gpr),
        CrOp::Clts => (2u64, 0u8),
        CrOp::Lmsw { .. } => (3u64, 0u8),
    };
    (cr as u64) | (kind << 4u64) | ((gpr as u64) << 8u64)
}

/// Report `m`'s qualification reports access `op` to control register `cr`, as hv-spec decodes it
/// (hv-hwspec's `vmx::exit_info::cr_access`): the register, the kind of access, and a MOV's general
/// register.
pub open spec fn cr_reported(m: model::ExitInfo, cr: u8, op: CrOp) -> bool {
    let q = cr_access(field(m.qualification, 0, pow2(64)) as u64);
    &&& q.cr == cr as u64
    &&& match op {
        CrOp::Write { gpr } => q.kind is MovTo && q.gpr == gpr,
        CrOp::Read { gpr } => q.kind is MovFrom && q.gpr == gpr,
        CrOp::Clts => q.kind is Clts,
        CrOp::Lmsw { .. } => q.kind is Lmsw,
    }
}

impl ExitInfo {
    /// A well-formed exit, of an instruction of at most 15 bytes.
    pub open spec fn wf(self) -> bool {
        self.exit.wf() && self.insn_len <= 15
    }

    /// The exit is the one that hv-spec's exit report `m` describes, as far as what the VP's
    /// registers keep of it reads: the event whose delivery the report says that the exit cut
    /// short (`model::cut_short`) is the one that hv delivers again
    /// (`event::spec::interruption`), and the report's instruction length is the exit's, which,
    /// when the exit cut a software event's delivery short, is that event's.
    pub open spec fn reports(self, m: model::ExitInfo) -> bool {
        &&& model::cut_short(m) == crate::event::spec::interruption(self.interrupted) as int
        &&& m.instruction_length == self.insn_len as nat
    }

    /// The exit's instruction length is one that an exit report can give with the delivery that
    /// the exit cut short (`reports`): at most 15 bytes, and, where the exit cut a software event's
    /// delivery short, that event's (`event::spec::cut_len`), which hv-spec's `exit::cut_short`
    /// reads from the report's instruction length.
    pub open spec fn reportable(self) -> bool {
        &&& self.insn_len <= 15
        &&& self.interrupted matches Some(Injection::Software { .. }) ==> self.insn_len
            == crate::event::spec::cut_len(self.interrupted)
    }

    /// hv-spec's report of the exit as the backend states it, where no exit reached the processor
    /// or hv puts back the state from before the entry: the delivery that the exit cut short, in
    /// VMX's IDT-vectoring format (`event::spec::encoded`), the exit's instruction length, and the
    /// exit's own fields in VMX's form (`Exit::encoded`). It reports the exit (`reports`) if the
    /// exit is `reportable` (`proofs::lemma_report`).
    pub open spec fn report(self) -> model::ExitInfo {
        let (vectoring, code) = crate::event::spec::encoded(self.interrupted);
        self.exit.encoded(
            model::ExitInfo {
                reason: 0,
                qualification: 0,
                instruction_length: self.insn_len as nat,
                instruction_info: 0,
                interruption_info: 0,
                interruption_error_code: 0,
                idt_vectoring_info: vectoring as nat,
                idt_vectoring_error_code: code as nat,
                guest_physical_address: 0,
                guest_linear_address: 0,
            },
        )
    }
}

/// The vLAPIC operation a stage B child makes on exit `e`, if any. Only MOV reads or writes CR8.
pub open spec fn apic_access(e: Exit) -> Option<model::ApicAccess> {
    match e {
        Exit::Msr { msr, write } if apic_msr(msr as nat) => Some(
            if write {
                model::ApicAccess::Write { msr: msr as nat }
            } else {
                model::ApicAccess::Read { msr: msr as nat }
            },
        ),
        Exit::CrAccess { cr: 8, op: CrOp::Read { .. } } => Some(model::ApicAccess::Cr8Read),
        Exit::CrAccess { cr: 8, op: CrOp::Write { .. } } => Some(model::ApicAccess::Cr8Write),
        _ => None,
    }
}

/// The hv-spec exit that exit `e` of a VP with guest state `g` is, at the root (`root`) or a
/// child. `covered` is the MSR's effective coverage (`model::covers`),
/// `vmm_window` whether a child's window is one that its VMM asked for, `insn` holds the
/// instruction bytes that hv fetched for a child's nested fault or string port I/O (other
/// port I/O carries none), `refused` whether a child's VMCALL is one that hv refuses itself
/// (`Exit::VmcallRefused`), and `halt` what hv decided at a stage B child's HLT, and None
/// elsewhere. For a stage B child (`vlapic`), `result` is the outcome of an
/// access to its vLAPIC; it is unused for other exits. `tsc` is the host's TSC as
/// hv handles an access to an MSR or to the vLAPIC, for the reference counter
/// and the vLAPIC's timer. `observed` is what the CPU answered while hv handled one of the root's
/// intercepts (`model::Observed`), which `model::Exit::RootIntercept` carries; it is unused for a
/// child's exits. A child's gated entry returns the CPU to the root as hv's own
/// `Exit::Yield`. The root's machine check, which hv injects as #MC, is a local step, as an
/// exception that hv reflects is. A child's HLT is stage A's `Exit::Hlt`, which hv forwards, or,
/// with hv's decision, stage B's `Exit::StageBHlt`, where hv keeps the child's halts. The other
/// exits are no exit step: a window of hv's own only leads to injections, hv drops a native INIT,
/// the root's NMIs and gated entries are mailbox work, its hypercalls are the dispatcher's steps,
/// and a reset, after a child's machine check too, ends the system.
pub open spec fn model_exit(
    e: Exit,
    g: Guest,
    root: bool,
    covered: bool,
    vmm_window: bool,
    vlapic: bool,
    insn: Seq<u8>,
    refused: bool,
    halt: Option<model::Halt>,
    result: model::ApicResult,
    tsc: nat,
    observed: model::Observed,
) -> Option<model::Exit> {
    let access = apic_access(e);
    match e {
        _ if !root && vlapic && access is Some => Some(
            model::Exit::Apic { op: access->0, result, tsc },
        ),
        Exit::Cpuid => Some(
            model::Exit::Cpuid {
                leaf: (g.reg(Reg::Gpr(0)) & 0xffff_ffff) as nat,
                subleaf: (g.reg(Reg::Gpr(1)) & 0xffff_ffff) as nat,
            },
        ),
        Exit::InterruptWindow | Exit::NmiWindow => if !root && vmm_window {
            Some(model::Exit::Deliverable)
        } else {
            None
        },
        Exit::Xsetbv => Some(model::Exit::Xsetbv),
        Exit::CrAccess { cr, op } => Some(
            model::Exit::CrAccess {
                cr: match op {
                    CrOp::Clts | CrOp::Lmsw { .. } => 0,
                    _ => cr as nat,
                },
            },
        ),
        Exit::VirtInstruction => Some(model::Exit::VmxInstruction),
        Exit::TimerExpired => Some(model::Exit::PreemptionTimer),
        Exit::Exception { .. } => Some(model::Exit::Local),
        Exit::MachineCheck { .. } => if root {
            Some(model::Exit::Local)
        } else {
            None
        },
        Exit::Msr { msr, write } => Some(
            if covered {
                model::Exit::Msr { msr: msr as nat, write, tsc }
            } else if root {
                model::Exit::RootIntercept { observed }
            } else {
                model::Exit::UnknownMsr { msr: msr as nat }
            },
        ),
        Exit::Mwait
        | Exit::Monitor
        | Exit::Pause
        | Exit::Invd
        | Exit::Wbinvd
        | Exit::Rdpmc
        | Exit::Getsec => Some(
            if root {
                model::Exit::RootIntercept { observed }
            } else {
                model::Exit::Local
            },
        ),
        Exit::Hlt => Some(
            if root {
                model::Exit::RootIntercept { observed }
            } else {
                match halt {
                    Some(decision) => model::Exit::StageBHlt { decision },
                    None => model::Exit::Hlt,
                }
            },
        ),
        Exit::PortIo { string, .. } => Some(
            if root {
                model::Exit::RootIntercept { observed }
            } else {
                model::Exit::PortIo {
                    insn: if string {
                        insn
                    } else {
                        Seq::empty()
                    },
                }
            },
        ),
        Exit::NestedFault { gpa, access, reserved, .. } => Some(
            if root {
                model::Exit::RootIntercept { observed }
            } else {
                model::Exit::Mmio {
                    gfn: (gpa / 4096) as nat,
                    access: perms(access),
                    refused: reserved,
                    insn,
                }
            },
        ),
        Exit::ExternalInterrupt => if root {
            None
        } else {
            Some(model::Exit::ExternalInterrupt)
        },
        Exit::Nmi => if root {
            None
        } else {
            Some(model::Exit::Nmi)
        },
        Exit::Hypercall => if root {
            None
        } else if refused {
            Some(model::Exit::VmcallRefused)
        } else {
            Some(model::Exit::Vmcall)
        },
        Exit::TripleFault | Exit::Unsupported { .. } => if root {
            None
        } else {
            Some(model::Exit::TripleFault)
        },
        Exit::Gated => if root {
            None
        } else {
            Some(model::Exit::Yield)
        },
        _ => None,
    }
}

/// The state after hv serves exit `x` of the VP that `cpu` runs: CPUID returns its result, a
/// child's access to the hypercall page's MSRs reads or writes its partition's
/// (`model::page_access`), and to the VP index's or reference time's MSRs reads its VP's or its
/// partition's values, or writes the reference TSC MSR (`model::time::time_access`), a stage B HLT
/// leaves the VP halted on its CPU for the injection that wakes it, or ends the run, as hv decided
/// (`after_halt`), a vLAPIC access takes its own step (`apic_served`, which ends the run for an EOI
/// broadcast), and any other exit has its effect on the VP's own state, which keeps running.
/// `info` is what the hardware reported about the exit beyond `x`.
pub open spec fn served(s: State, cpu: CpuId, x: model::Exit, info: model::ExitInfo) -> State {
    let v = s.running(cpu);
    match x {
        model::Exit::Cpuid { leaf, subleaf } => s.with_vp(
            v,
            Vp {
                regs: model::cpuid_return(
                    s.vp(v).regs,
                    model::cpuid_result(s, v, leaf, subleaf),
                    info,
                ),
                ..s.vp(v)
            },
        ),
        model::Exit::StageBHlt { decision } => model::after_halt(s, cpu, decision, info),
        model::Exit::Apic { op, result, .. } => model::apic_served(s, cpu, x, op, result, info),
        model::Exit::Msr { msr, write, tsc } => if model::page_exit(v, x) {
            model::page_access(s, v, msr, write, info)
        } else if model::time::time_exit(v, x) {
            model::time::time_access(s, v, msr, write, tsc, info)
        } else {
            model::handled(s, v, x, info)
        },
        _ => model::handled(s, v, x, info),
    }
}

/// Disposition `d` of an exit is what hv-spec's exit `x` does, with what the hardware reported
/// about it (`info`): return the CPU to the root, or serve the exit (`served`). Serving a stage B
/// HLT or broadcasting an EOI can itself end the run. A window of hv's own, a dropped exit, an
/// NMI or a hypercall at the root, and a reset take no exit step.
pub open spec fn agrees(
    s: State,
    cpu: CpuId,
    d: Disposition,
    x: Option<model::Exit>,
    info: model::ExitInfo,
) -> bool {
    match d {
        Disposition::ToRoot => x matches Some(step) && model::exit(
            s,
            model::to_root(s, cpu, step, info),
            cpu,
            step,
            info,
        ),
        Disposition::Handle => x matches Some(step) && model::exit(
            s,
            served(s, cpu, step, info),
            cpu,
            step,
            info,
        ),
        Disposition::Deliver => x matches Some(step) ==> model::exit(
            s,
            served(s, cpu, step, info),
            cpu,
            step,
            info,
        ),
        _ => x is None,
    }
}

/// The state once hv has handled exit `x` of the VP that `cpu` runs: hv-spec's step for `x`
/// (`served`), or none for a window of hv's own, as `agrees` has it for `Handle` and `Deliver`.
pub open spec fn after_handled(
    s: State,
    cpu: CpuId,
    x: Option<model::Exit>,
    info: model::ExitInfo,
) -> State {
    match x {
        Some(step) => served(s, cpu, step, info),
        None => s,
    }
}

/// The state once hv has handled exit `x` of the child that `cpu` runs and then returned the CPU
/// to the root on its own: hv-spec's `Exit::Yield`, with the same `info`. hv does so after it
/// reflects an exception whose exit interrupted a delivery (`reflect::reflection`'s `to_root`),
/// and after `HANDLED_LIMIT` exits in a row that it handled itself.
pub open spec fn yielded(
    s: State,
    cpu: CpuId,
    x: Option<model::Exit>,
    info: model::ExitInfo,
) -> State {
    model::to_root(after_handled(s, cpu, x, info), cpu, model::Exit::Yield, info)
}

} // verus!
