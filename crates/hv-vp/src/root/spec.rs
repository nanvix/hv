// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What `handle` does to the root VP, as a function of its guest state, the exit, the root's
//! policies, and what the CPU answered (`Observed`).

use vstd::prelude::*;

use hv_hwspec::cr::{CrState, xsetbv_faults};
use hv_partition::root::cpuid::spec::view;
use hv_partition::root::io::spec as io;
use hv_partition::root::msr::spec as msr;

use super::*;

verus! {

/// Whether the guest runs in 64-bit mode: IA32_EFER.LMA (bit 10) and CS.L (bit 13 of its access
/// rights).
pub open spec fn long_mode(g: Guest) -> bool {
    g.reg(Reg::Efer) & 0x400 != 0 && g.reg(Reg::Attributes(Segment::Cs)) & 0x2000 != 0
}

/// RIP after an instruction of `len` bytes at `rip`, which wraps at 32 bits outside 64-bit mode.
pub open spec fn advance(rip: u64, len: u8, long: bool) -> u64 {
    let next = (rip as u128 + len as u128) as u64;
    if long {
        next
    } else {
        next & 0xffff_ffff
    }
}

/// The processor raises a single-step trap after the guest's instruction: RFLAGS.TF (bit 8) is
/// set, and IA32_DEBUGCTL.BTF (bit 1), which keeps single steps for branches, is clear. hv
/// completes no branch.
pub open spec fn single_steps(g: Guest) -> bool {
    g.reg(Reg::Rflags) & 0x100 != 0 && g.reg(Reg::DebugCtl) & 0x2 == 0
}

/// The pending debug exceptions once an instruction completes: B0 to B3 stay, and single step
/// (bit 4) is pending exactly when the instruction raises it.
pub open spec fn stepped(pending: u64, steps: bool) -> u64 {
    (pending & 0xf) | if steps {
        0x10u64
    } else {
        0u64
    }
}

/// The guest once hv has completed its instruction of `len` bytes: RIP past it, the blocking by
/// STI or MOV SS that it was under over, the single-step trap that it raises pending, and
/// RFLAGS.RF clear.
pub open spec fn completed(g: Guest, len: u8) -> Guest {
    let pending = stepped(g.reg(Reg::PendingDebug), single_steps(g));
    Guest {
        shadow: false,
        ..g.with_reg(Reg::Rip, advance(g.reg(Reg::Rip), len, long_mode(g))).with_reg(
            Reg::PendingDebug,
            pending,
        ).with_reg(Reg::Rflags, g.reg(Reg::Rflags) & !RFLAGS_RF)
    }
}

/// EDX:EAX, the operand of WRMSR and XSETBV.
pub open spec fn edx_eax(g: Guest) -> u64 {
    ((g.reg(Reg::Gpr(2)) & 0xffff_ffff) << 32) | (g.reg(Reg::Gpr(0)) & 0xffff_ffff)
}

/// The guest with RDMSR's result `v` in EDX:EAX, whose high halves it clears.
pub open spec fn with_edx_eax(g: Guest, v: u64) -> Guest {
    g.with_reg(Reg::Gpr(0), v & 0xffff_ffff).with_reg(Reg::Gpr(2), v >> 32)
}

/// RAX after an IN of `size` bytes that read `v`: AL or AX take it, and EAX zero-extends it.
pub open spec fn rax_after_in(rax: u64, size: u32, v: u32) -> u64 {
    if size == 1 {
        (rax & !0xffu64) | (v as u64 & 0xff)
    } else if size == 2 {
        (rax & !0xffffu64) | (v as u64 & 0xffff)
    } else {
        v as u64
    }
}

/// What an OUT of `size` bytes writes: AL, AX, or EAX.
pub open spec fn out_value(rax: u64, size: u32) -> u32 {
    if size == 1 {
        (rax & 0xff) as u32
    } else if size == 2 {
        (rax & 0xffff) as u32
    } else {
        (rax & 0xffff_ffff) as u32
    }
}

/// What CPUID leaf `leaf`, subleaf `subleaf`, returns to the root: hv's discovery leaves for
/// 4000_0000H to 4000_0006H, and otherwise the root's view of the CPU's results `native`.
pub open spec fn cpuid_answer(g: Guest, leaf: u32, subleaf: u32, native: Regs, p: Policy) -> Regs {
    if 0x4000_0000 <= leaf < 0x4000_0007 {
        p.discovery[leaf - 0x4000_0000]
    } else {
        view(leaf, subleaf, native, g.reg(Reg::Cr4), p.cpuid)
    }
}

/// Whether the guest runs in real mode: CR0.PE (bit 0) clear. hv's VMCSs use unrestricted guest,
/// so the guest's CR0.PE is its own.
pub open spec fn real_mode(g: Guest) -> bool {
    g.reg(Reg::Cr0) & 1 == 0
}

/// #GP for the guest `g`: with error code 0, except in real mode, where exceptions push no error
/// code and VM entry refuses to deliver one with unrestricted guest (SDM Vol. 3C §27.2.1.3).
pub open spec fn gp_injection(g: Guest) -> Injection {
    Injection::Exception {
        vector: 13,
        error_code: if real_mode(g) {
            None
        } else {
            Some(0)
        },
    }
}

pub open spec fn gp(g: Guest) -> Next {
    Next::Enter { raise: Some(gp_injection(g)) }
}

pub open spec fn ud_injection() -> Injection {
    Injection::Exception { vector: 6, error_code: None }
}

pub open spec fn ud() -> Next {
    Next::Enter { raise: Some(ud_injection()) }
}

/// The guest once hv raised a fault in it: RFLAGS.RF set, as delivering a fault sets it in the
/// RFLAGS image that it pushes (SDM Vol. 3A §6.12.1), so that the instruction's retry after IRET
/// skips an instruction breakpoint on it.
pub open spec fn faulted(g: Guest) -> Guest {
    g.with_reg(Reg::Rflags, g.reg(Reg::Rflags) | RFLAGS_RF)
}

pub open spec fn done(g: Guest, len: u8) -> (Guest, Next) {
    (completed(g, len), Next::Enter { raise: None })
}

pub open spec fn cpuid_step(g: Guest, len: u8, p: Policy, o: Observed) -> (Guest, Next) {
    let r = cpuid_answer(g, g.reg(Reg::Gpr(0)) as u32, g.reg(Reg::Gpr(1)) as u32, o.native, p);
    let g = g.with_reg(Reg::Gpr(0), r.eax as u64).with_reg(Reg::Gpr(3), r.ebx as u64).with_reg(
        Reg::Gpr(1),
        r.ecx as u64,
    ).with_reg(Reg::Gpr(2), r.edx as u64);
    done(g, len)
}

/// The root's RDMSR, or WRMSR if `write`, of MSR `m`, by the root's MSR policy. A WRMSR to
/// IA32_DEBUGCTL retires before hv writes the MSR, so the single-step trap after it goes by BTF as
/// it was, as hv-svm's completion of a guest's write has it: the state at an instruction's start
/// decides its single step, as the SDM says of TF (Vol. 3B §18.3.1.4). Which BTF the hardware uses
/// is one of #2073's checks.
pub open spec fn msr_step(g: Guest, len: u8, m: u32, write: bool, p: Policy, o: Observed) -> (
    Guest,
    Next,
) {
    let value = if write {
        Some(edx_eax(g))
    } else {
        None
    };
    if !msr::exits(m, write, p.msr_config) {
        (g, Next::Other)
    } else {
        match msr::handle(m, value, p.msr, p.msr_config) {
            hv_partition::root::msr::Outcome::Value(v) => done(with_edx_eax(g, v), len),
            hv_partition::root::msr::Outcome::Done => done(g, len),
            hv_partition::root::msr::Outcome::DebugCtl(v) => (
                completed(g, len).with_reg(Reg::DebugCtl, v),
                Next::Enter { raise: None },
            ),
            hv_partition::root::msr::Outcome::WriteMsr(_) => if o.taken {
                done(g, len)
            } else {
                (faulted(g), gp(g))
            },
            hv_partition::root::msr::Outcome::Mtrr => (g, Next::Mtrr { msr: m, value }),
            hv_partition::root::msr::Outcome::Icr => (g, Next::Icr(edx_eax(g))),
            hv_partition::root::msr::Outcome::ReadMsr => if o.taken {
                done(with_edx_eax(g, o.read), len)
            } else {
                (faulted(g), gp(g))
            },
            hv_partition::root::msr::Outcome::Gp => (faulted(g), gp(g)),
        }
    }
}

/// The guest with the first `n` of the registers `gpr`, but for RSP (4).
pub open spec fn with_gprs(g: Guest, gpr: Seq<u64>, n: nat) -> Guest
    decreases n,
{
    if n == 0 {
        g
    } else {
        let g = with_gprs(g, gpr, (n - 1) as nat);
        if n - 1 == 4 {
            g
        } else {
            g.with_reg(Reg::Gpr((n - 1) as u8), gpr[n - 1])
        }
    }
}

/// The guest once it has what the firmware's SMI handler left in its registers: `answer`'s
/// general-purpose ones, but for RSP, and CF.
pub open spec fn smi_answered(g: Guest, answer: SmiRegs) -> Guest {
    let g = with_gprs(g, answer.gpr@, 16);
    let carry = if answer.carry {
        1u64
    } else {
        0
    };
    g.with_reg(Reg::Rflags, g.reg(Reg::Rflags) & !1u64 | carry)
}

pub open spec fn io_step(
    g: Guest,
    len: u8,
    port: u16,
    size: u8,
    write: bool,
    string: bool,
    p: Policy,
    o: Observed,
) -> (Guest, Next) {
    let size = size as u32;
    let rax = g.reg(Reg::Gpr(0));
    if !(size == 1 || size == 2 || size == 4) {
        (g, Next::Other)
    } else {
        let value = if write {
            Some(out_value(rax, size))
        } else {
            None
        };
        let out = io::handle(port, size, value, string, p.io);
        if out is Gp {
            (faulted(g), gp(g))
        } else if string {
            (g, Next::Other)
        } else {
            match out {
                hv_partition::root::io::Outcome::Value(v) => done(
                    g.with_reg(Reg::Gpr(0), rax_after_in(rax, size, v)),
                    len,
                ),
                hv_partition::root::io::Outcome::Dropped => done(g, len),
                hv_partition::root::io::Outcome::Forward => if write {
                    done(g, len)
                } else {
                    done(g.with_reg(Reg::Gpr(0), rax_after_in(rax, size, o.input)), len)
                },
                // hv's configuration lock completes the access (`Platform::config_port`), as
                // `io::config` decides: an IN gets its value, which is all ones from a hidden
                // function.
                hv_partition::root::io::Outcome::Config => if write {
                    done(g, len)
                } else {
                    done(g.with_reg(Reg::Gpr(0), rax_after_in(rax, size, o.input)), len)
                },
                // hv's glue makes the access (`Platform::smi`), with the root's registers, and the root
                // gets what the firmware's SMI handler leaves in them, an IN's value in RAX with it.
                hv_partition::root::io::Outcome::Smi => done(smi_answered(g, o.smi->0), len),
                hv_partition::root::io::Outcome::Gp => (faulted(g), gp(g)),
            }
        }
    }
}

/// What `hv_partition::root::exits::decide` says about exit `e`, applied to the guest, where the
/// backend enters a vCPU in the HLT activity state if `halt_state`: HLT halts the vCPU there, and
/// otherwise leaves it active, past the HLT.
pub open spec fn decided(g: Guest, len: u8, e: exits::Exit, halt_state: bool) -> (Guest, Next) {
    match exits::spec_decide(e) {
        Effect::Ud => (faulted(g), ud()),
        Effect::Wbinvd => done(g, len),
        Effect::Halt => (
            Guest {
                activity: if halt_state {
                    Activity::Halted
                } else {
                    Activity::Active
                },
                ..completed(g, len)
            },
            Next::Enter { raise: None },
        ),
        Effect::Reset => (g, Next::Reset),
        _ => (faulted(g), gp(g)),
    }
}

/// The state that the root's MOV to CR0 runs in: its CR0, CR3, CR4, IA32_EFER, CS.L, and whether
/// TR holds a 16-bit TSS (type 1 or 3).
pub open spec fn cr_state(g: Guest) -> CrState {
    let tr = g.reg(Reg::Attributes(Segment::Tr)) & 0xf;
    CrState {
        cr0: g.reg(Reg::Cr0),
        cr3: g.reg(Reg::Cr3),
        cr4: g.reg(Reg::Cr4),
        efer: g.reg(Reg::Efer),
        cs_l: g.reg(Reg::Attributes(Segment::Cs)) & 0x2000 != 0,
        tr_16bit: tr == 1 || tr == 3,
    }
}

/// hv enters the root VP again with nothing to raise in it: the instruction completed.
pub open spec fn resumes(n: Next) -> bool {
    match n {
        Next::Enter { raise } => raise is None,
        Next::Flush => true,
        _ => false,
    }
}

/// The root's MOV to CR0 from general register `gpr`, of its low 32 bits outside 64-bit mode, as
/// `hv_partition::root::cr` decides it: #GP, a platform reset, or the instruction completed with
/// the new CR0 and IA32_EFER, and a flush of the VP's translations if PG changed. The VP runs with
/// the new CR0's NW clear, and its read shadow holds the new PE, NW, and PG, so the root reads
/// back the CR0 that it wrote (`cr::proofs::lemma_cr0_nw`).
pub open spec fn mov_to_cr0(g: Guest, len: u8, gpr: u8) -> (Guest, Next) {
    let source = g.reg(Reg::Gpr(gpr));
    let value = if long_mode(g) {
        source
    } else {
        source & 0xffff_ffff
    };
    match cr::spec::cr0_write(cr_state(g), value) {
        Cr0Write::Gp => (faulted(g), gp(g)),
        Cr0Write::Unsupported => (g, Next::Reset),
        Cr0Write::Write { cr0, efer } => (
            Guest {
                cr0_owned: Owned { shadow: cr::spec::cr0_shadow(cr0, cr0), ..g.cr0_owned },
                ..completed(g, len).with_reg(Reg::Cr0, cr::spec::cr0_runs(cr0)).with_reg(
                    Reg::Efer,
                    efer,
                )
            },
            if (cr0 ^ g.reg(Reg::Cr0)) & CR0_PG != 0 {
                Next::Flush
            } else {
                Next::Enter { raise: None }
            },
        ),
    }
}

/// The root's LMSW of `source`, completed with CR0 as `hv_partition::root::cr` gives it.
pub open spec fn lmsw(g: Guest, len: u8, source: u16) -> (Guest, Next) {
    (
        completed(g, len).with_reg(Reg::Cr0, cr::spec::cr0_lmsw(g.reg(Reg::Cr0), source)),
        Next::Enter { raise: None },
    )
}

/// What `handle` does with exit `info` of the root VP whose guest state is `g`, by the root's
/// policies `p`, where the CPU answered `o`: the VP's new guest state, and what comes next.
pub open spec fn step(g: Guest, info: ExitInfo, p: Policy, o: Observed) -> (Guest, Next) {
    let len = info.insn_len;
    match info.exit {
        Exit::Cpuid => cpuid_step(g, len, p, o),
        Exit::Msr { msr: m, write } => msr_step(g, len, m, write, p, o),
        Exit::PortIo { port, size, write, string, .. } => io_step(
            g,
            len,
            port,
            size,
            write,
            string,
            p,
            o,
        ),
        Exit::Xsetbv => if xsetbv_faults(g.reg(Reg::Gpr(1)) as u32, edx_eax(g), p.xcr0) {
            (faulted(g), gp(g))
        } else {
            done(g, len)
        },
        Exit::CrAccess { cr, op } => match op {
            CrOp::Write { gpr } => if cr == 0 && gpr < 16 {
                mov_to_cr0(g, len, gpr)
            } else if cr == 4 {
                (faulted(g), gp(g))
            } else {
                (g, Next::Reset)
            },
            CrOp::Lmsw { source } => if cr == 0 {
                lmsw(g, len, source)
            } else {
                (g, Next::Reset)
            },
            _ => (g, Next::Reset),
        },
        Exit::Invd => decided(g, len, exits::Exit::Invd, p.halt_state),
        Exit::Getsec => decided(g, len, exits::Exit::Getsec, p.halt_state),
        Exit::VirtInstruction => decided(g, len, exits::Exit::Vmx, p.halt_state),
        Exit::Hlt => decided(g, len, exits::Exit::Hlt, p.halt_state),
        Exit::Monitor => decided(g, len, exits::Exit::Monitor, p.halt_state),
        Exit::Mwait => decided(g, len, exits::Exit::Mwait, p.halt_state),
        Exit::TripleFault => decided(g, len, exits::Exit::TripleFault, p.halt_state),
        Exit::Wbinvd | Exit::Pause => done(g, len),
        Exit::Hypercall => (g, Next::Hypercall),
        Exit::NestedFault { .. }
        | Exit::NestedMisconfig { .. }
        | Exit::Unsupported { .. }
        | Exit::Exception { .. } => (g, Next::Reset),
        _ => (g, Next::Other),
    }
}

} // verus!
