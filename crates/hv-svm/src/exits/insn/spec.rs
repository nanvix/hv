// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the backend makes of an intercepted instruction whose bytes it decodes
//! (`exits::insn::complete`), by hv-hwspec's models of the instructions' encodings (`insn`) and of
//! what SVM's exits report (`svm::exit`).

use hv_hwspec::bits::bit;
use hv_hwspec::insn::{Insn, Mode, lock_allowed, operand_size, prefix_len, prefixes_ok};
use hv_hwspec::svm::exit::{
    VMEXIT_CPUID, VMEXIT_CR0_READ, VMEXIT_CR0_SEL_WRITE, VMEXIT_CR0_WRITE, VMEXIT_CR4_READ,
    VMEXIT_CR4_WRITE, VMEXIT_CR8_READ, VMEXIT_CR8_WRITE, VMEXIT_EXCP0, VMEXIT_HLT, VMEXIT_ICEBP,
    VMEXIT_INVD, VMEXIT_IOIO, VMEXIT_MONITOR, VMEXIT_MSR, VMEXIT_MWAIT, VMEXIT_MWAIT_CONDITIONAL,
    VMEXIT_PAUSE, VMEXIT_RDPMC, VMEXIT_VMMCALL, VMEXIT_WBINVD, VMEXIT_XSETBV, ioio_info, msr_write,
};
use hv_virt::event::Injection;
use hv_virt::exit::Exit;
use hv_virt::guest::spec::Guest;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

use crate::block::complete::mode;
use crate::block::entry::spec::v86;
use crate::decode::spec::{decoded, legacy};
use crate::exits::Handled;
use crate::intercepts::DB;

verus! {

/// The instruction that `bytes` start with in code `mode`, if they encode one of the model's
/// (`insn::encodes`, which `decoded` gives exactly): which it is, its length, and whether LOCK is
/// among its prefixes.
pub open spec fn instruction(mode: Mode, bytes: Seq<u8>) -> Option<(Insn, nat, bool)> {
    match decoded(mode, bytes) {
        Some((insn, body)) => if prefixes_ok(legacy(bytes)) {
            Some((insn, prefix_len(mode, bytes) + body, legacy(bytes).contains(0xf0u8)))
        } else {
            None
        },
        None => None,
    }
}

/// Whether instruction `insn` is one that exits with code `code`, and RDMSR or WRMSR one that
/// exits with EXITINFO1 `info1`, 0 or 1 (`svm::exit::msr_write`), by the intercepts that hv's
/// blocks may set (Table 15-7, Appendix C): MOV from CR0, CR4, or CR8 by their read intercepts,
/// SMSW by CR0's; MOV to them by their write intercepts, and to CR0 by its selective one too; CLTS
/// by CR0's write intercept, and LMSW by both of CR0's; MONITORX and MWAITX by MONITOR's and
/// MWAIT's, and MWAIT also by its conditional intercept; WBNOINVD by WBINVD's; and INT3 and INTO
/// by #BP's and #OF's exception intercepts.
pub open spec fn kind(code: u64, info1: u64, insn: Insn) -> bool {
    match insn {
        Insn::MovFromCr { cr, .. } => {
            ||| cr == 0 && code == VMEXIT_CR0_READ
            ||| cr == 4 && code == VMEXIT_CR4_READ
            ||| cr == 8 && code == VMEXIT_CR8_READ
        },
        Insn::Smsw { .. } => code == VMEXIT_CR0_READ,
        Insn::MovToCr { cr, .. } => {
            ||| cr == 0 && (code == VMEXIT_CR0_WRITE || code == VMEXIT_CR0_SEL_WRITE)
            ||| cr == 4 && code == VMEXIT_CR4_WRITE
            ||| cr == 8 && code == VMEXIT_CR8_WRITE
        },
        Insn::Clts => code == VMEXIT_CR0_WRITE,
        Insn::Lmsw { .. } => code == VMEXIT_CR0_WRITE || code == VMEXIT_CR0_SEL_WRITE,
        Insn::Rdpmc => code == VMEXIT_RDPMC,
        Insn::Cpuid => code == VMEXIT_CPUID,
        Insn::Invd => code == VMEXIT_INVD,
        Insn::Pause => code == VMEXIT_PAUSE,
        Insn::Hlt => code == VMEXIT_HLT,
        Insn::Rdmsr => code == VMEXIT_MSR && msr_write(info1) == Some(false),
        Insn::Wrmsr => code == VMEXIT_MSR && msr_write(info1) == Some(true),
        Insn::Vmmcall => code == VMEXIT_VMMCALL,
        Insn::Icebp => code == VMEXIT_ICEBP,
        Insn::Wbinvd | Insn::Wbnoinvd => code == VMEXIT_WBINVD,
        Insn::Monitor | Insn::Monitorx => code == VMEXIT_MONITOR,
        Insn::Mwait | Insn::Mwaitx => code == VMEXIT_MWAIT || code == VMEXIT_MWAIT_CONDITIONAL,
        Insn::Xsetbv => code == VMEXIT_XSETBV,
        Insn::Int3 => code == VMEXIT_EXCP0 + 3,
        Insn::Into => code == VMEXIT_EXCP0 + 4,
        Insn::IntN(_) => false,
    }
}

/// What XSETBV does in guest `g` before VMX's exit would, and SVM's intercept doesn't
/// (`intercepts::privilege_may_exit`, Vol. 3's XSETBV): #UD with CR4.OSXSAVE (bit 18) clear, which
/// VMX checks in the register itself, not its read shadow; #GP(0) above CPL 0, which is SS.DPL in
/// hv-virt's view (the VMCB's CPL field, §15.5.1), or in virtual-8086 mode (`entry::spec::v86`:
/// RFLAGS.VM in protected mode, outside long mode, since real and long mode ignore VM); and
/// otherwise the interface's exit, whose handler checks the new XCR0.
pub open spec fn xsetbv(g: Guest) -> Handled {
    if !bit(g.reg(Reg::Cr4), 18) {
        Handled::Raise { vector: 6, error_code: None }
    } else if (g.reg(Reg::Attributes(Segment::Ss)) >> 5u64) & 3 != 0 || v86(g.state()) {
        Handled::Raise { vector: 13, error_code: Some(0) }
    } else {
        Handled::Exit(Exit::Xsetbv)
    }
}

/// What the backend makes itself of instruction `insn`, of `len` bytes, in guest `g`: the
/// interface's exit of each instruction that has one, with XSETBV's checks first (`xsetbv`); #UD
/// for MONITORX and MWAITX, which hv hides; the software exceptions of INT3 and INTO; and ICEBP's
/// #DB, the interface's exit of INT1 where the block intercepts #DB, as VMX reports it, and
/// otherwise the #DB that hv delivers, as a software exception past the instruction, which skips
/// INT n's privilege check (§15.20).
pub open spec fn local(g: Guest, insn: Insn, len: u8) -> Handled {
    match insn {
        Insn::Cpuid => Handled::Exit(Exit::Cpuid),
        Insn::Hlt => Handled::Exit(Exit::Hlt),
        Insn::Pause => Handled::Exit(Exit::Pause),
        Insn::Invd => Handled::Exit(Exit::Invd),
        Insn::Wbinvd | Insn::Wbnoinvd => Handled::Exit(Exit::Wbinvd),
        Insn::Rdpmc => Handled::Exit(Exit::Rdpmc),
        Insn::Monitor => Handled::Exit(Exit::Monitor),
        Insn::Mwait => Handled::Exit(Exit::Mwait),
        Insn::Monitorx | Insn::Mwaitx => Handled::Raise { vector: 6, error_code: None },
        Insn::Xsetbv => xsetbv(g),
        Insn::Int3 => Handled::Exit(
            Exit::Exception { vector: 3, error_code: None, payload: 0, software: true },
        ),
        Insn::Into => Handled::Exit(
            Exit::Exception { vector: 4, error_code: None, payload: 0, software: true },
        ),
        Insn::Icebp => if g.intercepts.exceptions & DB != 0 {
            Handled::Exit(
                Exit::Exception { vector: 1, error_code: None, payload: 0, software: true },
            )
        } else {
            Handled::Deliver(Injection::Software { vector: 1, insn_len: len, exception: true })
        },
        _ => Handled::Unsupported,
    }
}

/// The length of the instruction at RIP `rip` whose next RIP is `next`, in code `mode`: their
/// difference, wrapped as RIP is in that code, at 64 bits in 64-bit code, and at EIP's 32
/// elsewhere, whatever CS.D says, as `block::complete::next_rip` retires the instruction. So a
/// next IP that wrapped at 16 bits gives no length.
pub open spec fn next_len(mode: Mode, rip: u64, next: u64) -> u64 {
    let diff = if next >= rip {
        (next - rip) as u64
    } else {
        (next + 0x1_0000_0000_0000_0000 - rip) as u64
    };
    match mode {
        Mode::Long => diff,
        Mode::Legacy { .. } => diff & 0xffff_ffff,
    }
}

/// What an IOIO exit with EXITINFO1 `info1` and EXITINFO2 `info2` is, in guest `g` in code `mode`,
/// whose bytes at RIP are `bytes`, and the instruction's length, from EXITINFO2's next RIP
/// (§15.10.2): the interface's port I/O, as EXITINFO1 describes it (`svm::exit::ioio_info`); #UD
/// for a LOCK prefix, which IN, OUT, INS, and OUTS check only after the intercept, wherever it is
/// among the bytes before the instruction's last: its prefixes, even after a REX that it then
/// voids, and the opcode of the forms with an 8-bit port, whose last byte is the port; and
/// unsupported where EXITINFO1 gives no single operand size, the length isn't 1 to 15, or the
/// bytes don't reach as far, since a LOCK could hide in the rest.
pub open spec fn port_io(g: Guest, mode: Mode, info1: u64, info2: u64, bytes: Seq<u8>) -> (
    Handled,
    u8,
) {
    let len = next_len(mode, g.reg(Reg::Rip), info2);
    let info = ioio_info(info1);
    if len == 0 || len > 15 || info.size is None || bytes.len() < len - 1 {
        (Handled::Unsupported, 0)
    } else if bytes.take(len - 1).contains(0xf0u8) {
        (Handled::Raise { vector: 6, error_code: None }, len as u8)
    } else {
        let exit = Exit::PortIo {
            port: info.port,
            size: info.size->Some_0 as u8,
            write: !info.input,
            string: info.string,
            rep: info.rep,
        };
        (Handled::Exit(exit), len as u8)
    }
}

/// Where an intercepted instruction goes (`step`): to one of the hooks, which gets the instruction
/// and its length, with its operand size (SMSW's) for `cr::complete`, and whether it's WRMSR for
/// `msr::complete`; or to the backend's own result. Each has the instruction's length.
pub enum Step {
    Cr { insn: Insn, len: u8, size: u8 },
    Msr { write: bool, len: u8 },
    Vmmcall { len: u8 },
    Done(Handled, u8),
}

/// What the backend makes of the instruction that exited with SVM exit code `code`, EXITINFO1
/// `info1`, and EXITINFO2 `info2`, in guest `g`, whose bytes at RIP are `bytes`: port I/O by its
/// EXITINFO (`port_io`); otherwise the instruction that the bytes encode in the guest's code mode
/// (`instruction`), refused unless the exit code names its kind (`kind`), with #UD for a LOCK that
/// it can't take (`insn::lock_allowed`), which SVM's intercepts can come before
/// (`intercepts::lock_may_exit`), and then by its hook or by the backend (`local`).
pub open spec fn step(g: Guest, code: u64, info1: u64, info2: u64, bytes: Seq<u8>) -> Step {
    let mode = mode(g);
    if code == VMEXIT_IOIO {
        let (h, len) = port_io(g, mode, info1, info2, bytes);
        Step::Done(h, len)
    } else {
        match instruction(mode, bytes) {
            None => Step::Done(Handled::Unsupported, 0),
            Some((insn, len, lock)) => {
                let l = len as u8;
                if !kind(code, info1, insn) {
                    Step::Done(Handled::Unsupported, 0)
                } else if lock && !lock_allowed(insn) {
                    Step::Done(Handled::Raise { vector: 6, error_code: None }, l)
                } else {
                    match insn {
                        Insn::MovFromCr { .. }
                        | Insn::MovToCr { .. }
                        | Insn::Clts
                        | Insn::Lmsw { .. }
                        | Insn::Smsw { .. } => Step::Cr {
                            insn,
                            len: l,
                            size: operand_size(mode, bytes) as u8,
                        },
                        Insn::Rdmsr | Insn::Wrmsr => Step::Msr { write: insn is Wrmsr, len: l },
                        Insn::Vmmcall => Step::Vmmcall { len: l },
                        _ => Step::Done(local(g, insn, l), l),
                    }
                }
            },
        }
    }
}

} // verus!
