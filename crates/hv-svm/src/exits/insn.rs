// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The intercepted instructions (V8e; docs/architecture/svm-control-blocks.md, "Exits"): the exits
//! that V8d leaves to the run path (`exits::decode::spec::fetched`), and INT3's and INTO's #BP and
//! #OF, whose bytes the run path fetches at the guest's RIP. Without next-RIP and decode assists,
//! the backend decodes each instruction itself (`crate::decode`), and takes it only as the kind of
//! instruction that the exit code names (`spec::kind`). Then:
//! - a LOCK that the instruction can't take raises #UD, which SVM's intercepts can come before
//!   (hv-hwspec's `intercepts::lock_may_exit`);
//! - the control-register accesses, RDMSR and WRMSR, and VMMCALL go to their hooks (`cr`, `msr`,
//!   and `vmmcall`), with their lengths, and SMSW's operand size;
//! - CPUID, HLT, PAUSE, INVD, WBINVD and WBNOINVD, RDPMC, MONITOR, MWAIT, and XSETBV are the
//!   interface's exits, with their lengths. MONITORX and MWAITX raise #UD, since hv hides them.
//!   XSETBV first makes the checks that VMX makes before its exit, and that SVM's intercept comes
//!   before (`intercepts::privilege_may_exit`): #UD with CR4.OSXSAVE clear, and #GP(0) above CPL 0
//!   or in virtual-8086 mode;
//! - INT3's and INTO's exits are their software exceptions, with their lengths;
//! - ICEBP, which every block intercepts, is INT1's #DB exit where the block intercepts #DB, as VMX
//!   reports it, and elsewhere the #DB that hv delivers itself, past the instruction;
//! - port I/O is the interface's exit, as EXITINFO1 describes it, with its length from EXITINFO2's
//!   next RIP, and #UD for a LOCK.
//!
//! Anything else is unsupported: bytes that encode none of the model's instructions, or an
//! instruction other than the exit code names.

use hv_hwspec::insn::{Insn, Mode};
use hv_hwspec::svm::caps::SvmCaps;
use hv_hwspec::svm::exit::{
    VMEXIT_CPUID, VMEXIT_CR0_READ, VMEXIT_CR0_SEL_WRITE, VMEXIT_CR0_WRITE, VMEXIT_CR4_READ,
    VMEXIT_CR4_WRITE, VMEXIT_CR8_READ, VMEXIT_CR8_WRITE, VMEXIT_EXCP0, VMEXIT_HLT, VMEXIT_ICEBP,
    VMEXIT_INVD, VMEXIT_IOIO, VMEXIT_MONITOR, VMEXIT_MSR, VMEXIT_MWAIT, VMEXIT_MWAIT_CONDITIONAL,
    VMEXIT_PAUSE, VMEXIT_RDPMC, VMEXIT_VMMCALL, VMEXIT_WBINVD, VMEXIT_XSETBV,
};
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
#[cfg(verus_keep_ghost)]
use hv_virt::event::spec::len_fits;
use hv_virt::exit::Exit;
use hv_virt::guest::{Reg, Segment};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::spec::handled;
use super::{Handled, cr, msr, vmmcall};
use crate::bits::{bit, bits};
use crate::block::Block;
use crate::decode::{decode, lock_allowed, operand_size};
use crate::intercepts::DB;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// What the backend makes of the instruction that exited with SVM exit code `code`, EXITINFO1
/// `info1`, and EXITINFO2 `info2`, whose bytes at the guest's RIP are `bytes`, on a processor with
/// capabilities `caps` (`spec::step`), and the instruction's length, for the exit's `ExitInfo`.
/// Where a hook takes the instruction, it says which access or call that was, by the hook's own
/// contract: the access to a control register that the bytes decode to (`cr::spec::cr_handled`),
/// RDMSR or WRMSR of ECX's MSR (`msr::spec::msr_handled`), or VMMCALL's hypercall.
pub fn complete(
    block: &mut Block,
    caps: &SvmCaps,
    code: u64,
    info1: u64,
    info2: u64,
    bytes: &[u8],
) -> (r: (Handled, u8))
    requires
        old(block).guest().injection is None,
        bytes.len() <= 15,
    ensures
        handled(*old(block), *final(block), r.0),
        r.0 matches Handled::Exit(e) ==> e.wf(),
        r.0 matches Handled::Deliver(e) ==> len_fits(Some(e)),
        r.1 <= 15,
        match spec::step(old(block).guest(), code, info1, info2, bytes@) {
            spec::Step::Done(h, len) => r == (h, len),
            spec::Step::Cr { insn, len, size } => {
                &&& r.1 == len
                &&& cr::spec::cr_handled(*caps, *old(block), *final(block), insn, len, size, r.0)
            },
            spec::Step::Msr { write, len } => {
                &&& r.1 == len
                &&& msr::spec::msr_handled(
                    *old(block),
                    *final(block),
                    old(block).guest().reg(Reg::Gpr(1)) as u32,
                    write,
                    len,
                    r.0,
                )
            },
            spec::Step::Vmmcall { len } => r == (Handled::Exit(Exit::Hypercall), len),
        },
{
    let mode = block.mode();
    if code == VMEXIT_IOIO {
        return port_io(block, &mode, info1, info2, bytes);
    }
    let found = decode(&mode, bytes);
    let d = match found {
        Some(d) => d,
        None => {
            proof {
                proofs::lemma_none(mode, bytes@);
            }
            return (Handled::Unsupported, 0);
        },
    };
    proof {
        proofs::lemma_found(mode, bytes@, d.insn, d.len as nat, d.lock);
    }
    if !kind(code, info1, &d.insn) {
        return (Handled::Unsupported, 0);
    }
    let len = d.len;
    if d.lock && !lock_allowed(&d.insn) {
        return (Handled::Raise { vector: 6, error_code: None }, len);
    }
    match d.insn {
        Insn::MovFromCr { .. }
        | Insn::MovToCr { .. }
        | Insn::Clts
        | Insn::Lmsw { .. }
        | Insn::Smsw { .. } => {
            let size = operand_size(&mode, bytes);
            (cr::complete(block, caps, d.insn, len, size), len)
        },
        Insn::Rdmsr | Insn::Wrmsr => {
            let msr = block.reg(Reg::Gpr(1)) as u32;
            (msr::complete(block, msr, info1 == 1, len), len)
        },
        Insn::Vmmcall => (vmmcall::complete(block, len), len),
        _ => (local(block, &d.insn, len), len),
    }
}

/// Where an intercepted instruction goes (`spec::step`): to one of the hooks, which gets the
/// instruction and its length, with its operand size (SMSW's) for `cr::complete`, and whether it's
/// WRMSR for `msr::complete`; or to the backend's own result. Each has the instruction's length.
/// Only ghost code reads it; it's here, outside `spec`, so that the block's record of the exit that
/// it routed can hold it (`block::exit::Routed`).
pub ghost enum Step {
    Cr { insn: Insn, len: u8, size: u8 },
    Msr { write: bool, len: u8 },
    Vmmcall { len: u8 },
    Done(Handled, u8),
}

/// Whether instruction `insn` exits with code `code`, and RDMSR's and WRMSR's with EXITINFO1
/// `info1` (`spec::kind`).
fn kind(code: u64, info1: u64, insn: &Insn) -> (r: bool)
    ensures
        r == spec::kind(code, info1, *insn),
{
    match insn {
        Insn::MovFromCr { cr, .. } => {
            *cr == 0 && code == VMEXIT_CR0_READ || *cr == 4 && code == VMEXIT_CR4_READ || *cr == 8
                && code == VMEXIT_CR8_READ
        },
        Insn::Smsw { .. } => code == VMEXIT_CR0_READ,
        Insn::MovToCr { cr, .. } => {
            *cr == 0 && (code == VMEXIT_CR0_WRITE || code == VMEXIT_CR0_SEL_WRITE) || *cr == 4
                && code == VMEXIT_CR4_WRITE || *cr == 8 && code == VMEXIT_CR8_WRITE
        },
        Insn::Clts => code == VMEXIT_CR0_WRITE,
        Insn::Lmsw { .. } => code == VMEXIT_CR0_WRITE || code == VMEXIT_CR0_SEL_WRITE,
        Insn::Rdpmc => code == VMEXIT_RDPMC,
        Insn::Cpuid => code == VMEXIT_CPUID,
        Insn::Invd => code == VMEXIT_INVD,
        Insn::Pause => code == VMEXIT_PAUSE,
        Insn::Hlt => code == VMEXIT_HLT,
        Insn::Rdmsr => code == VMEXIT_MSR && info1 == 0,
        Insn::Wrmsr => code == VMEXIT_MSR && info1 == 1,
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

/// What the backend makes itself of instruction `insn`, of `len` bytes, in the block's guest
/// (`spec::local`).
fn local(block: &Block, insn: &Insn, len: u8) -> (h: Handled)
    ensures
        h == spec::local(block.guest(), *insn, len),
        h matches Handled::Exit(e) ==> e.wf(),
{
    proof {
        // A software #DB's payload, 0, holds no condition outside hv-virt's (`DEBUG_CONDITIONS`).
        assert(0u64 & !0x1_e80fu64 == 0) by (bit_vector);
    }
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
        Insn::Xsetbv => xsetbv(block),
        Insn::Int3 => Handled::Exit(
            Exit::Exception { vector: 3, error_code: None, payload: 0, software: true },
        ),
        Insn::Into => Handled::Exit(
            Exit::Exception { vector: 4, error_code: None, payload: 0, software: true },
        ),
        Insn::Icebp => if block.intercepts().exceptions & DB != 0 {
            Handled::Exit(
                Exit::Exception { vector: 1, error_code: None, payload: 0, software: true },
            )
        } else {
            Handled::Deliver(Injection::Software { vector: 1, insn_len: len, exception: true })
        },
        _ => Handled::Unsupported,
    }
}

/// What XSETBV does in the block's guest before VMX's exit would (`spec::xsetbv`).
fn xsetbv(block: &Block) -> (h: Handled)
    ensures
        h == spec::xsetbv(block.guest()),
{
    let cr4 = block.reg(Reg::Cr4);
    let ss = block.reg(Reg::Attributes(Segment::Ss));
    let (cr0, rflags, efer) = (block.reg(Reg::Cr0), block.reg(Reg::Rflags), block.reg(Reg::Efer));
    // Virtual-8086 mode: VM in protected mode, outside long mode, since real and long mode ignore
    // VM (`entry::spec::v86`).
    let v86 = bit(cr0, 0) && bit(rflags, 17) && !bit(efer, 10);
    if !bit(cr4, 18) {
        Handled::Raise { vector: 6, error_code: None }
    } else if (ss >> 5u64) & 3 != 0 || v86 {
        Handled::Raise { vector: 13, error_code: Some(0) }
    } else {
        Handled::Exit(Exit::Xsetbv)
    }
}

/// Whether the first `n` of `bytes` hold a LOCK prefix, F0h (`spec::port_io`).
fn locked(bytes: &[u8], n: usize) -> (r: bool)
    requires
        n <= bytes.len(),
    ensures
        r == bytes@.take(n as int).contains(0xf0u8),
{
    let mut i: usize = 0;
    let mut lock = false;
    proof {
        assert(bytes@.take(0) =~= Seq::<u8>::empty());
    }
    while i < n
        invariant
            i <= n <= bytes.len(),
            lock == bytes@.take(i as int).contains(0xf0u8),
        decreases n - i,
    {
        proof {
            crate::decode::proofs::lemma_step(bytes@, i as int);
        }
        lock = lock || bytes[i] == 0xf0;
        i += 1;
    }
    lock
}

/// The IOIO exit with EXITINFO1 `info1` and EXITINFO2 `info2`, in the block's guest in code
/// `mode`, whose bytes at RIP are `bytes` (`spec::port_io`).
fn port_io(block: &Block, mode: &Mode, info1: u64, info2: u64, bytes: &[u8]) -> (r: (Handled, u8))
    requires
        bytes.len() <= 15,
    ensures
        r == spec::port_io(block.guest(), *mode, info1, info2, bytes@),
{
    let rip = block.reg(Reg::Rip);
    let diff = if info2 >= rip {
        info2 - rip
    } else {
        info2 + (u64::MAX - rip) + 1
    };
    let len = match mode {
        Mode::Long => diff,
        Mode::Legacy { .. } => diff & 0xffff_ffff,
    };
    let (a, b, c) = (bit(info1, 4), bit(info1, 5), bit(info1, 6));
    let size: u8 = if a && !b && !c {
        1
    } else if !a && b && !c {
        2
    } else if !a && !b && c {
        4
    } else {
        0
    };
    if len == 0 || len > 15 || size == 0 || bytes.len() < (len - 1) as usize {
        return (Handled::Unsupported, 0);
    }
    if locked(bytes, (len - 1) as usize) {
        return (Handled::Raise { vector: 6, error_code: None }, len as u8);
    }
    let exit = Exit::PortIo {
        port: bits(info1, 31, 16) as u16,
        size,
        write: !bit(info1, 0),
        string: bit(info1, 2),
        rep: bit(info1, 3),
    };
    (Handled::Exit(exit), len as u8)
}

} // verus!
