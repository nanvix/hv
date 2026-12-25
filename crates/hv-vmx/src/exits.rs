// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Decoding VM exits (SDM Vol. 3C Chapter 30 and Appendix C) into hv-virt's exits
//! (`hv_virt::exit::ExitInfo`).
//!
//! The decoder doesn't trust the processor to honor the block's controls: it reports an exit that
//! they don't enable, or one that it can't decode, as `Exit::Unsupported` with the exit reason.
//! So every exit it reports is well formed and one that the block allows (`Guest::allows_exit`),
//! by its proof alone. `confirm_cr` refuses, the same way, an access to CR0 or CR4 that the
//! guest/host mask and read shadow say doesn't exit, and an access to CR0 above CPL 0 or in
//! virtual-8086 mode, where the processor faults first (`Guest::cr_exit_ok`).
//!
//! Nor does it call an exit unsupported that it could decode: where it does, no exit that the
//! block allows fits the processor's report (hv-virt's `exit::spec::unfit`), or the report is one
//! that hv-virt's exits leave out (`declined`).

#[cfg(verus_only)]
use hv_spec::exit as model;
#[cfg(verus_only)]
use hv_virt::block::ControlBlock;
use hv_virt::event::Injection;
#[cfg(verus_only)]
use hv_virt::event::spec::{interruption, len_fits, vectored};
#[cfg(verus_only)]
use hv_virt::exit::spec::unfit;
use hv_virt::exit::{CrOp, Exit, ExitInfo, GivenUp, Linear};
use hv_virt::guest::{Reg, Segment};
use hv_virt::nested::Rights;
use hv_virt::reflect::DEBUG_CONDITIONS;
use vstd::prelude::*;

use crate::block::Block;
use crate::run;

#[cfg(verus_keep_ghost)]
pub(crate) mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// The processor's report `raw` of an exit of `block`'s guest is one that the decoder declines
/// although an exit of hv-virt's may fit it (#3027): a failed VM entry (bit 31), which ran no
/// guest; IDT-vectoring information that's valid with a type that it doesn't use (1 or 7,
/// §30.2.4), so that the delivery it cut short is unknown; or ENCLS (basic reason 60) or the
/// VMX-preemption timer's expiry (52) while their controls are off (secondary bit 15, pin-based bit
/// 6), which hv-virt's interface doesn't tie to a control of its own.
pub open(crate) spec fn declined(raw: run::Exit, block: Block) -> bool {
    let reason = raw.reason & 0xffff;
    let c = block.vmcs.checked.controls;
    ||| raw.reason & 0x8000_0000 != 0
    ||| raw.idt_vectoring_info & 0x8000_0000 != 0 && ((raw.idt_vectoring_info >> 8) & 7 == 1 || (
    raw.idt_vectoring_info >> 8) & 7 == 7)
    ||| reason == 60 && c.proc2 & 0x8000 == 0
    ||| reason == 52 && c.pin & 0x40 == 0
}

/// What `raw` reports about the exit of `block`'s guest, decoded with the guest state that the
/// exit saved in `block`: the exit, the length of the instruction that caused it, the event
/// whose delivery it interrupted (§30.2.4), and the exit reason, as hv's exit statistics count it.
///
/// The exit interrupted an event delivery exactly when the IDT-vectoring information is valid
/// (bit 31), and then `interrupted` is that event. A valid entry that the decoder can't decode
/// makes the exit `Exit::Unsupported`, so the event is never lost. Every report `m` of the exit
/// (`run::spec::reported`) describes the exit as hv-spec's step reads it (`Exit::described`). A
/// nested fault is never `reserved`, which VMX doesn't report, and has a linear address exactly
/// when its qualification's bit 7 says it's valid (Table 30-7). An MSR exit's MSR is the one that
/// `block`'s saved ECX names, and an LMSW's source is in the qualification's bits 31:16 (Table
/// 30-3). An unsupported exit has `raw`'s exit reason, and is one that no exit that `block` allows
/// fits (`unfit`), or one that the decoder `declined`; a supported one is never one that it
/// declines.
pub fn decode(raw: &run::Exit, block: &Block) -> (info: ExitInfo)
    ensures
        info.wf(),
        block.guest().allows_exit(info.exit),
        info.exit.entered(),
        info.reason == raw.reason,
        info.interrupted is Some ==> raw.idt_vectoring_info & 0x8000_0000 != 0,
        raw.idt_vectoring_info & 0x8000_0000 != 0 ==> info.interrupted is Some
            || info.exit is Unsupported,
        info.interrupted == Some(Injection::Nmi) ==> run::nmi_cut_short(raw.idt_vectoring_info),
        len_fits(info.interrupted),
        forall|m: model::ExitInfo| #[trigger] run::spec::reported(*raw, m) ==> info.reports(m),
        forall|m: model::ExitInfo| #[trigger]
            run::spec::reported(*raw, m) ==> info.exit.described(m),
        info.exit matches Exit::NestedFault { linear, reserved, .. } ==> !reserved && (
        linear is Some == (raw.qualification & 0x80 != 0)),
        info.exit matches Exit::Msr { msr, .. } ==> msr == block.guest().reg(Reg::Gpr(1)) as u32,
        info.exit matches Exit::CrAccess { op: CrOp::Lmsw { source }, .. } ==> source == ((
        raw.qualification >> 16) & 0xffff) as u16,
        info.exit is Unsupported ==> unfit(block.guest(), run::spec::report(*raw)) || declined(
            *raw,
            *block,
        ),
        info.exit is Unsupported ==> info.exit == (Exit::Unsupported { reason: raw.reason }),
        !(info.exit is Unsupported) ==> !declined(*raw, *block),
{
    let length = raw.instruction_length;
    let interrupted = event(raw.idt_vectoring_info, raw.idt_vectoring_error_code, length);
    proof {
        assert forall|m: model::ExitInfo| #[trigger]
            run::spec::reported(*raw, m) implies model::cut_short(m) == interruption(
            interrupted,
        ) as int by {
            hv_virt::event::proofs::lemma_vectored(
                m,
                raw.idt_vectoring_info,
                raw.idt_vectoring_error_code,
                run::spec::length(*raw),
            );
        }
    }
    proof {
        let ghost i = raw.idt_vectoring_info;
        assert((i >> 8u32) & 7 < 8) by (bit_vector);
    }
    let e = if raw.idt_vectoring_info & 0x8000_0000 != 0 && interrupted.is_none() {
        Exit::Unsupported { reason: raw.reason }
    } else {
        exit(raw, block)
    };
    proof {
        proofs::lemma_reported(*raw, e);
    }
    ExitInfo {
        exit: e,
        insn_len: if length <= 15 {
            length as u8
        } else {
            0
        },
        interrupted,
        reason: raw.reason,
    }
}

/// `info`, or an unsupported exit with its reason if `info` reports an access to CR0 or CR4 that
/// hv-virt's interface says doesn't exit (`Guest::cr_exit_ok`), by `block`'s guest/host mask and
/// read shadow for the register and the guest state that the exit saved there, an access to CR0
/// outside CPL 0 (`cpl0`), or an LMSW or CLTS that names CR8. The processor exits on no other
/// access (§28.1.1, §28.1.3, Table 28-3), so this trusts it no more than `decode` does.
pub fn confirm_cr(info: ExitInfo, block: &Block) -> (r: ExitInfo)
    requires
        info.wf(),
    ensures
        block.guest().cr_exit_ok(r.exit),
        r == info || (info.exit is CrAccess && !block.guest().cr_exit_ok(info.exit) && r == (
        ExitInfo { exit: Exit::Unsupported { reason: info.reason }, ..info })),
        r.wf(),
        r.exit.entered() == info.exit.entered(),
{
    let refused = match info.exit {
        Exit::CrAccess { cr, op } => {
            let unmasked = (cr == 0 || cr == 4) && !cr_exits(block, cr, op);
            let not_mov = cr == 8 && matches!(op, CrOp::Clts | CrOp::Lmsw { .. });
            unmasked || not_mov || (cr == 0 && !cpl0(block))
        },
        _ => false,
    };
    if refused {
        ExitInfo { exit: Exit::Unsupported { reason: info.reason }, ..info }
    } else {
        info
    }
}

/// Whether `block`'s guest runs at CPL 0, outside virtual-8086 mode (`Guest::cpl0`), in the state
/// that the exit saved: MOV to CR0, LMSW, and CLTS fault elsewhere before they exit (§28.1.1).
fn cpl0(block: &Block) -> (r: bool)
    ensures
        r == block.guest().cpl0(),
{
    proof {
        hv_virt::guest::proofs::lemma_regs(Reg::Attributes(Segment::Ss));
        hv_virt::guest::proofs::lemma_regs(Reg::Rflags);
    }
    block.read(Reg::Attributes(Segment::Ss)) & 0x60 == 0 && block.read(Reg::Rflags) & 0x2_0000 == 0
}

/// Whether access `op` to CR0 (`cr` 0) or CR4 exits as hv-virt's interface says
/// (`Guest::cr_access_exits`), by the register's guest/host mask and read shadow (§28.1.3) and,
/// for a MOV, the operand in the general register that the exit saved.
fn cr_exits(block: &Block, cr: u8, op: CrOp) -> (r: bool)
    requires
        op matches CrOp::Write { gpr } ==> gpr < 16,
    ensures
        r == block.guest().cr_access_exits(cr, op),
{
    let u = &block.vmcs.unchecked;
    let (mask, shadow) = if cr == 0 {
        (u.cr0_mask, u.cr0_read_shadow)
    } else {
        (u.cr4_mask, u.cr4_read_shadow)
    };
    match op {
        CrOp::Write { gpr } => {
            proof {
                hv_virt::guest::proofs::lemma_regs(Reg::Gpr(gpr));
                hv_virt::guest::proofs::lemma_regs(Reg::Efer);
                hv_virt::guest::proofs::lemma_regs(Reg::Attributes(Segment::Cs));
            }
            let source = block.read(Reg::Gpr(gpr));
            let mode64 = block.read(Reg::Efer) & 0x400 != 0 && block.read(
                Reg::Attributes(Segment::Cs),
            ) & 0x2000 != 0;
            let operand = if mode64 {
                source
            } else {
                source & 0xffff_ffff
            };
            (operand ^ shadow) & mask != 0
        },
        CrOp::Read { .. } => false,
        CrOp::Lmsw { source } => {
            let v = source as u64;
            cr == 0 && (mask & 1 != 0 && v & 1 != 0 && shadow & 1 == 0 || (v ^ shadow) & mask & 0xe
                != 0)
        },
        CrOp::Clts => cr == 0 && mask & 8 != 0 && shadow & 8 != 0,
    }
}

/// The event that interruption information `info` describes (§30.2.2, §30.2.4), with error code
/// `error_code` and, for a software interrupt or exception, instruction length `length`; `None`
/// if `info` isn't valid, or has an interruption type that IDT-vectoring information doesn't use
/// (1 and 7).
fn event(info: u32, error_code: u32, length: u32) -> (r: Option<Injection>)
    ensures
        r is Some ==> info & 0x8000_0000 != 0,
        r == Some(Injection::Nmi) ==> run::nmi_cut_short(info),
        r == vectored(
            info,
            error_code,
            if length <= 15 {
                length as u8
            } else {
                0
            },
        ),
{
    if info & 0x8000_0000 == 0 {
        return None;
    }
    let vector = (info & 0xff) as u8;
    let insn_len = if length <= 15 {
        length as u8
    } else {
        0
    };
    match (info >> 8) & 7 {
        0 => Some(Injection::Interrupt { vector }),
        2 => Some(Injection::Nmi),
        3 => Some(
            Injection::Exception {
                vector,
                error_code: if info & 0x800 != 0 {
                    Some(error_code)
                } else {
                    None
                },
            },
        ),
        4 => Some(Injection::Software { vector, insn_len, exception: false }),
        5 | 6 => Some(Injection::Software { vector, insn_len, exception: true }),
        _ => None,
    }
}

/// The exit that `raw` reports, if `block`'s controls enable it, which `raw`'s report describes
/// (`Exit::described`), with a nested fault's `reserved` and linear address as `decode` says, and
/// otherwise unsupported, where no exit that they enable fits the report (`unfit`) or the decoder
/// `declined` it.
fn exit(raw: &run::Exit, block: &Block) -> (e: Exit)
    ensures
        e.wf(),
        block.guest().allows_exit(e),
        e.entered(),
        e.described(run::spec::report(*raw)),
        e matches Exit::NestedFault { linear, reserved, .. } ==> !reserved && (linear is Some == (
        raw.qualification & 0x80 != 0)),
        e matches Exit::Msr { msr, .. } ==> msr == block.guest().reg(Reg::Gpr(1)) as u32,
        e matches Exit::CrAccess { op: CrOp::Lmsw { source }, .. } ==> source == ((raw.qualification
            >> 16) & 0xffff) as u16,
        e is Unsupported ==> unfit(block.guest(), run::spec::report(*raw)) || declined(
            *raw,
            *block,
        ),
        e is Unsupported ==> e == (Exit::Unsupported { reason: raw.reason }),
        !(e is Unsupported) ==> raw.reason & 0x8000_0000 == 0 && !(raw.reason & 0xffff == 60
            && block.vmcs.checked.controls.proc2 & 0x8000 == 0) && !(raw.reason & 0xffff == 52
            && block.vmcs.checked.controls.pin & 0x40 == 0),
{
    let unsupported = Exit::Unsupported { reason: raw.reason };
    proof {
        proofs::lemma_reasons();
    }
    // A failed VM entry (bit 31) runs no guest.
    if raw.reason & 0x8000_0000 != 0 {
        return unsupported;
    }
    let c = &block.vmcs.checked.controls;
    match raw.reason & 0xffff {
        0 => exception(raw, block),
        1 => when(c.pin & 1 != 0, Exit::ExternalInterrupt, unsupported),
        2 => Exit::TripleFault,
        3 => Exit::Init,
        7 => when(c.proc1 & 4 != 0, Exit::InterruptWindow, unsupported),
        8 => when(c.proc1 & 0x40_0000 != 0, Exit::NmiWindow, unsupported),
        10 => Exit::Cpuid,
        11 => Exit::Getsec,
        12 => when(c.proc1 & 0x80 != 0, Exit::Hlt, unsupported),
        13 => Exit::Invd,
        15 => when(c.proc1 & 0x800 != 0, Exit::Rdpmc, unsupported),
        18 => Exit::Hypercall,
        19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 50 | 53 => Exit::VirtInstruction,
        28 => cr_access(raw, block),
        30 => port_io(raw, block),
        31 => msr(block, false, unsupported),
        32 => msr(block, true, unsupported),
        36 => when(c.proc1 & 0x400 != 0, Exit::Mwait, unsupported),
        39 => when(c.proc1 & 0x2000_0000 != 0, Exit::Monitor, unsupported),
        40 => when(c.proc1 & 0x4000_0000 != 0, Exit::Pause, unsupported),
        48 => {
            let q = raw.qualification;
            proof {
                hv_virt::exit::proofs::lemma_ept_violation(q);
                proofs::lemma_qualification(q);
                assert(q & 0x80 != 0 ==> (q & 0x100 != 0) == (q & 0x180 == 0x180)) by (bit_vector);
            }
            let access = Rights { read: q & 1 != 0, write: q & 2 != 0, execute: q & 4 != 0 };
            // Bit 7: the guest-linear address is valid. Bit 8, defined only with it: the access
            // was to that address's translation, not to a paging-structure entry (Table 30-7).
            let linear = if q & 0x80 != 0 {
                Some(Linear { addr: raw.guest_linear, translated: q & 0x100 != 0 })
            } else {
                None
            };
            let final_translation = q & 0x180 == 0x180;
            Exit::NestedFault {
                gpa: raw.guest_physical,
                access,
                linear,
                final_translation,
                reserved: false,
            }
        },
        49 => Exit::NestedMisconfig { gpa: raw.guest_physical },
        // The VMX-preemption timer, which no entry arms (`Block::set_timer`).
        52 => when(c.pin & 0x40 != 0 && block.timer.is_some(), Exit::TimerExpired, unsupported),
        54 => when(c.proc2 & 0x40 != 0, Exit::Wbinvd, unsupported),
        55 => Exit::Xsetbv,
        // ENCLS, which a root VP's VMCS intercepts where the processor allows it, and which hv
        // refuses as it does the VMX instructions, with #UD.
        60 => when(c.proc2 & 0x8000 != 0, Exit::VirtInstruction, unsupported),
        _ => unsupported,
    }
}

/// `e` if its control `on` is set, and `otherwise` if it isn't.
fn when(on: bool, e: Exit, otherwise: Exit) -> (r: Exit)
    ensures
        r == if on {
            e
        } else {
            otherwise
        },
{
    if on {
        e
    } else {
        otherwise
    }
}

/// What exit `raw` is, of the exits on which hv acts even where it gives them up
/// (`run::spec::acted_on`): basic reason 0, with valid interruption information (§30.2.2) of type 2,
/// an NMI's, or of type 3 with vector 18, a machine check's. An NMI's exit consumed the NMI, and
/// leaves NMIs blocked (§30.1).
pub(crate) fn acted_on(raw: &run::Exit) -> (r: Option<GivenUp>)
    ensures
        r == run::spec::acted_on(*raw),
{
    let info = raw.interruption_info;
    let kind = (info >> 8) & 7;
    proof {
        proofs::lemma_interruption(info, raw.interruption_error_code);
        proofs::lemma_reasons();
    }
    if raw.reason & 0xffff != 0 || info & 0x8000_0000 == 0 {
        None
    } else if kind == 2 {
        Some(GivenUp::Nmi)
    } else if kind == 3 && info & 0xff == 18 {
        Some(GivenUp::MachineCheck)
    } else {
        None
    }
}

/// An exit for an exception or an NMI (basic reason 0), by its interruption information
/// (§30.2.2): an NMI if NMI exiting is on, and a hardware or software exception if the
/// exception bitmap has its vector, a machine check (#MC, vector 18) as `Exit::MachineCheck`.
/// The exit leaves out what delivering the exception records (§30.2.1, Table 30-1), which its
/// qualification holds instead: a hardware #DB carries the debug conditions, which DR6 lacks, and
/// a #PF the faulting address, which CR2 lacks. A software exception, INT1 (type 5) or INT3 and
/// INTO (type 6), exits on the instruction itself, with neither an error code nor a payload.
fn exception(raw: &run::Exit, block: &Block) -> (e: Exit)
    requires
        raw.reason & 0xffff == 0,
    ensures
        e.wf(),
        block.guest().allows_exit(e),
        e.entered(),
        e.described(run::spec::report(*raw)),
        e is Unsupported ==> unfit(block.guest(), run::spec::report(*raw)),
        e is Unsupported ==> e == (Exit::Unsupported { reason: raw.reason }),
{
    let info = raw.interruption_info;
    let unsupported = Exit::Unsupported { reason: raw.reason };
    let vector = info & 0xff;
    let kind = (info >> 8) & 7;
    let error_code = if info & 0x800 != 0 {
        Some(raw.interruption_error_code)
    } else {
        None
    };
    proof {
        proofs::lemma_interruption(info, raw.interruption_error_code);
        proofs::lemma_qualification(raw.qualification);
        proofs::lemma_reasons();
    }
    if info & 0x8000_0000 == 0 {
        unsupported
    } else if kind == 2 {
        if block.vmcs.checked.controls.pin & 8 != 0 {
            Exit::Nmi
        } else {
            unsupported
        }
    } else if vector >= 32 || block.vmcs.unchecked.exception_bitmap & (1u32 << (vector as u8))
        == 0 {
        unsupported
    } else if kind == 3 && vector == 18 {
        Exit::MachineCheck { entry: false }
    } else if kind == 3 {
        let q = raw.qualification;
        let payload = if vector == 1 {
            q & DEBUG_CONDITIONS
        } else if vector == 14 {
            q
        } else {
            0
        };
        proof {
            let ghost conditions = DEBUG_CONDITIONS;
            assert((q & conditions) & !conditions == 0) by (bit_vector);
        }
        Exit::Exception { vector: vector as u8, error_code, payload, software: false }
    } else if (kind == 5 || kind == 6) && (vector == 1 || vector == 3 || vector == 4) && info
        & 0x800 == 0 {
        proof {
            let ghost conditions = DEBUG_CONDITIONS;
            assert(0u64 & !conditions == 0) by (bit_vector);
        }
        Exit::Exception { vector: vector as u8, error_code: None, payload: 0, software: true }
    } else {
        unsupported
    }
}

/// An exit for a control-register access, by its exit qualification (Table 30-3), if hv owns
/// bits of the register, or it's CR8 and both CR8 exits are on (`Intercepts::cr8`).
fn cr_access(raw: &run::Exit, block: &Block) -> (e: Exit)
    requires
        raw.reason & 0xffff == 28,
    ensures
        e.wf(),
        block.guest().allows_exit(e),
        e.entered(),
        e.described(run::spec::report(*raw)),
        e matches Exit::CrAccess { op: CrOp::Lmsw { source }, .. } ==> source == ((raw.qualification
            >> 16) & 0xffff) as u16,
        e is Unsupported ==> unfit(block.guest(), run::spec::report(*raw)),
        e is Unsupported ==> e == (Exit::Unsupported { reason: raw.reason }),
{
    let q = raw.qualification;
    let cr = (q & 0xf) as u8;
    let gpr = ((q >> 8) & 0xf) as u8;
    proof {
        assert((q >> 8) & 0xf < 16 && q & 0xf < 16) by (bit_vector);
        proofs::lemma_qualification(q);
        proofs::lemma_reasons();
    }
    let op = match (q >> 4) & 3 {
        0 => CrOp::Write { gpr },
        1 => CrOp::Read { gpr },
        2 => CrOp::Clts,
        _ => CrOp::Lmsw { source: ((q >> 16) & 0xffff) as u16 },
    };
    let u = &block.vmcs.unchecked;
    let cr8_exits = block.vmcs.checked.controls.proc1 & 0x18_0000 == 0x18_0000;
    if (cr == 8 && cr8_exits) || (cr == 0 && u.cr0_mask != 0) || (cr == 4 && u.cr4_mask != 0) {
        Exit::CrAccess { cr, op }
    } else {
        Exit::Unsupported { reason: raw.reason }
    }
}

/// An exit for port I/O, by its exit qualification (Table 30-5), if the block's filter
/// intercepts it.
fn port_io(raw: &run::Exit, block: &Block) -> (e: Exit)
    requires
        raw.reason & 0xffff == 30,
    ensures
        e.wf(),
        block.guest().allows_exit(e),
        e.entered(),
        e.described(run::spec::report(*raw)),
        e is Unsupported ==> unfit(block.guest(), run::spec::report(*raw)),
        e is Unsupported ==> e == (Exit::Unsupported { reason: raw.reason }),
{
    let q = raw.qualification;
    proof {
        hv_virt::exit::proofs::lemma_io_access(q);
        proofs::lemma_qualification(q);
        proofs::lemma_reasons();
    }
    let size: u8 = match q & 7 {
        0 => 1,
        1 => 2,
        3 => 4,
        _ => 0,
    };
    let port = ((q >> 16) & 0xffff) as u16;
    if size != 0 && port_io_exits(block, port, size) {
        Exit::PortIo { port, size, write: q & 8 == 0, string: q & 0x10 != 0, rep: q & 0x20 != 0 }
    } else {
        Exit::Unsupported { reason: raw.reason }
    }
}

/// Port I/O of `size` bytes at `port` exits under `block`'s filter (`Filter::port_io_exits`).
fn port_io_exits(block: &Block, port: u16, size: u8) -> (r: bool)
    requires
        size == 1 || size == 2 || size == 4,
    ensures
        r == block.guest().filter.port_io_exits(port, size),
{
    let f = &block.filter;
    let p = port as u32;
    p + size as u32 > 0x1_0000 || f.port_exits(port) || (size >= 2 && f.port_exits((p + 1) as u16))
        || (size >= 4 && (f.port_exits((p + 2) as u16) || f.port_exits((p + 3) as u16)))
}

/// An exit for RDMSR, or WRMSR if `write`, of the MSR in the guest's ECX (§28.1.3), if the
/// block's filter intercepts it.
fn msr(block: &Block, write: bool, unsupported: Exit) -> (e: Exit)
    requires
        unsupported is Unsupported,
    ensures
        e.wf(),
        block.guest().allows_exit(e),
        e.entered(),
        e matches Exit::Msr { msr: x, write: w } ==> w == write && x == block.guest().reg(
            Reg::Gpr(1),
        ) as u32,
        e is Msr || e is Unsupported,
        e is Unsupported ==> e == unsupported,
        e is Unsupported ==> !(block.guest().filter.msr)(
            block.guest().reg(Reg::Gpr(1)) as u32,
            write,
        ),
{
    proof {
        hv_virt::guest::proofs::lemma_regs(Reg::Gpr(1));
    }
    let msr = block.vmcs.gprs[1] as u32;
    if block.filter.msr_exits(msr, write) {
        Exit::Msr { msr, write }
    } else {
        unsupported
    }
}

} // verus!
