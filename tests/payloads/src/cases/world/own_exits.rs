// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instructions that hv answers itself in a child (hv-vp's `child::own::handle`). hv's answers
//! are proven there; that each instruction exits to hv is a premise of the hardware models, which
//! this checks on a real VP. For each one, the VP writes a word to memory, runs the instruction,
//! and writes the word that it reads back to port E9h, or, if the instruction faults, the handler
//! writes the fault's vector there. hv counts the children's exits by instruction (Stats' exits
//! scope), so a check of hv can be told from one of the processor:
//!
//! | Instruction | What must happen | Who answers |
//! |---|---|---|
//! | RDPMC | an exit, then #GP | hv, which asks for the exit |
//! | MONITOR, MWAIT | an exit, then #UD | hv, which asks for the exits; WHPX's nested VMX forces them, so there the checks don't show that hv asked, and their lines say so |
//! | INVD | an exit, and no lost write | hv, which asks for the exit under SVM; under VMX, INVD always exits |
//! | VMXON (Intel), VMRUN (AMD) | an exit, then #UD | hv; VMXON always exits, and SVM runs no guest without VMRUN's intercept |
//! | WBINVD, PAUSE | they complete | hv, if the platform below it forces the exit, or else what runs below hv; the check's line says which |
//! | MONITORX, MWAITX (AMD) | #UD | hv's SVM backend, which leaves no exit to count, or a processor without them; a processor that has them would run them if they didn't exit |
//! | GETSEC (Intel) | #UD, and no exit | the processor, while CR4.SMXE is clear, as hv keeps it for a child |
//! | ENCLS (Intel) | an exit, then #UD, wherever the root's ENCLS exits | hv, which asks for both exits where the processor lets it; elsewhere the processor answers, with #UD if it has no SGX1 and with #GP if it does, and the check skips |
//!
//! The fault alone wouldn't show the exit: without it, KVM raises the same #GP for RDPMC where the
//! CPU has no performance counter. VMXON and VMRUN run in protected mode, since outside it the
//! processor raises #UD itself, before any exit. It does so for MONITOR and MWAIT too where it
//! lacks them or its firmware turned them off, and their checks then skip, unless the root's CPUID
//! lists MONITOR. The word shows that the VP lost no write to INVD. hv completes INVD without
//! running it, KVM would too, and AMD's processors run it as WBINVD by default, so only an INVD
//! that ran on Intel's could lose one.

use hv_abi::diag::{EXIT_OTHER, StatsScope};
use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::register::RegisterName;

use super::{GP_BYTE, LOW, PORT, RESET_CR0, RUN, SHARED, STACK, UNPAGED_CR0};
use crate::cases::encls;
use crate::child::{dispatch, set_registers};
use crate::harness::Harness;
use crate::{cmdline, hypercall, x86};

/// The #UD handler at 0000:0760, `mov al, 06h; out E9h, al; jmp $`, what it writes, and the IVT's
/// #UD entry at linear address 18h, which points to it.
const UD_HANDLER: (usize, [u8; 6]) = (0x760, [0xb0, 0x06, 0xe6, 0xe9, 0xeb, 0xfe]);
const UD_BYTE: u64 = 0x06;
const UD_ENTRY: (usize, [u8; 4]) = (0x18, [0x60, 0x07, 0x00, 0x00]);
/// Protected mode's tables: a GDT's second entry, a 16-bit code segment of base 0 and limit FFFFh,
/// and an IDT's entries 6 and 13, 16-bit interrupt gates to the #UD and #GP handlers in that
/// segment. Without #GP's, a wrong #GP would shut the VP down, and fail the checks after it too.
const GDT_CODE: (usize, [u8; 8]) = (0x7a8, 0x0000_9b00_0000_ffff_u64.to_le_bytes());
const IDT_UD: (usize, [u8; 8]) = (0x7e0, 0x0000_8600_0008_0760_u64.to_le_bytes());
const IDT_GP: (usize, [u8; 8]) = (0x818, 0x0000_8600_0008_0700_u64.to_le_bytes());
/// The code that runs an instruction ([`code`]), the word that it writes, and the word's address.
const CODE: usize = 0x780;
const WORD: u64 = 0x5aa5;
const WORD_AT: usize = 0x900;

/// An instruction, as what its check says of it, its bytes, the index of its exits in Stats' exits
/// scope (VMX's basic exit reason, Intel SDM Vol. 3D, Appendix C, or [`EXIT_OTHER`]), what the VP
/// writes to port E9h, and how often it exits to hv, or `None` if the platform below hv decides.
type Own = (&'static str, &'static [u8], usize, u64, Option<u64>);

/// The indexes of the exits of MONITOR and MONITORX, of MWAIT and MWAITX, and of ENCLS.
const MONITOR: usize = 39;
const MWAIT: usize = 36;
const ENCLS: usize = 60;
/// The leaf of the VP's ENCLS, in EAX, which SGX doesn't define: where ENCLS neither exits nor
/// raises #UD, this leaf raises #GP, and touches no memory.
const ENCLS_LEAF: u64 = 62;

/// The instructions that the VP runs in real mode, on both vendors' processors.
#[rustfmt::skip]
const REAL: [Own; 6] = [
    ("RDPMC exits to hv, which raises #GP", &[0x0f, 0x33], 15, GP_BYTE, Some(1)),
    ("MONITOR exits to hv, which raises #UD", &[0x0f, 0x01, 0xc8], MONITOR, UD_BYTE, Some(1)),
    ("MWAIT exits to hv, which raises #UD", &[0x0f, 0x01, 0xc9], MWAIT, UD_BYTE, Some(1)),
    ("INVD exits to hv, which completes it, and loses no write", &[0x0f, 0x08], 13, WORD, Some(1)),
    ("WBINVD completes", &[0x0f, 0x09], 54, WORD, None),
    ("PAUSE completes", &[0xf3, 0x90], 40, WORD, None),
];
/// The ones that it runs in protected mode, on Intel's processors and on AMD's. VMXON's operand is
/// at 900h.
#[rustfmt::skip]
const INTEL: [Own; 3] = [
    ("VMXON exits to hv, which raises #UD", &[0xf3, 0x0f, 0xc7, 0x36, 0x00, 0x09], 27, UD_BYTE, Some(1)),
    ("GETSEC raises #UD in the processor, without an exit to hv", &[0x0f, 0x37], 11, UD_BYTE, Some(0)),
    ("ENCLS exits to hv, which raises #UD", &[0x0f, 0x01, 0xcf], ENCLS, UD_BYTE, Some(1)),
];
#[rustfmt::skip]
const AMD: [Own; 3] = [
    ("VMRUN exits to hv, which raises #UD", &[0x0f, 0x01, 0xd8], EXIT_OTHER, UD_BYTE, Some(1)),
    ("MONITORX raises #UD, and hv counts no exit", &[0x0f, 0x01, 0xfa], MONITOR, UD_BYTE, Some(0)),
    ("MWAITX raises #UD, and hv counts no exit", &[0x0f, 0x01, 0xfb], MWAIT, UD_BYTE, Some(0)),
];

/// Has VP 0 of `child` run each instruction, in the low page, and checks what came of it. The VP
/// ends in real mode, with the reset state's CR0, DS, and tables.
pub(super) fn run(h: &mut Harness, child: u64) {
    SHARED.write(LOW, UD_HANDLER);
    SHARED.write(LOW, UD_ENTRY);
    SHARED.write(LOW, GDT_CODE);
    SHARED.write(LOW, IDT_UD);
    SHARED.write(LOW, IDT_GP);
    let (own, others, why) = if x86::vmmcall() {
        (&AMD[..], &INTEL[..], "Intel's processors alone have it")
    } else {
        (&INTEL[..], &AMD[..], "AMD's processors alone have it")
    };
    for (protected, instructions) in [(false, &REAL[..]), (true, own)] {
        let ready = enter(child, protected);
        for instruction in instructions {
            check(h, child, instruction, ready);
        }
    }
    for (what, ..) in others {
        h.skip(format_args!("a VP's {what}"), why);
    }
    enter(child, false);
}

/// Has the VP run an instruction, and checks what it wrote to port E9h and how often it exited to
/// hv, if the VP is `ready`, in the mode that the instruction needs.
fn check(h: &mut Harness, child: u64, &(what, bytes, reason, out, exits): &Own, ready: bool) {
    SHARED.write(LOW, (CODE, code(bytes)));
    SHARED.write(LOW, (WORD_AT, [0; 2]));
    let rax = if reason == ENCLS { ENCLS_LEAF } else { 0 };
    RUN.set_gp([(0, rax), (1, 0), (2, 0), (3, 0), (4, STACK)]);
    RUN.set_rip(CODE as u64);
    let before = exits_of_children(reason);
    let wrote = RUN.written(PORT, dispatch(child, 0));
    let exited = exits_of_children(reason)
        .zip(before)
        .map(|(after, before)| after.wrapping_sub(before));
    let answered = ready && wrote == Some(out);
    let idle = [MONITOR, MWAIT].contains(&reason);
    // `nested` names a hypervisor below hv whose nested VMX forces both exits. SVM forces neither.
    let forced = idle && !x86::vmmcall() && cmdline::has(h.boot().cmdline, b"nested");
    let note = match (exits, exited) {
        (None, Some(0)) => ", without an exit to hv",
        (None, Some(1)) => ", with an exit to hv",
        (Some(1), Some(1)) if forced => ", whether or not hv asks for the exit",
        _ => "",
    };
    match (exits, exited) {
        (_, Some(n)) if answered && n == exits.unwrap_or(n.min(1)) => {
            h.check(format_args!("a VP's {what}{note}"), true);
        }
        // CPUID.01H:ECX[3], MONITOR.
        (Some(1), Some(0)) if answered && idle && x86::cpuid(1, 0).ecx & (1 << 3) == 0 => h.skip(
            format_args!("a VP's {what}"),
            "no exit, and #UD, as from a processor that lacks it or whose firmware turned it off",
        ),
        (Some(1), Some(0))
            if ready
                && reason == ENCLS
                && matches!(wrote, Some(UD_BYTE | GP_BYTE))
                && !encls::exits() =>
        {
            h.skip(
                format_args!("a VP's {what}"),
                "the root's doesn't exit either: the processor has no SGX1, or doesn't let hv \
                 intercept ENCLS",
            );
        }
        _ => {
            let kind = RUN.control().message.header.kind.0;
            let got = format_args!("wrote {wrote:x?}, exits {exited:?}, last message {kind:#x}");
            h.check(format_args!("a VP's {what} (ready {ready}, {got})"), false);
        }
    }
}

/// Puts the VP in protected mode with its own GDT and IDT if `protected`, and otherwise in real
/// mode with the reset state's tables. CS and DS have base 0 either way: `read_only` left DS at its
/// page. Returns whether hv took the state.
pub(super) fn enter(child: u64, protected: bool) -> bool {
    let (cr0, selector, gdt, idt) = if protected {
        let (gdt, idt) = (GDT_CODE.0 as u64 - 8, IDT_UD.0 as u64 - 6 * 8);
        (UNPAGED_CR0, 8, (gdt, 0xf), (idt, 0x6f))
    } else {
        (RESET_CR0, 0, (0, 0xffff), (0, 0xffff))
    };
    let state = [
        (RegisterName::CR0, cr0, 0),
        (RegisterName::CS, 0, 0xffff | selector << 32 | 0x9b << 48),
        (RegisterName::DS, 0, 0xffff | 0x93 << 48),
        (RegisterName::GDTR, gdt.1 << 48, gdt.0),
        (RegisterName::IDTR, idt.1 << 48, idt.0),
    ];
    set_registers(child, &state) == Status::SUCCESS
}

/// The VP's code at [`CODE`] for the instruction `bytes`, which NOPs follow up to 6 bytes.
fn code(bytes: &[u8]) -> [u8; 19] {
    let mut code = [
        0xc7, 0x06, 0x00, 0x09, 0xa5, 0x5a, // mov word ptr [900h], 5aa5h
        0x90, 0x90, 0x90, 0x90, 0x90, 0x90, // the instruction
        0xa1, 0x00, 0x09, // mov ax, [900h]
        0xe7, 0xe9, // out e9h, ax
        0xeb, 0xfe, // jmp $
    ];
    code[6..][..bytes.len()].copy_from_slice(bytes);
    code
}

/// hv's count of the children's exits at index `reason` of Stats' exits scope, the second of its
/// two words, or `None` if the call fails.
pub(super) fn exits_of_children(reason: usize) -> Option<u64> {
    let input = [0, u64::from(StatsScope::EXITS.0) << 32];
    // SAFETY: Stats writes only the output page.
    let regs = unsafe { hypercall::paged(Control::simple(CallCode::STATS), input) };
    let read = hypercall::outcome(regs) == (Status::SUCCESS, 0);
    read.then(|| hypercall::output(2 * reason + 1))
}
