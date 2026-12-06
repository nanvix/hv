// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The encodings of the instructions whose intercepts hv's SVM backend completes, from which it
//! finds their lengths, since it does without the next-RIP save, and the operand sizes and results
//! of the control-register forms that it completes, MOV CRn, SMSW, and LMSW: section numbers refer
//! to the AMD64 Architecture Programmer's Manual Vol. 3, General-Purpose and System Instructions,
//! publication 24594, revision 3.39 (October 2026), and its instruction reference pages. It also
//! classifies, by opcode, the instructions that a single step mustn't run (`step_skip`) and those
//! that load RFLAGS themselves (`loads_rflags`), for the backend's interrupt and NMI windows.
//!
//! An instruction is at most 15 bytes long (§1.1.2): legacy prefixes, at most one from each of
//! five groups (operand-size, 66h; address-size, 67h; the segment overrides; LOCK, F0h; and the
//! repeat prefixes, F2h and F3h), in any order (§1.2.1); in 64-bit code, a REX prefix (40h–4Fh)
//! immediately before the opcode (§1.2.7); the opcode, with its escape bytes; and the ModRM byte or
//! the immediate that the opcode takes. Two prefixes from one group give "undefined" results, and
//! outside 64-bit code 40h–4Fh are INC and DEC, not prefixes.
//!
//! `encodes` is a relation: it says which instruction and length a byte string encodes where Vol. 3
//! defines it, and leaves the other strings open, so that a decoder may refuse them. None of the
//! instructions takes a SIB byte or a displacement: MOV to or from a control register "is always
//! treated as a register-to-register (MOD = 11) instruction, regardless of the encoding of the MOD
//! field", and the model covers LMSW and SMSW in their register forms. The operand-size and
//! address-size overrides, the segment overrides, and REX.W don't change these forms' lengths.
//!
//! *Reading:* the repeat prefixes, F2h and F3h, "should only be used with" string instructions
//! (§1.2.6), and in the secondary opcode map they select other instructions in the rows that use
//! them (Tables A-3, A-4, and A-8). The model counts them as prefixes that these forms ignore in
//! the primary map, but for PAUSE (F3 90), and in the secondary map's rows that give no prefixed
//! forms. In 0F 09's cell, F3h selects WBNOINVD, and the model leaves WBINVD's F2h form open. In
//! Table A-8, where the ModRM byte is part of the opcode, F2h and F3h select VMGEXIT, which is
//! VMMCALL outside SEV-ES guests, or MCOMMIT in place of MONITORX (F3 0F 01 FA), and the table
//! gives these instructions no other F2h or F3h forms, which the model leaves open. REX.B extends
//! the opcode's register field, so that 90h with it is XCHG r8, rAX, not NOP or PAUSE, and the
//! r/m field "to specify a GPR or XMM register" (§1.4.4): Vol. 3 doesn't say what it does to an
//! r/m field that is part of the opcode, and the model leaves Table A-8's forms with REX.B open.
//!
//! *Reading:* in 64-bit code, the CS, DS, ES, and SS overrides "are treated as null prefixes" for
//! the multiple-prefix rules (§1.2.4, §B.7), but the model counts them among the segment overrides
//! in every mode, so that it leaves open the 64-bit strings that hold one of them besides another
//! segment override, which a decoder may then refuse. §1.2.1 allows one prefix from each of the
//! five groups, so the model takes LOCK with a repeat prefix, though Table 1-1's note 1 says that
//! an instruction "should" take "either a Lock or Repeat prefix": of these forms, only MOV CRn
//! takes LOCK (`lock_allowed`), to name CR8, and it ignores the repeat prefixes.

use vstd::prelude::*;

pub mod mov;
#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The code that an instruction is in: 64-bit code (EFER.LMA with CS.L), where 40h–4Fh are REX
/// prefixes and INTO is invalid, or any other code, real, virtual-8086, protected, or
/// compatibility mode, where the 16-bit and 32-bit forms of these instructions have the same
/// lengths, and whose default operand size is 32 bits if `d` and 16 bits otherwise (Table 1-2):
/// the code segment's D bit chooses it, and Vol. 2's Table 1-1 gives real and virtual-8086 mode
/// 16 bits.
pub enum Mode {
    Long,
    Legacy { d: bool },
}

/// An instruction that the model encodes. A register number is 0 to 15, as ModRM and REX give it.
pub enum Insn {
    Cpuid,
    Rdmsr,
    Wrmsr,
    Hlt,
    /// VMMCALL, 0F 01 D9, also with F2h or F3h, VMGEXIT's encoding, which "is interpreted as
    /// VMMCALL ... if VMGEXIT instruction is not executed by an SEV-ES guest".
    Vmmcall,
    Xsetbv,
    Monitor,
    Mwait,
    Monitorx,
    Mwaitx,
    Rdpmc,
    Wbinvd,
    Wbnoinvd,
    Invd,
    /// PAUSE, F3 90, without REX.B, with which 90h is XCHG r8, rAX (Vol. 3, XCHG).
    Pause,
    /// MOV reg, CRn: control register `cr` into general-purpose register `gpr`.
    MovFromCr { cr: u8, gpr: u8 },
    /// MOV CRn, reg: general-purpose register `gpr` into control register `cr`.
    MovToCr { cr: u8, gpr: u8 },
    Clts,
    /// LMSW from general-purpose register `gpr`.
    Lmsw { gpr: u8 },
    /// SMSW into general-purpose register `gpr`.
    Smsw { gpr: u8 },
    /// INT1, or ICEBP: F1h in the primary opcode map (Table A-1), with no reference page of its
    /// own (Vol. 2 §8.2.2 and Table 15-7 name it).
    Icebp,
    /// INT n, with its vector.
    IntN(u8),
    Int3,
    Into,
}

/// The group of legacy prefix `b` (Table 1-1): 0 for the operand-size override (66h), 1 for the
/// address-size override (67h), 2 for the segment overrides (2Eh, 36h, 3Eh, 26h, 64h, and 65h), 3
/// for LOCK (F0h), and 4 for the repeat prefixes (F2h and F3h); none for any other byte.
pub open spec fn prefix_group(b: u8) -> Option<u8> {
    if b == 0x66 {
        Some(0)
    } else if b == 0x67 {
        Some(1)
    } else if b == 0x2e || b == 0x36 || b == 0x3e || b == 0x26 || b == 0x64 || b == 0x65 {
        Some(2)
    } else if b == 0xf0 {
        Some(3)
    } else if b == 0xf2 || b == 0xf3 {
        Some(4)
    } else {
        None
    }
}

/// The number of legacy prefixes that `bytes` start with.
pub open spec fn prefix_count(bytes: Seq<u8>) -> nat
    decreases bytes.len(),
{
    if bytes.len() > 0 && prefix_group(bytes[0]) is Some {
        1 + prefix_count(bytes.drop_first())
    } else {
        0
    }
}

/// Whether legacy prefixes `p` take at most one prefix from each group (§1.2.1).
pub open spec fn prefixes_ok(p: Seq<u8>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < p.len() ==> #[trigger] prefix_group(p[i]) != #[trigger] prefix_group(p[j])
}

/// Whether byte `b` is a REX prefix in code `mode`: 40h to 4Fh, in 64-bit code (§1.2.7).
pub open spec fn is_rex(mode: Mode, b: u8) -> bool {
    mode is Long && 0x40 <= b <= 0x4f
}

/// The control register that MOV CRn's ModRM byte `m` names: its reg field (bits 5:3), with bit 3
/// from REX.R (bit 2 of `rex`, 0 without REX) or from LOCK (`lock`), which names CR8 in place of
/// CR0 on processors that support it (Fn8000_0001_ECX[AltMovCr8]), the others raising #UD.
pub open spec fn cr_of(m: u8, rex: u8, lock: bool) -> u8 {
    (((m >> 3u8) & 7) | (if rex & 4 != 0 || lock {
        8u8
    } else {
        0u8
    })) as u8
}

/// The general-purpose register that ModRM byte `m` names in its rm field (bits 2:0), with bit 3
/// from REX.B (bit 0 of `rex`, 0 without REX).
pub open spec fn rm_of(m: u8, rex: u8) -> u8 {
    ((m & 7) | (if rex & 1 != 0 {
        8u8
    } else {
        0u8
    })) as u8
}

/// Whether opcode bytes `op`, after the REX prefix `rex` (0 without one), are 0F 01 `m`, a form of
/// Table A-8, whose ModRM byte `m` is part of the opcode, without REX.B (bit 0 of `rex`).
pub open spec fn rm_opcode(op: Seq<u8>, rex: u8, m: u8) -> bool {
    op == seq![0x0fu8, 0x01u8, m] && rex & 1 == 0
}

/// Whether opcode bytes `op`, which follow the legacy prefixes `p` and the REX prefix `rex` (0
/// without one) in code `mode`, encode instruction `insn`, as its reference page gives it.
pub open spec fn body_encodes(mode: Mode, op: Seq<u8>, p: Seq<u8>, rex: u8, insn: Insn) -> bool {
    let f2 = p.contains(0xf2u8);
    let f3 = p.contains(0xf3u8);
    let lock = p.contains(0xf0u8);
    match insn {
        Insn::Cpuid => op == seq![0x0fu8, 0xa2u8],
        Insn::Rdmsr => op == seq![0x0fu8, 0x32u8],
        Insn::Wrmsr => op == seq![0x0fu8, 0x30u8],
        Insn::Hlt => op == seq![0xf4u8],
        Insn::Vmmcall => rm_opcode(op, rex, 0xd9),
        Insn::Xsetbv => !f2 && !f3 && rm_opcode(op, rex, 0xd1),
        Insn::Monitor => !f2 && !f3 && rm_opcode(op, rex, 0xc8),
        Insn::Mwait => !f2 && !f3 && rm_opcode(op, rex, 0xc9),
        Insn::Monitorx => !f2 && !f3 && rm_opcode(op, rex, 0xfa),
        Insn::Mwaitx => !f2 && !f3 && rm_opcode(op, rex, 0xfb),
        Insn::Rdpmc => op == seq![0x0fu8, 0x33u8],
        Insn::Wbinvd => !f2 && !f3 && op == seq![0x0fu8, 0x09u8],
        Insn::Wbnoinvd => f3 && op == seq![0x0fu8, 0x09u8],
        Insn::Invd => op == seq![0x0fu8, 0x08u8],
        Insn::Pause => f3 && rex & 1 == 0 && op == seq![0x90u8],
        Insn::MovFromCr { cr, gpr } => {
            &&& op.len() == 3 && op[0] == 0x0f && op[1] == 0x20
            &&& cr == cr_of(op[2], rex, lock) && gpr == rm_of(op[2], rex)
        },
        Insn::MovToCr { cr, gpr } => {
            &&& op.len() == 3 && op[0] == 0x0f && op[1] == 0x22
            &&& cr == cr_of(op[2], rex, lock) && gpr == rm_of(op[2], rex)
        },
        Insn::Clts => op == seq![0x0fu8, 0x06u8],
        Insn::Lmsw { gpr } => {
            &&& op.len() == 3 && op[0] == 0x0f && op[1] == 0x01
            &&& op[2] >> 3u8 == 0x1e && gpr == rm_of(op[2], rex)
        },
        Insn::Smsw { gpr } => {
            &&& op.len() == 3 && op[0] == 0x0f && op[1] == 0x01
            &&& op[2] >> 3u8 == 0x1c && gpr == rm_of(op[2], rex)
        },
        Insn::Icebp => op == seq![0xf1u8],
        Insn::IntN(n) => op == seq![0xcdu8, n],
        Insn::Int3 => op == seq![0xccu8],
        Insn::Into => mode is Legacy && op == seq![0xceu8],
    }
}

/// The number of prefix bytes that `bytes` start with in code `mode`: its legacy prefixes, and in
/// 64-bit code a REX prefix if the byte after them is one.
pub open spec fn prefix_len(mode: Mode, bytes: Seq<u8>) -> nat {
    let np = prefix_count(bytes);
    if np < bytes.len() && is_rex(mode, bytes[np as int]) {
        np + 1
    } else {
        np
    }
}

/// The REX prefix of `bytes` in code `mode`, or 0 if it has none.
pub open spec fn rex_of(mode: Mode, bytes: Seq<u8>) -> u8 {
    let np = prefix_count(bytes);
    if np < bytes.len() && is_rex(mode, bytes[np as int]) {
        bytes[np as int]
    } else {
        0
    }
}

/// Whether the first `len` of `bytes` encode instruction `insn` in code `mode`, `lock` saying
/// whether a LOCK prefix is among them: legacy prefixes, at most one from each group; in 64-bit
/// code, a REX prefix if the byte after them is one; then `insn`'s opcode bytes, with its ModRM
/// byte or immediate (`body_encodes`); and `len` at most 15.
pub open spec fn encodes(mode: Mode, bytes: Seq<u8>, insn: Insn, len: nat, lock: bool) -> bool {
    let p = bytes.take(prefix_count(bytes) as int);
    let start = prefix_len(mode, bytes);
    &&& prefixes_ok(p)
    &&& lock == p.contains(0xf0u8)
    &&& start <= len <= 15 && len <= bytes.len()
    &&& body_encodes(mode, bytes.subrange(start as int, len as int), p, rex_of(mode, bytes), insn)
}

/// The number of bytes of `insn`'s encoding after its prefixes: its opcode, with escape bytes, and
/// the ModRM byte or immediate that it takes.
pub open spec fn body_len(insn: Insn) -> nat {
    match insn {
        Insn::Hlt | Insn::Pause | Insn::Icebp | Insn::Int3 | Insn::Into => 1,
        Insn::Cpuid
        | Insn::Rdmsr
        | Insn::Wrmsr
        | Insn::Rdpmc
        | Insn::Wbinvd
        | Insn::Wbnoinvd
        | Insn::Invd
        | Insn::Clts
        | Insn::IntN(_) => 2,
        _ => 3,
    }
}

/// Whether instruction `insn` may carry a LOCK prefix: only MOV to or from CR0, which LOCK turns
/// into MOV to or from CR8 on processors that support it (Fn8000_0001_ECX[AltMovCr8]). With any
/// other of these instructions, LOCK raises #UD (§1.2.5), as it does with CR8 without that support.
pub open spec fn lock_allowed(insn: Insn) -> bool {
    match insn {
        Insn::MovFromCr { cr, .. } | Insn::MovToCr { cr, .. } => cr == 8,
        _ => false,
    }
}

/// The operand size, in bits, of an instruction in `bytes`, in code `mode`, whose operand size the
/// default and the prefixes choose, as SMSW's does (Table 1-2): in 64-bit code, 64 with REX.W,
/// over which 66h is ignored (§1.4.4), and otherwise 16 with 66h and 32 without; elsewhere, 66h
/// selects the size that isn't the default.
pub open spec fn operand_size(mode: Mode, bytes: Seq<u8>) -> nat {
    let o = bytes.take(prefix_count(bytes) as int).contains(0x66u8);
    match mode {
        Mode::Long => if rex_of(mode, bytes) & 8 != 0 {
            64
        } else if o {
            16
        } else {
            32
        },
        Mode::Legacy { d } => if d != o {
            32
        } else {
            16
        },
    }
}

/// The value that MOV to or from a control register moves from source value `v` in code `mode`:
/// "In 64-bit mode, the operand size is fixed at 64 bits ... In non-64-bit mode, the operand size
/// is fixed at 32 bits and the upper 32 bits of the destination are forced to 0" (MOV CRn), so
/// that 66h and REX.W don't change it.
pub open spec fn cr_moved(mode: Mode, v: u64) -> u64 {
    match mode {
        Mode::Long => v,
        Mode::Legacy { .. } => v & 0xffff_ffff,
    }
}

/// Whether `new` is what SMSW, in register form at operand size `size` (`operand_size`), leaves in
/// its destination register, whose value was `old`, with CR0 `cr0`, in code `mode` (SMSW; §B.1,
/// Table B-1):
/// - 16: CR0's low 16 bits in bits 15:0, the other bits kept, as 16-bit results keep them;
/// - 32: CR0's low 32 bits, zero-extended in 64-bit code, as 32-bit results are there;
/// - 64: CR0.
///
/// Outside 64-bit code, bits 63:32 are left open: there "the upper 32 bits of the GPRs are
/// undefined and not accessible to software" (§B.1).
pub open spec fn smsw_writes(mode: Mode, size: nat, cr0: u64, old: u64, new: u64) -> bool {
    let full = if size == 64 {
        cr0
    } else if size == 32 {
        cr0 & 0xffff_ffff
    } else {
        (old & !0xffffu64) | (cr0 & 0xffff)
    };
    match mode {
        Mode::Long => new == full,
        Mode::Legacy { .. } => new & 0xffff_ffff == full & 0xffff_ffff,
    }
}

/// The value that LMSW, with CR0 `cr0` and source value `v`, leaves in CR0: it "Loads the lower
/// four bits of the 16-bit register ... into bits 3:0", PE, MP, EM, and TS, and "can set CR0.PE,
/// but cannot clear it" (LMSW).
pub open spec fn lmsw_cr0(cr0: u64, v: u64) -> u64 {
    (cr0 & !0xfu64) | (v & 0xf) | (cr0 & 1)
}

/// Byte `i` of the opcode of the instruction that `bytes` start with in code `mode`, counting from
/// the first byte after its prefixes (`prefix_len`), if `bytes` reach it.
pub open spec fn opcode_byte(mode: Mode, bytes: Seq<u8>, i: nat) -> Option<u8> {
    let k = prefix_len(mode, bytes) + i;
    if k < bytes.len() {
        Some(bytes[k as int])
    } else {
        None
    }
}

/// The reg field (bits 5:3) of ModRM byte `m`, which extends the opcode of a group's instructions.
pub open spec fn reg_of(m: u8) -> u8 {
    ((m >> 3u8) & 7) as u8
}

/// Whether a single step, which runs one instruction with RFLAGS.TF set and DEBUGCTL.BTF clear
/// (Vol. 2 §13.1.4, §13.1.1.6), would let TF reach the guest or miss its #DB right after the
/// instruction that `bytes` start with, in code `mode` with RFLAGS.NT `nt`. By opcode, and ModRM's
/// reg field for 8Eh and FFh:
/// - PUSHF (9C) "copies the rFLAGS register (except for the VM and RF flags) onto the stack";
///   SYSCALL (0F 05) saves RFLAGS in R11 in long mode and masks it with SFMASK;
/// - INT n (CD), INT3 (CC), and INTO (CE) push an rFLAGS image and "clear the rFLAGS[TF] bit when
///   they are executed" (Vol. 2 §13.1.4); ICEBP (F1) "dispatches through IDT vector 1" (Vol. 2
///   Table 15-7) as they dispatch through theirs;
/// - far CALL (9A, FF /3) and far JMP (EA, FF /5) outside 64-bit code, and IRET (CF) there with NT
///   set, can switch tasks, which saves "EFLAGS" in the current TSS (Vol. 2 §12.3.2), as INT n
///   through a task gate does; 64-bit code has no task switches: "Hardware task switches are not
///   supported in long mode" (Vol. 3's CALL (Far) and JMP (Far); Vol. 2 §12.2.5);
/// - MOV SS (8E /2) and POP SS (17) hold "debug exceptions" until "the instruction immediately
///   following" completes (Vol. 2 §8.1.4);
/// - RDMSR and WRMSR (0F 32, 0F 30) can reach IA32_DEBUGCTL, whose BTF makes TF step only control
///   transfers (Vol. 2 §13.1.1.6).
///
/// *Strict:* it also holds where `bytes` don't settle the instruction: when fewer than three bytes
/// follow the prefixes that `prefix_len` counts, which an escape byte with a third opcode byte or a
/// ModRM byte may need, and when the first of them is still a prefix (`is_prefix`), as after a REX
/// that a legacy prefix or another REX follows, where a REX "must immediately precede the opcode or
/// first escape byte" (§1.2.7).
///
/// *Reading:* no other instruction saves an rFLAGS image, holds the #DB of a step, or reaches
/// DEBUGCTL: in Vol. 3's pseudo-code, only INT n's, INT3's, INTO's, and PUSHF's push rFLAGS, only
/// SYSCALL's saves it in a register, and only far CALL's, far JMP's, INT n's, and IRET's switch
/// tasks. An instruction that faults delivers its exception instead of completing, which pushes TF
/// as an interrupt does; that is outside this classification.
pub open spec fn step_skip(mode: Mode, bytes: Seq<u8>, nt: bool) -> bool {
    let k = prefix_len(mode, bytes);
    if bytes.len() < k + 3 {
        true
    } else {
        let op = bytes[k as int];
        let m = bytes[k + 1int];
        ||| is_prefix(mode, op)
        ||| op == 0x9c || op == 0xcd || op == 0xcc || op == 0xce || op == 0xf1 || op == 0x17
        ||| mode is Legacy && (op == 0x9a || op == 0xea || nt && op == 0xcf)
        ||| op == 0x0f && (m == 0x05 || m == 0x30 || m == 0x32)
        ||| op == 0x8e && reg_of(m) == 2
        ||| mode is Legacy && op == 0xff && (reg_of(m) == 3 || reg_of(m) == 5)
    }
}

/// Whether byte `b` is a prefix in code `mode`: a legacy prefix (`prefix_group`), or in 64-bit code
/// a REX prefix.
pub open spec fn is_prefix(mode: Mode, b: u8) -> bool {
    prefix_group(b) is Some || is_rex(mode, b)
}

/// Whether the instruction that `bytes` start with in code `mode`, one that `step_skip` lets a step
/// run, loads RFLAGS, TF included, from an image: POPF (9D) and IRET (CF) from the stack, and
/// SYSRET (0F 07) from R11 in 64-bit code, "If executed in 64-bit mode" (SYSRET). "TF may be set by
/// the IRET, POPF or SYSRET instructions" (Vol. 2 §13.1.4); outside 64-bit code SYSRET only "sets
/// EFLAGS.IF". A TF that IRET or POPF sets takes its #DB after the next instruction, but one that
/// SYSRET sets takes it "before the target instruction executes" (§13.1.4). *Reading:* the other
/// instructions that change TF are in `step_skip`: INT n, INT3, INTO, and ICEBP clear it, SYSCALL
/// masks it, and a task switch loads it from the new TSS. RSM loads it from SMRAM, but raises #UD
/// outside SMM (RSM), where hv's guests always run.
pub open spec fn loads_rflags(mode: Mode, bytes: Seq<u8>) -> bool {
    let op = opcode_byte(mode, bytes, 0);
    ||| op == Some(0x9du8) || op == Some(0xcfu8)
    ||| mode is Long && op == Some(0x0fu8) && opcode_byte(mode, bytes, 1) == Some(0x07u8)
}

} // verus!
