// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the decoder computes: the legacy prefixes of an instruction's bytes, and the instruction
//! that its opcode bytes give (`decoded`), which `proofs` shows to be exactly what
//! `hv_hwspec::insn::encodes` relates the bytes to; and, for the single step, whether they start
//! with SYSRET (`sysret`).

use hv_hwspec::insn::{Insn, Mode, cr_of, opcode_byte, prefix_count, prefix_len, rex_of, rm_of};
use vstd::prelude::*;

verus! {

/// Whether the instruction that `bytes` start with in code `mode` is SYSRET in 64-bit code (0F 07):
/// the one of `insn::loads_rflags`' instructions whose TF, loaded from R11, takes its #DB "before
/// the target instruction executes" (APM Vol. 2 §13.1.4), where a TF that IRET or POPF loads traps
/// only after the next instruction.
pub open spec fn sysret(mode: Mode, bytes: Seq<u8>) -> bool {
    &&& mode is Long
    &&& opcode_byte(mode, bytes, 0) == Some(0x0fu8)
    &&& opcode_byte(mode, bytes, 1) == Some(0x07u8)
}

/// The legacy prefixes that `bytes` start with.
pub open spec fn legacy(bytes: Seq<u8>) -> Seq<u8> {
    bytes.take(prefix_count(bytes) as int)
}

/// The instruction that the opcode bytes of `bytes`, after their prefixes in code `mode`, give,
/// and the number of those bytes, or `None` if they give none of the model's instructions.
pub open spec fn decoded(mode: Mode, bytes: Seq<u8>) -> Option<(Insn, nat)> {
    let (s, n) = (prefix_len(mode, bytes) as int, bytes.len() as int);
    let p = legacy(bytes);
    let (lock, f2, f3, rex) = (
        p.contains(0xf0u8),
        p.contains(0xf2u8),
        p.contains(0xf3u8),
        rex_of(mode, bytes),
    );
    let b0 = bytes[s];
    let b1 = if s + 1 < n {
        bytes[s + 1]
    } else {
        0u8
    };
    let b2 = if s + 2 < n {
        bytes[s + 2]
    } else {
        0u8
    };
    if s >= n {
        None
    } else if b0 == 0xf4 {
        Some((Insn::Hlt, 1))
    } else if b0 == 0x90 && f3 && rex & 1 == 0 {
        Some((Insn::Pause, 1))
    } else if b0 == 0xf1 {
        Some((Insn::Icebp, 1))
    } else if b0 == 0xcc {
        Some((Insn::Int3, 1))
    } else if b0 == 0xce && mode is Legacy {
        Some((Insn::Into, 1))
    } else if b0 == 0xcd && s + 2 <= n {
        Some((Insn::IntN(b1), 2))
    } else if b0 != 0x0f || s + 2 > n {
        None
    } else if b1 == 0xa2 {
        Some((Insn::Cpuid, 2))
    } else if b1 == 0x32 {
        Some((Insn::Rdmsr, 2))
    } else if b1 == 0x30 {
        Some((Insn::Wrmsr, 2))
    } else if b1 == 0x33 {
        Some((Insn::Rdpmc, 2))
    } else if b1 == 0x08 {
        Some((Insn::Invd, 2))
    } else if b1 == 0x06 {
        Some((Insn::Clts, 2))
    } else if b1 == 0x09 && f3 {
        Some((Insn::Wbnoinvd, 2))
    } else if b1 == 0x09 && !f2 {
        Some((Insn::Wbinvd, 2))
    } else if s + 3 > n {
        None
    } else if b1 == 0x20 {
        Some((Insn::MovFromCr { cr: cr_of(b2, rex, lock), gpr: rm_of(b2, rex) }, 3))
    } else if b1 == 0x22 {
        Some((Insn::MovToCr { cr: cr_of(b2, rex, lock), gpr: rm_of(b2, rex) }, 3))
    } else if b1 != 0x01 {
        None
    } else if b2 >> 3u8 == 0x1e {
        Some((Insn::Lmsw { gpr: rm_of(b2, rex) }, 3))
    } else if b2 >> 3u8 == 0x1c {
        Some((Insn::Smsw { gpr: rm_of(b2, rex) }, 3))
    } else if rex & 1 != 0 {
        None
    } else if b2 == 0xd9 {
        Some((Insn::Vmmcall, 3))
    } else if f2 || f3 {
        None
    } else if b2 == 0xd1 {
        Some((Insn::Xsetbv, 3))
    } else if b2 == 0xc8 {
        Some((Insn::Monitor, 3))
    } else if b2 == 0xc9 {
        Some((Insn::Mwait, 3))
    } else if b2 == 0xfa {
        Some((Insn::Monitorx, 3))
    } else if b2 == 0xfb {
        Some((Insn::Mwaitx, 3))
    } else {
        None
    }
}

} // verus!
