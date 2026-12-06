// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The encodings of MOV between memory and a general-purpose register or an immediate, a load or a
//! store of 1, 2, 4, or 8 bytes, and what such a MOV moves. hv completes these accesses itself
//! where it keeps a page unmapped to emulate it, as it does a child's xAPIC page: the exit gives the
//! access's guest-physical address, and hv's MOV decoder reads the rest from the instruction's
//! bytes, its length included, which neither backend reports for an access that faults. Section
//! numbers refer to the AMD64 Architecture Programmer's Manual Vol. 3, as `insn`'s do, and the
//! instruction's reference page is MOV's.
//!
//! The forms are MOV's with a memory operand, in the primary opcode map (Table A-1):
//! - 88h /r and 89h /r store the register that ModRM's reg field names to the memory operand that
//!   its mod and r/m fields name, and 8Ah /r and 8Bh /r load the register from it. Mod 11b names a
//!   register instead, so the model leaves it out.
//! - C6h /0 and C7h /0 store an immediate to such an operand.
//! - A0h and A1h load AL or rAX from a memory offset, and A2h and A3h store AL or rAX to one.
//!
//! 88h, 8Ah, C6h, A0h, and A2h move a byte, whatever the prefixes: neither 66h nor REX.W changes a
//! byte operation (§1.4.4). The others move `insn::operand_size`'s operand size, 2, 4, or 8 bytes.
//!
//! After ModRM come the bytes that the memory operand takes at its address size (`address_size`):
//! - with 16-bit addresses, a 2-byte displacement for mod 00b with r/m 110b and for mod 10b, and a
//!   1-byte one for mod 01b (Table A-47);
//! - with 32-bit and 64-bit addresses, a SIB byte for r/m 100b (Table 1-14), then a 4-byte
//!   displacement for mod 00b with r/m 101b or with SIB.base 101b (Table 1-13), and for mod 10b,
//!   and a 1-byte one for mod 01b. In 64-bit code, mod 00b with r/m 101b is RIP-relative, with the
//!   same displacement (§1.7.1). REX.B and REX.X change none of these forms (§1.7.2, Table 1-17),
//!   and REX.R doesn't change the /0 of C6h and C7h: it "is ignored" where the reg field extends
//!   the opcode (§1.4.4).
//!
//! A memory offset has the address size: "In opcodes A0 through A3, the memory offsets (called
//! moffsets) are address sized" (MOV). An immediate follows the memory operand (§1.6): a byte for
//! C6h, and for C7h, 2 bytes at operand size 16 and 4 bytes otherwise, which an 8-byte store
//! sign-extends ("Move a 32-bit signed immediate value to a 64-bit register or memory operand").
//!
//! The model doesn't give the address of the memory operand, which hv takes from the exit. It
//! leaves out LOCK, with which MOV raises #UD (§1.2.5) before it reaches memory, and the repeat
//! prefixes, which "should only be used with" string instructions (§1.2.6): a decoder may refuse a
//! MOV that carries one. Intel's processors take F3h with 88h, 89h, C6h, and C7h as XRELEASE, a
//! hint that leaves an ordinary store where hardware lock elision is absent, so such a decoder
//! refuses a store that they run. *Reading:* as in `insn`, the CS, DS, ES, and SS overrides count
//! as segment overrides in 64-bit code too, where they're ignored (Table 1-5) but for Upper Address
//! Ignore's canonical check (Vol. 2 §2.5.2), which changes neither a MOV's length nor its operands.
//! So the model leaves open a MOV that carries one of them besides another segment override, which
//! is stricter than §1.2.4, whose rules make them null prefixes there: the processor runs 2Eh 64h
//! 89h ... as a store through FS. And a REX prefix must come right before the opcode (§1.2.7).

use vstd::prelude::*;

#[cfg(verus_only)]
use super::{Mode, operand_size, prefix_count, prefix_len, prefixes_ok, reg_of, rex_of};

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A general-purpose register operand: register `index`, 0 to 15, as ModRM's reg field and REX.R
/// give it; or, if `high`, bits 15:8 of register `index`, 0 to 3, AH, CH, DH, or BH.
pub struct Gpr {
    pub index: u8,
    pub high: bool,
}

/// A MOV that `encodes` relates bytes to: a load or a store of `size` bytes, 1, 2, 4, or 8.
pub enum Mov {
    /// MOV reg, mem (8Ah, 8Bh), or MOV AL or rAX, moffset (A0h, A1h): `size` bytes from memory
    /// into register `dst`.
    Load { size: u8, dst: Gpr },
    /// MOV mem, reg (88h, 89h), or MOV moffset, AL or rAX (A2h, A3h): register `src`'s `size`
    /// bytes to memory.
    Store { size: u8, src: Gpr },
    /// MOV mem, imm (C6h /0, C7h /0): `size` bytes of `imm` to memory, `imm` being the immediate,
    /// which an 8-byte store sign-extends.
    StoreImm { size: u8, imm: u64 },
}

/// The address size, in bits, of an instruction in `bytes`, in code `mode` (Table 1-3): in 64-bit
/// code, 32 with 67h and 64 without; elsewhere, 67h selects the size that isn't the default, which
/// the code segment's D bit chooses, as it chooses the default operand size (`Mode`).
pub open spec fn address_size(mode: Mode, bytes: Seq<u8>) -> nat {
    let a = bytes.take(prefix_count(bytes) as int).contains(0x67u8);
    match mode {
        Mode::Long => if a {
            32
        } else {
            64
        },
        Mode::Legacy { d } => if d != a {
            32
        } else {
            16
        },
    }
}

/// Byte `i` of `b`, or 0 past its end.
pub open spec fn byte_at(b: Seq<u8>, i: int) -> u8 {
    if 0 <= i < b.len() {
        b[i]
    } else {
        0
    }
}

/// The number of bytes of a memory operand at address size `asize`, in bits, whose ModRM byte `m`
/// has mod (bits 7:6) other than 11b: the ModRM byte; with 32-bit and 64-bit addresses, the SIB
/// byte that r/m (bits 2:0) 100b takes, the byte after ModRM, `sib`; and the displacement.
pub open spec fn mem_len(asize: nat, m: u8, sib: u8) -> nat {
    let md = m >> 6u8;
    let rm = m & 7;
    if asize == 16 {
        if md == 1 {
            2
        } else if md == 2 || rm == 6 {
            3
        } else {
            1
        }
    } else {
        let s: nat = if rm == 4 {
            1
        } else {
            0
        };
        let disp: nat = if md == 1 {
            1
        } else if md == 2 || rm == 5 || (rm == 4 && sib & 7 == 5) {
            4
        } else {
            0
        };
        1 + s + disp
    }
}

/// The register operand that ModRM byte `m`'s reg field (bits 5:3) names for an operand of `size`
/// bytes, with REX.R, bit 2 of the REX prefix `rex` (0 without one): for a byte, 4 to 7 name AH,
/// CH, DH, and BH without a REX prefix, and with one, the low bytes of rSP, rBP, rSI, and rDI
/// (§1.8.1, Table 1-10).
pub open spec fn reg_operand(m: u8, rex: u8, size: nat) -> Gpr {
    let r = reg_of(m);
    if size == 1 && rex == 0 && r >= 4 {
        Gpr { index: (r - 4) as u8, high: true }
    } else {
        Gpr {
            index: (r | if rex & 4 != 0 {
                8u8
            } else {
                0u8
            }) as u8,
            high: false,
        }
    }
}

/// The value of the `n` bytes of `b` from index `i`, little-endian: "Multi-byte values are stored
/// with their least-significant byte at the lowest byte address" (Preface, "Endian Order").
pub open spec fn le(b: Seq<u8>, i: int, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        b[i] as nat + 256 * le(b, i + 1, (n - 1) as nat)
    }
}

/// The number of bytes of the immediate of a C6h or C7h store of `size` bytes: 4 for 8 bytes, and
/// `size` otherwise.
pub open spec fn imm_len(size: nat) -> nat {
    if size == 8 {
        4
    } else {
        size
    }
}

/// The value that a C6h or C7h store of `size` bytes writes, from the immediate's bytes, which
/// start at index `i` of `b`: the immediate, sign-extended from 4 bytes for an 8-byte store.
pub open spec fn imm_value(b: Seq<u8>, i: int, size: nat) -> u64 {
    let v = le(b, i, imm_len(size));
    if size == 8 && v >= 0x8000_0000 {
        (v + 0xffff_ffff_0000_0000) as u64
    } else {
        v as u64
    }
}

/// Whether opcode bytes `op`, which follow the legacy prefixes and the REX prefix `rex` (0 without
/// one), encode MOV `mov`, at operand size `osize` and address size `asize`, in bits.
pub open spec fn body_encodes(op: Seq<u8>, rex: u8, osize: nat, asize: nat, mov: Mov) -> bool {
    let o = byte_at(op, 0);
    let m = byte_at(op, 1);
    let at = 1 + mem_len(asize, m, byte_at(op, 2));
    let size: nat = if o == 0x88 || o == 0x8a || o == 0xc6 || o == 0xa0 || o == 0xa2 {
        1
    } else {
        osize / 8
    };
    if o == 0x88 || o == 0x89 || o == 0x8a || o == 0x8b {
        &&& op.len() == at && m >> 6u8 != 3
        &&& mov == if o == 0x88 || o == 0x89 {
            Mov::Store { size: size as u8, src: reg_operand(m, rex, size) }
        } else {
            Mov::Load { size: size as u8, dst: reg_operand(m, rex, size) }
        }
    } else if o == 0xc6 || o == 0xc7 {
        &&& op.len() == at + imm_len(size) && m >> 6u8 != 3 && reg_of(m) == 0
        &&& mov == Mov::StoreImm { size: size as u8, imm: imm_value(op, at as int, size) }
    } else if 0xa0 <= o <= 0xa3 {
        &&& op.len() == 1 + asize / 8
        &&& mov == if o <= 0xa1 {
            Mov::Load { size: size as u8, dst: Gpr { index: 0, high: false } }
        } else {
            Mov::Store { size: size as u8, src: Gpr { index: 0, high: false } }
        }
    } else {
        false
    }
}

/// Whether the first `len` of `bytes` encode MOV `mov` in code `mode`: legacy prefixes, at most one
/// from each group, with neither LOCK nor a repeat prefix; in 64-bit code, a REX prefix if the byte
/// after them is one; then the opcode and the bytes that it takes (`body_encodes`); and `len` at
/// most 15 (§1.1.2).
pub open spec fn encodes(mode: Mode, bytes: Seq<u8>, mov: Mov, len: nat) -> bool {
    let p = bytes.take(prefix_count(bytes) as int);
    let start = prefix_len(mode, bytes);
    &&& prefixes_ok(p)
    &&& !p.contains(0xf0u8) && !p.contains(0xf2u8) && !p.contains(0xf3u8)
    &&& start <= len <= 15 && len <= bytes.len()
    &&& body_encodes(
        bytes.subrange(start as int, len as int),
        rex_of(mode, bytes),
        operand_size(mode, bytes),
        address_size(mode, bytes),
        mov,
    )
}

/// The value that a store of `size` bytes from register operand `src` writes, the register holding
/// `r`: its low `size` bytes, or bits 15:8 for AH, CH, DH, and BH.
pub open spec fn store_value(size: nat, src: Gpr, r: u64) -> u64 {
    if src.high {
        (r >> 8u64) & 0xff
    } else if size == 1 {
        r & 0xff
    } else if size == 2 {
        r & 0xffff
    } else if size == 4 {
        r & 0xffff_ffff
    } else {
        r
    }
}

/// Whether `new` is what a load of `size` bytes of value `v` leaves in the register that `dst`
/// names, which held `old`, in code `mode` (§B.1):
/// - a byte in bits 7:0, or in bits 15:8 for AH, CH, DH, and BH, and 2 bytes in bits 15:0, the
///   register's other bits kept: "Operations on 8-bit and 16-bit operands in 64-bit mode leave the
///   high 56 or 48 bits ... unchanged";
/// - 4 bytes in bits 31:0, zero-extended in 64-bit code: "Operations on 32-bit operands in 64-bit
///   mode zero-extend the high 32 bits";
/// - 8 bytes in all 64 bits.
///
/// Outside 64-bit code, bits 63:32 are left open: there "the upper 32 bits of the GPRs are
/// undefined and not accessible to software".
pub open spec fn load_writes(mode: Mode, size: nat, dst: Gpr, old: u64, v: u64, new: u64) -> bool {
    let full = if dst.high {
        (old & !0xff00u64) | ((v & 0xff) << 8u64)
    } else if size == 1 {
        (old & !0xffu64) | (v & 0xff)
    } else if size == 2 {
        (old & !0xffffu64) | (v & 0xffff)
    } else if size == 4 {
        v & 0xffff_ffff
    } else {
        v
    };
    match mode {
        Mode::Long => new == full,
        Mode::Legacy { .. } => new & 0xffff_ffff == full & 0xffff_ffff,
    }
}

} // verus!
