// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the MOV decoder computes: the legacy prefixes of an instruction's bytes, and the MOV that
//! the bytes after its prefixes give (`decoded`), which `proofs` shows to be exactly what
//! `hv_hwspec::insn::mov::encodes` relates the bytes to.

use hv_hwspec::insn::mov::{
    Gpr, Mov, address_size, byte_at, imm_len, imm_value, mem_len, reg_operand,
};
use hv_hwspec::insn::{Mode, operand_size, prefix_count, prefix_len, reg_of, rex_of};
use vstd::prelude::*;

verus! {

/// The legacy prefixes that `bytes` start with.
pub open spec fn legacy(bytes: Seq<u8>) -> Seq<u8> {
    bytes.take(prefix_count(bytes) as int)
}

/// The size, in bytes, of the move that opcode `o` makes at operand size `osize`, in bits: a byte
/// for 88h, 8Ah, C6h, A0h, and A2h, and the operand size otherwise.
pub open spec fn size_of(o: u8, osize: nat) -> nat {
    if o == 0x88 || o == 0x8a || o == 0xc6 || o == 0xa0 || o == 0xa2 {
        1
    } else {
        osize / 8
    }
}

/// The MOV that the bytes of `bytes` after their prefixes in code `mode` start with, and the
/// number of those bytes that it takes, or `None` if they start with none of the model's MOVs or
/// end too soon.
pub open spec fn decoded(mode: Mode, bytes: Seq<u8>) -> Option<(Mov, nat)> {
    let s = prefix_len(mode, bytes) as int;
    let tail = bytes.subrange(s, bytes.len() as int);
    let rex = rex_of(mode, bytes);
    let asize = address_size(mode, bytes);
    let o = byte_at(tail, 0);
    let m = byte_at(tail, 1);
    let at = 1 + mem_len(asize, m, byte_at(tail, 2));
    let size = size_of(o, operand_size(mode, bytes));
    if s >= bytes.len() {
        None
    } else if o == 0x88 || o == 0x89 || o == 0x8a || o == 0x8b {
        if tail.len() >= at && m >> 6u8 != 3 {
            let r = reg_operand(m, rex, size);
            Some(
                (
                    if o == 0x88 || o == 0x89 {
                        Mov::Store { size: size as u8, src: r }
                    } else {
                        Mov::Load { size: size as u8, dst: r }
                    },
                    at,
                ),
            )
        } else {
            None
        }
    } else if o == 0xc6 || o == 0xc7 {
        if tail.len() >= at + imm_len(size) && m >> 6u8 != 3 && reg_of(m) == 0 {
            Some(
                (
                    Mov::StoreImm { size: size as u8, imm: imm_value(tail, at as int, size) },
                    at + imm_len(size),
                ),
            )
        } else {
            None
        }
    } else if 0xa0 <= o <= 0xa3 {
        if tail.len() >= 1 + asize / 8 {
            let rax = Gpr { index: 0, high: false };
            Some(
                (
                    if o <= 0xa1 {
                        Mov::Load { size: size as u8, dst: rax }
                    } else {
                        Mov::Store { size: size as u8, src: rax }
                    },
                    1 + asize / 8,
                ),
            )
        } else {
            None
        }
    } else {
        None
    }
}

} // verus!
