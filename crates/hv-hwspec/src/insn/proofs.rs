// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about instruction encodings: an encoded instruction is as long as its prefixes and its
//! body, so that a decoder that knows the instruction knows its length; and the instructions that
//! raise software interrupts or access MSRs are ones that a single step skips.

use vstd::prelude::*;

use super::*;

verus! {

/// An instruction that `bytes` encode is as long as its prefixes and its body: a decoder that
/// knows which instruction it is, as hv's SVM backend does from the exit code, has its length.
pub proof fn lemma_len(mode: Mode, bytes: Seq<u8>, insn: Insn, len: nat, lock: bool)
    requires
        encodes(mode, bytes, insn, len, lock),
    ensures
        len == prefix_len(mode, bytes) + body_len(insn),
{
    let op = bytes.subrange(prefix_len(mode, bytes) as int, len as int);
    assert(op.len() == len - prefix_len(mode, bytes));
}

/// An instruction that `bytes` encode as INT n, INT3, INTO, ICEBP, RDMSR, or WRMSR is one that a
/// single step skips (`step_skip`), whatever the code and RFLAGS.NT.
pub proof fn lemma_decoded_skip(
    mode: Mode,
    bytes: Seq<u8>,
    insn: Insn,
    len: nat,
    lock: bool,
    nt: bool,
)
    requires
        encodes(mode, bytes, insn, len, lock),
        insn is IntN || insn is Int3 || insn is Into || insn is Icebp || insn is Rdmsr
            || insn is Wrmsr,
    ensures
        step_skip(mode, bytes, nt),
{
    let start = prefix_len(mode, bytes);
    let op = bytes.subrange(start as int, len as int);
    lemma_len(mode, bytes, insn, len, lock);
    assert(op.len() == body_len(insn));
    match insn {
        Insn::IntN(n) => {
            assert(op[0] == 0xcdu8);
        },
        Insn::Int3 => {
            assert(op[0] == 0xccu8);
        },
        Insn::Into => {
            assert(op[0] == 0xceu8);
        },
        Insn::Icebp => {
            assert(op[0] == 0xf1u8);
        },
        Insn::Rdmsr => {
            assert(op[0] == 0x0fu8 && op[1] == 0x32u8);
        },
        Insn::Wrmsr => {
            assert(op[0] == 0x0fu8 && op[1] == 0x30u8);
        },
        _ => {},
    }
    assert(op[0] == bytes[start as int]);
    assert(opcode_byte(mode, bytes, 0) == Some(op[0]));
    if insn is Rdmsr || insn is Wrmsr {
        assert(op[1] == bytes[start + 1int]);
        assert(opcode_byte(mode, bytes, 1) == Some(op[1]));
    }
}

} // verus!
