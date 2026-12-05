// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas about instruction encodings: an encoded instruction is as long as its prefixes and its
//! body, so that a decoder that knows the instruction knows its length.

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

} // verus!
