// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The decoder finds exactly `spec::instruction`: what bytes encode is a function of them, since
//! `decode::spec::decoded` gives every encoding there is (`decode::proofs`).

use hv_hwspec::insn::{Insn, Mode, encodes, prefixes_ok};
use vstd::prelude::*;

use super::spec::instruction;
use crate::decode::proofs::{lemma_complete, lemma_sound};
use crate::decode::spec::{decoded, legacy};

verus! {

/// Bytes that encode instruction `insn`, of `len` bytes, with LOCK if `lock`, are
/// `instruction`'s.
pub proof fn lemma_found(mode: Mode, bytes: Seq<u8>, insn: Insn, len: nat, lock: bool)
    requires
        encodes(mode, bytes, insn, len, lock),
    ensures
        instruction(mode, bytes) == Some((insn, len, lock)),
{
    lemma_complete(mode, bytes, insn, len, lock);
}

/// Bytes that encode none of the model's instructions have none in `instruction`.
pub proof fn lemma_none(mode: Mode, bytes: Seq<u8>)
    requires
        bytes.len() <= 15,
        forall|insn: Insn, len: nat, lock: bool| !#[trigger] encodes(mode, bytes, insn, len, lock),
    ensures
        instruction(mode, bytes) is None,
{
    if let Some((insn, body)) = decoded(mode, bytes) {
        if prefixes_ok(legacy(bytes)) {
            lemma_sound(mode, bytes, insn, body);
        }
    }
}

} // verus!
