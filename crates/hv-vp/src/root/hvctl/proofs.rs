// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Lemmas for `hvctl`: the decoder's MOV is the one that `spec::found` names, its
//! registers are ones that the VP has, and a load's `spec::loaded` is what hv-hwspec's
//! `insn::mov::load_writes` allows.

use vstd::prelude::*;

use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::proofs::lemma_unique;
use hv_hwspec::insn::mov::{Gpr, Mov, encodes, load_writes, reg_operand};
use hv_hwspec::insn::reg_of;

use super::spec::{found, loaded, names_gprs};

verus! {

/// MOV `mov`, `len` bytes long, which `bytes` encode in code `mode`, is the one that `found`
/// names: bytes encode at most one.
pub proof fn lemma_found(mode: Mode, bytes: Seq<u8>, mov: Mov, len: nat)
    requires
        encodes(mode, bytes, mov, len),
    ensures
        found(mode, bytes) == Some((mov, len)),
{
    let (m, l) = choose|m: Mov, l: nat| #[trigger] encodes(mode, bytes, m, l);
    lemma_unique(mode, bytes, mov, len, m, l);
}

/// ModRM's reg field and REX.R name one of the 16 registers.
pub proof fn lemma_reg_operand(m: u8, rex: u8, size: nat)
    ensures
        reg_operand(m, rex, size).index < 16,
{
    let r = reg_of(m);
    assert(((m >> 3u8) & 7u8) < 8u8) by (bit_vector);
    assert((r | 8u8) < 16u8 && (r | 0u8) < 16u8) by (bit_vector)
        requires
            r < 8u8,
    ;
}

/// The register that a MOV's bytes name is one of the 16 registers.
pub proof fn lemma_gprs(mode: Mode, bytes: Seq<u8>, mov: Mov, len: nat)
    requires
        encodes(mode, bytes, mov, len),
    ensures
        names_gprs(mov),
{
    assert forall|m: u8, rex: u8, size: nat| #[trigger] reg_operand(m, rex, size).index < 16 by {
        lemma_reg_operand(m, rex, size);
    }
}

/// A load's `loaded` is what the processor leaves in its register, in any code.
pub proof fn lemma_loaded(mode: Mode, old: u64, v: u64, size: u8, dst: Gpr)
    ensures
        load_writes(mode, size as nat, dst, old, v, loaded(old, v, size, dst)),
{
}

} // verus!
