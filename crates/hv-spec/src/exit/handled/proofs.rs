// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the effects of the exits that hv handles itself (`super`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name;

use super::*;
use crate::abi::reg;
use crate::prim::*;

verus! {

/// Raising an exception (`raised`) changes only RFLAGS, the pending interruption and its PIC
/// origin: RIP and every other register stay as they were, so the VP takes the exception at the
/// instruction that exited.
pub proof fn lemma_raised_frame(regs: Regs, vector: nat, error_code: Option<nat>, n: RegId)
    requires
        n != reg(register_name::RFLAGS),
        n != reg(register_name::PENDING_INTERRUPTION),
        n != reg(register_name::PENDING_INTERRUPTION_ORIGIN),
    ensures
        raised(regs, vector, error_code).contains_key(n) == regs.contains_key(n),
        regs.contains_key(n) ==> raised(regs, vector, error_code)[n] == regs[n],
{
}

} // verus!
