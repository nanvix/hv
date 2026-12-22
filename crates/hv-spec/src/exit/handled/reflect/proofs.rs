// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs about the reflection of an exception that hv intercepts in a child (`super`).

use vstd::prelude::*;

use hv_abi_verus::register::register_name;

use super::*;
use crate::abi::{reg, reg_value};
use crate::prim::*;

verus! {

/// A reflection that shuts the VP down (`shutdown`) leaves it no pending interruption, and every
/// other register as it was but the pending interruption's PIC origin, which it clears: the
/// premise that hv-vp's `switch::reflected` takes of `exit::handled_effect` for such an exception.
pub proof fn lemma_shutdown(info: ExitInfo, regs: Regs)
    requires
        shutdown(info),
    ensures
        reflected(info, regs) == pending(regs, 0),
        reg_value(reflected(info, regs), reg(register_name::PENDING_INTERRUPTION)) == 0,
{
    reveal(reflected);
}

/// A reflection changes only RFLAGS, DR6, DR7, CR2, the pending interruption, and its PIC origin:
/// RIP and every other register stay as they were, so the VP takes the exception at the
/// instruction that exited, or past it for a software exception, whose delivery pushes the
/// return address past it.
pub proof fn lemma_reflected_frame(info: ExitInfo, regs: Regs, n: RegId)
    requires
        n != reg(register_name::RFLAGS),
        n != reg(register_name::DR6),
        n != reg(register_name::DR7),
        n != reg(register_name::CR2),
        n != reg(register_name::PENDING_INTERRUPTION),
        n != reg(register_name::PENDING_INTERRUPTION_ORIGIN),
    ensures
        reflected(info, regs).contains_key(n) == regs.contains_key(n),
        regs.contains_key(n) ==> reflected(info, regs)[n] == regs[n],
{
    reveal(reflected);
}

} // verus!
