// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's TLFS hypercalls (docs/abi.md, "Enlightenment fast paths"): how a child's VMCALL
//! passes its control word, in the TLFS's 64-bit form, or in its 32-bit form outside 64-bit mode.
use vstd::prelude::*;

use super::*;

verus! {

/// The 64-bit value that the TLFS's 32-bit form passes in registers `high`:`low` of `regs`: the
/// low 32 bits of `high`, then those of `low`.
pub open spec fn pair(regs: Regs, high: RegisterName, low: RegisterName) -> nat {
    field(reg_value(regs, reg(high)) as nat, 0, 0x1_0000_0000) * 0x1_0000_0000 + field(
        reg_value(regs, reg(low)) as nat,
        0,
        0x1_0000_0000,
    )
}

/// The control word of a child's VMCALL from a VP with registers `regs`: RCX in the 64-bit form,
/// and EDX:EAX in the 32-bit form.
pub open spec fn control(regs: Regs) -> nat {
    if long_mode(regs) {
        field(reg_value(regs, reg(register_name::RCX)) as nat, 0, U64_RANGE)
    } else {
        pair(regs, register_name::RDX, register_name::RAX)
    }
}

/// The TLFS call code of a child's VMCALL from a VP with registers `regs`: bits 15:0 of its
/// control word.
pub open spec fn call_code(regs: Regs) -> nat {
    code(control(regs))
}

} // verus!
