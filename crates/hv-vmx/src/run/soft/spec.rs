// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The soft registers among hv-hwspec's registers, and what its model says of them.

use hv_hwspec::regs::{Reg, entry_loads, exit_overwrites};
use hv_hwspec::vmx::controls::VmcsControls;
use vstd::prelude::*;

verus! {

/// Register `r` is a soft one (`vmcs::Soft`): CR2, DR0 to DR3, or DR6.
pub open spec fn soft(r: Reg) -> bool {
    match r {
        Reg::Cr2 => true,
        Reg::Dr(n) => n < 4 || n == 6,
        _ => false,
    }
}

/// No VM transition changes register `r`, whatever the VMCS's controls: in hv-hwspec's model, no
/// VM entry loads it, and no VM exit overwrites it.
pub open spec fn unswitched(r: Reg) -> bool {
    forall|c: VmcsControls|
        #![trigger entry_loads(c, r)]
        #![trigger exit_overwrites(c, r)]
        !entry_loads(c, r) && !exit_overwrites(c, r)
}

} // verus!
