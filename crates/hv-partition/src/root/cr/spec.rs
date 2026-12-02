// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

pub open spec fn actual_cr0(visible: u64) -> u64 {
    visible | CR0_NE
}

pub open spec fn actual_cr4(visible: u64) -> u64 {
    (visible & !CR4_OWNED) | CR4_VMXE
}

pub open spec fn visible_cr4(actual: u64) -> u64 {
    (actual & !CR4_OWNED) | (CR4_SHADOW & CR4_OWNED)
}

/// Whether the root's MOV to CR4 of `value` exits: it sets a bit that hv owns, since it differs
/// there from the shadow (SDM Vol. 3C §26.1.3). hv then injects #GP.
pub open spec fn cr4_write_exits(value: u64) -> bool {
    (value ^ CR4_SHADOW) & CR4_OWNED != 0
}

} // verus!
