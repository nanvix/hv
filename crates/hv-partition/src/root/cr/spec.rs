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

/// Whether the root's MOV to CR4 of `value` exits: it differs from the read shadow in a bit that hv
/// owns (SDM Vol. 3C §26.1.3). With the shadow 0, that's a write that sets an owned bit
/// (`proofs::lemma_cr4_write`), which hv answers with #GP.
pub open spec fn cr4_write_exits(value: u64) -> bool {
    (value ^ CR4_SHADOW) & CR4_OWNED != 0
}

} // verus!
