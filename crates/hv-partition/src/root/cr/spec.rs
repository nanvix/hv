// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_hwspec::bits::bit;
use hv_hwspec::cr::{CrState, cr0_after_mov, efer_after_mov_to_cr0, mov_to_cr0_faults};

use super::*;

verus! {

pub open spec fn actual_cr0(visible: u64) -> u64 {
    visible | CR0_NE
}

/// The CR4 bits that hv owns in the root (`super::cr4_mask`).
pub open spec fn cr4_mask(hide_cet: bool) -> u64 {
    if hide_cet {
        CR4_OWNED | CR4_CET
    } else {
        CR4_OWNED
    }
}

pub open spec fn actual_cr4(visible: u64, fixed: u64) -> u64 {
    (visible & !CR4_OWNED) | fixed
}

pub open spec fn visible_cr4(actual: u64) -> u64 {
    (actual & !CR4_OWNED) | (CR4_SHADOW & CR4_OWNED)
}

/// Whether the root's MOV to CR4 of `value` exits: it differs from the read shadow in a bit that hv
/// owns (SDM Vol. 3C §26.1.3, and hv-virt's `Owned::write_exits`). With the shadow 0, that's a
/// write that sets an owned bit (`proofs::lemma_cr4_write`), which hv answers with #GP.
pub open spec fn cr4_write_exits(value: u64, hide_cet: bool) -> bool {
    (value ^ CR4_SHADOW) & cr4_mask(hide_cet) != 0
}

pub open spec fn cr0_shadow(actual: u64, shadow: u64) -> u64 {
    (actual & (CR0_PE | CR0_NE | CR0_PG)) | (shadow & CR0_NW)
}

pub open spec fn cr0_runs(cr0: u64) -> u64 {
    cr0 & !CR0_NW
}

pub open spec fn cr0_write(s: CrState, value: u64) -> Cr0Write {
    if mov_to_cr0_faults(s, value) || !bit(value, 5) {
        Cr0Write::Gp
    } else if !bit(s.cr0, 31) && bit(value, 31) && bit(s.cr4, 5) && !bit(s.efer, 8) {
        Cr0Write::Unsupported
    } else {
        Cr0Write::Write { cr0: cr0_after_mov(value), efer: efer_after_mov_to_cr0(s, value) }
    }
}

pub open spec fn cr0_lmsw(cr0: u64, source: u16) -> u64 {
    (cr0 & !0xfu64) | (source as u64 & 0xf) | (cr0 & CR0_PE)
}

} // verus!
