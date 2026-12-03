// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The 8-byte words that translation reads, in every paging mode.

use vstd::prelude::*;

use super::*;
use crate::bits::bit;
use crate::pae::PaeMode;
use crate::paging32::Paging32Mode;

verus! {

/// Whether translating `la` in the paging mode that `regs` select reads an entry in the 8-byte
/// word at `gpa`.
pub open spec fn reads(
    mem: PhysMem,
    features: Features,
    regs: LinearRegs,
    la: u64,
    gpa: u64,
) -> bool {
    match paging_kind(regs) {
        PagingKind::Off => false,
        PagingKind::Bits32 => {
            let mode = Paging32Mode {
                pse: bit(regs.cr4, 4),
                pse36: features.pse36,
                maxphyaddr: features.maxphyaddr,
            };
            crate::paging32::proofs::walk_reads(mem, mode, regs.cr3, la, gpa)
        },
        PagingKind::Pae => {
            let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
            crate::pae::proofs::walk_reads(mem, mode, regs.pdptes, la, gpa)
        },
        _ => crate::paging::proofs::walk_reads(mem, paging_mode(features, regs), regs.cr3, la, gpa),
    }
}

} // verus!
