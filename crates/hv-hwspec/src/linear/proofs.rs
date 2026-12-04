// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The 8-byte words that translation reads, in every paging mode.

use vstd::prelude::*;

use super::*;
use crate::bits::{bit, bits, mask};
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

/// Translation reads at most one word that holds 0, in every paging mode: such a word holds no
/// present entry, and a walk goes on only past present entries. With paging off, it reads none.
pub proof fn lemma_reads_zero(
    mem: PhysMem,
    features: Features,
    regs: LinearRegs,
    la: u64,
    a: u64,
    b: u64,
)
    requires
        reads(mem, features, regs, la, a),
        reads(mem, features, regs, la, b),
        mem(a) == 0,
        mem(b) == 0,
    ensures
        a == b,
{
    match paging_kind(regs) {
        PagingKind::Off => {},
        PagingKind::Bits32 => {
            assert(0u64 >> 32u64 == 0u64 && 0u64 & 0xffff_ffffu64 == 0u64) by (bit_vector);
            assert(0u64 & (1u64 << 0u64) == 0u64) by (bit_vector);
        },
        PagingKind::Pae => {
            let mode = PaeMode { nxe: bit(regs.efer, 11), maxphyaddr: features.maxphyaddr };
            let pdpte = regs.pdptes[bits(la, 31, 30) as int];
            crate::table::proofs::lemma_walk_from_reads_zero(
                mem,
                crate::pae::proofs::reserved(mode),
                la,
                2,
                pdpte & mask(51, 12),
                a,
                b,
            );
        },
        _ => {
            let mode = paging_mode(features, regs);
            crate::table::proofs::lemma_walk_from_reads_zero(
                mem,
                crate::paging::proofs::reserved(mode),
                la,
                levels(mode),
                regs.cr3,
                a,
                b,
            );
        },
    }
}

} // verus!
