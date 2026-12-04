// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The views in which TranslateGva's proof gives the walk's registers to hv-spec's
//! `translate::walk`.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_hwspec::linear::LinearRegs;
use hv_partition::partition::vp::spec::regs_of;
use hv_virt::block::ControlBlock;

use super::super::regs::spec::value;
use super::*;
use crate::record::Record;

verus! {

impl VpRegs {
    /// The paging registers and PKRU, as hv-spec's walk takes them: with no PDPTEs, which the walk
    /// reads itself in PAE mode.
    pub open spec fn linear(self) -> LinearRegs {
        LinearRegs {
            cr0: self.cr0,
            cr3: self.cr3,
            cr4: self.cr4,
            efer: self.efer,
            pdptes: seq![0u64, 0, 0, 0],
            pkru: self.pkru as u64,
            pkrs: 0,
        }
    }

    /// Whether the registers select PAE paging: CR0.PG and CR4.PAE set, and IA32_EFER.LME clear.
    pub open spec fn pae(self) -> bool {
        hv_hwspec::linear::paging_kind(self.linear()) is Pae
    }
}

/// Register `n` of the VP whose record is `rec`, in the TLFS format, with the register page's dirty
/// fields `dirty` in place of the VP's own: the last pair for `n`, or the record's value.
pub open spec fn field<B: ControlBlock>(rec: Record<B>, dirty: Seq<(u32, u128)>, n: nat) -> int {
    if regs_of(dirty).contains_key(n) {
        regs_of(dirty)[n]
    } else {
        value(rec, n)
    }
}

/// The registers that `VpRegs::of` takes from record `rec`, with the dirty fields `dirty` in place,
/// and PKRU `pkru`.
pub open spec fn vp_regs<B: ControlBlock>(
    rec: Record<B>,
    pkru: u32,
    dirty: Seq<(u32, u128)>,
) -> VpRegs {
    VpRegs {
        cr0: field(rec, dirty, name::CR0.0 as nat) as u64,
        cr3: field(rec, dirty, name::CR3.0 as nat) as u64,
        cr4: field(rec, dirty, name::CR4.0 as nat) as u64,
        efer: field(rec, dirty, name::EFER.0 as nat) as u64,
        ss: ((field(rec, dirty, name::SS.0 as nat) as u128) >> 112u128) as u64,
        rflags: field(rec, dirty, name::RFLAGS.0 as nat) as u64,
        pkru,
    }
}

} // verus!
