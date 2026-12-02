// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The speculation mitigations that hv applies on every partition change, chosen from what each
//! CPU enumerates (docs/architecture/partitions-and-world-switch.md, "Speculation mitigations").
//! Hybrid CPUs enumerate differently by core type (RFDS affects only the Alder Lake E-cores), so
//! each CPU chooses its own from its own CPUID and IA32_ARCH_CAPABILITIES.
//!
//! When each applies:
//! - IBPB, on every partition change: before hv enters a child after the root, and before it
//!   enters the root after a child, since the root runs as a guest too, and enhanced IBRS doesn't
//!   separate one guest from another.
//! - The L1D flush, right before every entry into a child, on CPUs that L1TF affects.
//! - VERW, as the last instruction before every entry into a child, on CPUs whose buffers or
//!   register files can leak to it (MDS, TAA, MMIO stale data, RFDS), when VERW clears them.
//! - The RSB fill, after every exit from a child, before hv's first return.
//! - BHI: with BHI_DIS_S where the CPU has it, in the speculation controls that hv runs with,
//!   or else a clear of the branch history after every exit from a child.

use vstd::prelude::*;

#[cfg(test)]
mod tests;

verus! {

/// CPUID.(EAX=7,ECX=0):EDX's MD_CLEAR: VERW clears the CPU's buffers.
pub const MD_CLEAR: u32 = 1 << 10;

/// CPUID.(EAX=7,ECX=0):EDX's IBRS_IBPB: IA32_PRED_CMD has IBPB.
pub const IBRS_IBPB: u32 = 1 << 26;

/// CPUID.(EAX=7,ECX=0):EDX's L1D_FLUSH: IA32_FLUSH_CMD has L1D_FLUSH.
pub const L1D_FLUSH: u32 = 1 << 28;

/// CPUID.(EAX=7,ECX=0):EDX's ARCH_CAPABILITIES: IA32_ARCH_CAPABILITIES exists.
pub const ARCH_CAPABILITIES: u32 = 1 << 29;

/// CPUID.(EAX=7,ECX=2):EDX's BHI_CTRL: IA32_SPEC_CTRL has BHI_DIS_S.
pub const BHI_CTRL: u32 = 1 << 4;

/// IA32_ARCH_CAPABILITIES's RDCL_NO: L1TF doesn't affect the CPU.
pub const RDCL_NO: u64 = 1 << 0;

/// IA32_ARCH_CAPABILITIES's SKIP_L1DFL_VMENTRY: a VMM needn't flush L1D before VM entries.
pub const SKIP_L1DFL_VMENTRY: u64 = 1 << 3;

/// IA32_ARCH_CAPABILITIES's MDS_NO.
pub const MDS_NO: u64 = 1 << 5;

/// IA32_ARCH_CAPABILITIES's TAA_NO.
pub const TAA_NO: u64 = 1 << 8;

/// IA32_ARCH_CAPABILITIES's SBDR_SSDP_NO, FBSDP_NO, and PSDP_NO: MMIO stale data doesn't affect
/// the CPU when all three are set.
pub const MMIO_NO: u64 = (1 << 13) | (1 << 14) | (1 << 15);

/// IA32_ARCH_CAPABILITIES's FB_CLEAR: VERW clears the fill buffers too.
pub const FB_CLEAR: u64 = 1 << 17;

/// IA32_ARCH_CAPABILITIES's BHI_NO.
pub const BHI_NO: u64 = 1 << 20;

/// IA32_ARCH_CAPABILITIES's RFDS_NO.
pub const RFDS_NO: u64 = 1 << 27;

/// IA32_ARCH_CAPABILITIES's RFDS_CLEAR: VERW clears the register files too.
pub const RFDS_CLEAR: u64 = 1 << 28;

/// What a CPU enumerates for its mitigations: CPUID.(EAX=7,ECX=0):EDX, CPUID.(EAX=7,ECX=2):EDX,
/// and IA32_ARCH_CAPABILITIES, which reads as 0 where it doesn't exist.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Enumerated {
    pub leaf7_edx: u32,
    pub leaf7_2_edx: u32,
    pub arch_capabilities: u64,
}

/// How hv mitigates Branch History Injection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bhi {
    /// The CPU isn't affected (BHI_NO).
    None,
    /// hv runs with IA32_SPEC_CTRL.BHI_DIS_S set.
    DisableS,
    /// hv clears the branch history after every exit from a child.
    Clear,
}

/// The mitigations that a CPU applies on its partition changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mitigations {
    pub ibpb: bool,
    pub l1d_flush: bool,
    pub verw: bool,
    pub rsb_fill: bool,
    pub bhi: Bhi,
}

impl Enumerated {
    /// IA32_ARCH_CAPABILITIES as hv reads it: 0 where CPUID says it doesn't exist.
    pub open spec fn caps(self) -> u64 {
        if self.leaf7_edx & ARCH_CAPABILITIES != 0 {
            self.arch_capabilities
        } else {
            0
        }
    }

    /// The CPU's buffers or register files can leak to a guest, and VERW clears them.
    pub open spec fn verw_clears(self) -> bool {
        let caps = self.caps();
        let mmio = caps & MMIO_NO != MMIO_NO;
        let buffers = caps & MDS_NO == 0 || caps & TAA_NO == 0 || mmio;
        ||| self.leaf7_edx & MD_CLEAR != 0 && buffers
        ||| caps & FB_CLEAR != 0 && mmio
        ||| caps & RFDS_CLEAR != 0 && caps & RFDS_NO == 0
    }

    /// The mitigations for this CPU: IBPB and the L1D flush where the CPU has them and, for the
    /// flush, L1TF affects it; VERW where it clears something that can leak; the RSB fill always;
    /// and BHI_DIS_S, else a branch-history clear, unless BHI doesn't affect the CPU.
    pub fn choose(self) -> (m: Mitigations)
        ensures
            m.ibpb == (self.leaf7_edx & IBRS_IBPB != 0),
            m.l1d_flush == (self.leaf7_edx & L1D_FLUSH != 0 && self.caps() & RDCL_NO == 0
                && self.caps() & SKIP_L1DFL_VMENTRY == 0),
            m.verw == self.verw_clears(),
            m.rsb_fill,
            m.bhi == if self.caps() & BHI_NO != 0 {
                Bhi::None
            } else if self.leaf7_2_edx & BHI_CTRL != 0 {
                Bhi::DisableS
            } else {
                Bhi::Clear
            },
    {
        let caps = if self.leaf7_edx & ARCH_CAPABILITIES != 0 {
            self.arch_capabilities
        } else {
            0
        };
        let mmio = caps & MMIO_NO != MMIO_NO;
        let buffers = caps & MDS_NO == 0 || caps & TAA_NO == 0 || mmio;
        let verw = (self.leaf7_edx & MD_CLEAR != 0 && buffers) || (caps & FB_CLEAR != 0 && mmio)
            || (caps & RFDS_CLEAR != 0 && caps & RFDS_NO == 0);
        let bhi = if caps & BHI_NO != 0 {
            Bhi::None
        } else if self.leaf7_2_edx & BHI_CTRL != 0 {
            Bhi::DisableS
        } else {
            Bhi::Clear
        };
        Mitigations {
            ibpb: self.leaf7_edx & IBRS_IBPB != 0,
            l1d_flush: self.leaf7_edx & L1D_FLUSH != 0 && caps & RDCL_NO == 0 && caps
                & SKIP_L1DFL_VMENTRY == 0,
            verw,
            rsb_fill: true,
            bhi,
        }
    }
}

} // verus!
