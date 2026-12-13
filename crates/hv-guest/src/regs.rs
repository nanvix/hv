// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The processor features, guest registers, and paging controls that translation depends on.

use vstd::prelude::*;

use crate::bits::bit;

#[cfg(verus_only)]
use hv_hwspec::linear;

#[cfg(verus_keep_ghost)]
pub mod spec;

verus! {

/// The processor features that translation depends on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Features {
    /// MAXPHYADDR (CPUID.80000008H:EAX\[7:0\]), at most 52.
    pub maxphyaddr: u8,
    /// Whether a PDPTE of 4-level and 5-level paging may map a 1-GByte page
    /// (CPUID.80000001H:EDX\[26\]).
    pub page_1g: bool,
    /// Whether 32-bit paging supports PSE-36 (CPUID.01H:EDX\[17\]).
    pub pse36: bool,
    /// The processor is AMD's or Hygon's, whose 4-level and 5-level paging reserves bit 8 of a
    /// PML5E and of a PML4E (APM Vol. 2 §5.4.1), which Intel's ignores.
    pub amd: bool,
}

/// The guest registers that translation depends on, as the VMCS guest-state area holds them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Regs {
    pub cr0: u64,
    pub cr3: u64,
    pub cr4: u64,
    /// IA32_EFER.
    pub efer: u64,
    /// The PDPTE registers, which PAE paging translates through. With EPT, VM exits save them in
    /// the guest-state area while the guest uses PAE paging.
    pub pdptes: [u64; 4],
    /// PKRU.
    pub pkru: u32,
    /// IA32_PKRS.
    pub pkrs: u64,
}

/// The controls of 4-level and 5-level paging (SDM Vol. 3A §5.1.3): CR4.LA57, IA32_EFER.NXE,
/// CR0.WP, CR4.SMEP, and CR4.SMAP, with the processor's MAXPHYADDR, support for 1-GByte pages, and
/// vendor. The last four controls also determine access rights in 32-bit and PAE paging.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Controls {
    pub la57: bool,
    pub nxe: bool,
    pub wp: bool,
    pub smep: bool,
    pub smap: bool,
    pub maxphyaddr: u64,
    pub page_1g: bool,
    /// AMD's paging, which reserves bit 8 of a PML5E and of a PML4E (`Features::amd`).
    pub amd: bool,
}

impl Controls {
    /// The controls that `regs` set on a processor with `features`.
    pub fn new(features: &Features, regs: &Regs) -> (c: Controls)
        requires
            features.wf(),
        ensures
            c@ == linear::paging_mode(features@, regs@),
            c.maxphyaddr <= 52,
    {
        Controls {
            la57: bit(regs.cr4, 12),
            nxe: bit(regs.efer, 11),
            wp: bit(regs.cr0, 16),
            smep: bit(regs.cr4, 20),
            smap: bit(regs.cr4, 21),
            maxphyaddr: features.maxphyaddr as u64,
            page_1g: features.page_1g,
            amd: features.amd,
        }
    }
}

} // verus!
