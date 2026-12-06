// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Access to an AMD IOMMU's registers: [`Mmio`] on hardware, and a simulated IOMMU in host tests.
//! hv maps the first [`MAPPED`] bytes of each IOMMU's register window, which hold every register
//! that it accesses (`regs`).

use vstd::prelude::*;

use super::regs::MAPPED;

pub(crate) mod sealed;

verus! {

/// Access to the 64-bit registers of an AMD IOMMU, by byte offset (§3.4).
///
/// The trait is sealed: only [`Mmio`] and the simulated IOMMU of host tests implement it, since
/// the trusted wrappers of `unit::Regs` assume that a bus reaches an IOMMU's registers.
pub trait Bus: sealed::Sealed {
    fn read64(&self, offset: usize) -> u64;

    fn write64(&self, offset: usize, value: u64);
}

/// The registers of an IOMMU through memory-mapped I/O.
pub struct Mmio {
    base: usize,
}

/// Its constructor and its offset check, which Verus skips, as it does the accesses below
/// (docs/TRUSTED.md).
#[verifier::external]
impl Mmio {
    /// # Safety
    ///
    /// `base` is the virtual address of an IOMMU's register window, mapped uncached at least for
    /// its first [`MAPPED`] bytes, and nothing else accesses the IOMMU's registers.
    pub const unsafe fn new(base: usize) -> Self {
        Mmio { base }
    }

    /// The address of the 64-bit register at `offset`.
    ///
    /// # Panics
    ///
    /// Unless the register is 8-byte aligned and lies in the first [`MAPPED`] bytes, the ones
    /// that `new`'s caller mapped.
    fn register(&self, offset: usize) -> usize {
        assert!(
            offset.is_multiple_of(8) && offset <= MAPPED as usize - 8,
            "no AMD IOMMU register at {offset:#x}"
        );
        self.base + offset
    }
}

impl sealed::Sealed for Mmio {

}

/// Volatile accesses to the IOMMU's registers, which Verus can't model (docs/TRUSTED.md).
#[verifier::external]
impl Bus for Mmio {
    fn read64(&self, offset: usize) -> u64 {
        // SAFETY: `register` checked that the register is aligned and lies in the bytes that
        // `new`'s caller mapped uncached for the IOMMU.
        unsafe { core::ptr::read_volatile(self.register(offset) as *const u64) }
    }

    fn write64(&self, offset: usize, value: u64) {
        // SAFETY: as for `read64`; register writes change only the IOMMU's state.
        unsafe { core::ptr::write_volatile(self.register(offset) as *mut u64, value) }
    }
}

} // verus!
