// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The layout of the commands that hv sends an AMD IOMMU.

use hv_hwspec::amdvi::cache::AmdViInvalidation;
use vstd::prelude::*;

use super::*;

verus! {

/// What a command asks of the IOMMU.
pub enum Cmd {
    /// An invalidation, as `amdvi`'s cache model states its effect.
    Inv(AmdViInvalidation),
    /// COMPLETION_WAIT with a store: once the commands since the previous COMPLETION_WAIT have
    /// completed (§2.4.1), the IOMMU writes `data` to the 8 bytes at `addr`.
    Wait { addr: u64, data: u64 },
}

/// What the IOMMU does with command `c`, for the commands that hv sends (§2.4.1 to §2.4.3, §2.4.8;
/// the opcode in bits 63:60 of `c.lo`):
/// - COMPLETION_WAIT (opcode 1) with s (bit 0) set, i and f (bits 1 and 2) clear, the store
///   address in bits 51:3, and the store data in `c.hi`;
/// - INVALIDATE_DEVTAB_ENTRY (opcode 2) with the DeviceID in bits 15:0;
/// - INVALIDATE_IOMMU_PAGES (opcode 3) with the PASID (bits 19:0) and GN (bit 2 of `c.hi`) clear,
///   the DomainID in bits 47:32, and in `c.hi` the address in bits 63:12, PDE in bit 1, and S in
///   bit 0;
/// - INVALIDATE_IOMMU_ALL (opcode 8).
///
/// All their other bits are reserved and clear. The model says nothing about any other command.
pub open spec fn decode(c: Command) -> Option<Cmd> {
    let op = c.lo >> 60u64;
    if op == 1 && c.lo & 0x0ff0_0000_0000_0006 == 0 && c.lo & 1 == 1 {
        Some(Cmd::Wait { addr: c.lo & 0x000f_ffff_ffff_fff8, data: c.hi })
    } else if op == 2 && c.lo & 0x0fff_ffff_ffff_0000 == 0 && c.hi == 0 {
        Some(Cmd::Inv(AmdViInvalidation::DevTab { device_id: (c.lo & 0xffff) as u16 }))
    } else if op == 3 && c.lo & 0x0fff_0000_ffff_ffff == 0 && c.hi & 0xffc == 0 {
        Some(
            Cmd::Inv(
                AmdViInvalidation::Pages {
                    domain: (c.lo >> 32u64) & 0xffff,
                    addr: c.hi & !0xfffu64,
                    s: c.hi & 1 == 1,
                    pde: c.hi & 2 == 2,
                },
            ),
        )
    } else if c.lo == 0x8000_0000_0000_0000 && c.hi == 0 {
        Some(Cmd::Inv(AmdViInvalidation::All))
    } else {
        None
    }
}

} // verus!
