// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The commands that hv sends an AMD IOMMU through its command buffer (§2.4): COMPLETION_WAIT with
//! a store, which tells hv that the commands since the previous COMPLETION_WAIT have completed, and
//! the invalidations that keep the IOMMU's caches fresh (docs/architecture/boot.md, "AMD-Vi
//! first").

#[cfg(verus_keep_ghost)]
use hv_hwspec::amdvi::cache::AmdViInvalidation;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// A 128-bit command as the command buffer holds it: `lo` is its bytes 0 to 7, with the opcode in
/// bits 63:60, and `hi` its bytes 8 to 15 (§2.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Command {
    pub lo: u64,
    pub hi: u64,
}

/// The address that INVALIDATE_IOMMU_PAGES carries, with S and PDE set, to cover all of a domain:
/// bits 62:12 set (§2.4.3).
pub const WHOLE: u64 = 0x7fff_ffff_ffff_f000;

/// COMPLETION_WAIT with a store, and neither its interrupt nor its flush: once the commands since
/// the previous COMPLETION_WAIT have completed, the IOMMU writes `data` to the 8 bytes at `addr`
/// (§2.4.1), which must be in system memory (Table 34).
pub fn completion_wait(addr: u64, data: u64) -> (c: Command)
    requires
        addr & 7 == 0,
        addr < 0x10_0000_0000_0000,
    ensures
        spec::decode(c) == Some(spec::Cmd::Wait { addr, data }),
{
    let lo = addr | 0x1000_0000_0000_0001;
    proof {
        assert(lo >> 60u64 == 1 && lo & 0x0ff0_0000_0000_0006 == 0 && lo & 1 == 1 && lo
            & 0x000f_ffff_ffff_fff8 == addr) by (bit_vector)
            requires
                lo == addr | 0x1000_0000_0000_0001,
                addr & 7 == 0,
                addr < 0x10_0000_0000_0000,
        ;
    }
    Command { lo, hi: data }
}

/// INVALIDATE_DEVTAB_ENTRY for `device_id` (§2.4.2).
pub fn devtab(device_id: u16) -> (c: Command)
    ensures
        spec::decode(c) == Some(spec::Cmd::Inv(AmdViInvalidation::DevTab { device_id })),
{
    let id = device_id as u64;
    let lo = id | 0x2000_0000_0000_0000;
    proof {
        assert(lo >> 60u64 == 2 && lo & 0x0fff_ffff_ffff_0000 == 0 && lo & 0xffff == id)
            by (bit_vector)
            requires
                lo == id | 0x2000_0000_0000_0000,
                id < 0x1_0000,
        ;
    }
    Command { lo, hi: 0 }
}

/// INVALIDATE_IOMMU_PAGES for all of DomainID `domain`: S and PDE set, address bits 62:12 set,
/// and GN and the PASID clear (§2.4.3).
pub fn domain_pages(domain: u16) -> (c: Command)
    ensures
        spec::decode(c) == Some(
            spec::Cmd::Inv(
                AmdViInvalidation::Pages { domain: domain as u64, addr: WHOLE, s: true, pde: true },
            ),
        ),
{
    let d = domain as u64;
    let lo = (d << 32u64) | 0x3000_0000_0000_0000;
    let hi = WHOLE | 3;
    proof {
        assert(lo >> 60u64 == 3 && lo & 0x0fff_0000_ffff_ffff == 0 && (lo >> 32u64) & 0xffff == d)
            by (bit_vector)
            requires
                lo == (d << 32u64) | 0x3000_0000_0000_0000,
                d < 0x1_0000,
        ;
        assert(hi & 0xffc == 0 && hi & !0xfffu64 == 0x7fff_ffff_ffff_f000u64 && hi & 1 == 1 && hi
            & 2 == 2) by (bit_vector)
            requires
                hi == 0x7fff_ffff_ffff_f000u64 | 3,
        ;
    }
    Command { lo, hi }
}

/// INVALIDATE_IOMMU_ALL, for an IOMMU that supports it (IASup, §2.4.8).
pub fn all() -> (c: Command)
    ensures
        spec::decode(c) == Some(spec::Cmd::Inv(AmdViInvalidation::All)),
{
    proof {
        assert(0x8000_0000_0000_0000u64 >> 60u64 == 8) by (bit_vector);
    }
    Command { lo: 0x8000_0000_0000_0000, hi: 0 }
}

} // verus!
