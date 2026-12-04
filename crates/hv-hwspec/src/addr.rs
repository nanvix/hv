// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vocabulary of the translation models: addresses, frames, page sizes, and access
//! permissions.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A physical address: the address that accesses memory after all translation (SDM Vol. 3A
/// §5.1.4).
pub type PhysAddr = u64;

/// A guest-physical address: the input to EPT (SDM Vol. 3C §31.3.1).
pub type GuestPhysAddr = u64;

/// A linear address: the input to paging (SDM Vol. 3A §5.1).
pub type LinearAddr = u64;

/// The address in a DMA request: the input to DMA remapping (VT-d §3.2).
pub type DmaAddr = u64;

/// The number of a 4-KByte physical frame: its physical address shifted right by 12.
pub type FrameNumber = u64;

/// The number of a 4-KByte guest-physical frame: its guest-physical address shifted right by 12.
pub type GuestFrameNumber = u64;

/// Memory as table walks read it: the 64-bit value at each 8-byte-aligned physical address.
/// Every physical address reads as some value, so the function is total.
pub type PhysMem = spec_fn(PhysAddr) -> u64;

/// The architectural limit on MAXPHYADDR, the physical-address width; it also limits
/// guest-physical addresses (SDM Vol. 3A §5.1.4, Vol. 3C §31.3.2).
pub spec const MAX_PHYS_ADDR_WIDTH: u64 = 52;

/// The size of a frame and of the smallest page, 4 KBytes.
pub spec const PAGE_SIZE: u64 = 0x1000;

/// A page size of paging, EPT, and VT-d second-stage translation. 4-MByte pages occur only with
/// 32-bit paging (SDM Vol. 3A §5.3).
pub enum PageSize {
    Size4K,
    Size2M,
    Size4M,
    Size1G,
}

impl PageSize {
    /// The size of the pages that entries at `level` map: level 1 is a page table, level 2 a
    /// page directory, and level 3 a page-directory-pointer table.
    pub open spec fn from_level(level: nat) -> PageSize
        recommends
            1 <= level <= 3,
    {
        if level == 1 {
            PageSize::Size4K
        } else if level == 2 {
            PageSize::Size2M
        } else {
            PageSize::Size1G
        }
    }

    /// The binary logarithm of the page size.
    pub open spec fn shift(self) -> u64 {
        match self {
            PageSize::Size4K => 12,
            PageSize::Size2M => 21,
            PageSize::Size4M => 22,
            PageSize::Size1G => 30,
        }
    }

    /// The page size in bytes.
    pub open spec fn bytes(self) -> u64 {
        1u64 << self.shift()
    }

    /// The offset of `addr` within its page: the bits below the page size.
    pub open spec fn offset(self, addr: u64) -> u64 {
        addr & mask((self.shift() - 1) as u64, 0)
    }
}

/// The number of the frame that contains `addr`.
pub open spec fn frame_number(addr: PhysAddr) -> FrameNumber {
    addr >> 12
}

/// The address of frame `frame`.
pub open spec fn frame_addr(frame: FrameNumber) -> PhysAddr {
    frame << 12
}

/// The kind of a memory access.
pub enum AccessKind {
    Read,
    Write,
    /// An instruction fetch.
    Execute,
}

/// The accesses that a translation permits.
pub struct Perms {
    pub read: bool,
    pub write: bool,
    pub execute: bool,
}

impl Perms {
    /// Permissions that restrict nothing: the identity of `and`.
    pub open spec fn all() -> Perms {
        Perms { read: true, write: true, execute: true }
    }

    /// The accesses that both `self` and `other` permit. A hierarchical translation permits an
    /// access only if every entry that it uses permits it.
    pub open spec fn and(self, other: Perms) -> Perms {
        Perms {
            read: self.read && other.read,
            write: self.write && other.write,
            execute: self.execute && other.execute,
        }
    }

    /// Whether `other` permits every access that `self` permits.
    pub open spec fn within(self, other: Perms) -> bool {
        (self.read ==> other.read) && (self.write ==> other.write) && (self.execute
            ==> other.execute)
    }

    /// Whether an access of `kind` is permitted.
    pub open spec fn allows(self, kind: AccessKind) -> bool {
        match kind {
            AccessKind::Read => self.read,
            AccessKind::Write => self.write,
            AccessKind::Execute => self.execute,
        }
    }
}

} // verus!
