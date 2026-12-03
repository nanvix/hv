// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Memory calls (class 1), all rep calls: deposit pages into hv's pool and withdraw them, and
//! map, unmap, protect, and query a child's guest pages.
//!
//! Pages are named by page number: a guest-physical address divided by 4 KiB. For the root, a
//! guest page number is the host frame number. Child RAM is mapped write-back, with the child's PAT
//! in effect on CPUs with self-snoop (CPUID.01H:EDX.SS): without it, a child's uncached or
//! write-combining alias of the root's write-back mapping wouldn't stay coherent, so hv ignores
//! the child's PAT there and every access is write-back. A root frame is mapped at most once, into
//! one child. Unmapping and protecting never need memory, and they return only after no CPU and no
//! IOMMU can still use a translation that they removed or narrowed.
//!
//! A large page is 2 MiB: the [`LARGE_PAGE_PAGES`] guest pages from a multiple of that count,
//! mapped to as many contiguous root frames from a multiple of it, as one mapping. With
//! [`GpaPagesHeader::LARGE_PAGE`], each rep of `MAP_GPA_PAGES`, `UNMAP_GPA_PAGES`, or
//! `PROTECT_GPA_PAGES` covers a large page, and the rep count counts large pages. hv maps,
//! protects, and unmaps a large mapping whole: a rep without the flag on a page inside one fails
//! with `INVALID_PARAMETER`, since it would split it.

use super::hypercall::{CallCode, PAGE_SIZE};
use super::partition::PartitionId;

impl CallCode {
    /// Rep: [`DepositHeader`], then one root page number per rep. Moves root frames into hv's
    /// pool, out of the root's reach. Each must be root RAM that no child shares and no VP uses as
    /// its run page. Fails with `INVALID_PARAMETER` (reserved bits), `ACCESS_DENIED` (not root
    /// RAM), `OBJECT_IN_USE` (shared, or a run page), or `INSUFFICIENT_MEMORY` (the pool is full,
    /// or removing the frame from the root's mappings needs a table split that hv's boot-time
    /// memory can't supply).
    pub const DEPOSIT_MEMORY: Self = Self(0x0101);
    /// Rep: [`WithdrawHeader`]; the output holds one root page number per rep. Returns free pool
    /// frames, of hv's choosing, to the root, and every page that it returns is zero: hv zeroes
    /// each frame that returns to its pool before it reuses the frame or the root withdraws it.
    /// Fails with `INVALID_PARAMETER` (reserved bits) or `NO_RESOURCES` (no free pool frame is
    /// left). It never needs memory: a pool frame stays out of the root's mappings through the
    /// tables that its deposit split, so returning it takes none, and hvdrv never deposits in
    /// order to withdraw.
    pub const WITHDRAW_MEMORY: Self = Self(0x0102);
    /// Rep: [`GpaPagesHeader`] with the [`Access`] rights, then one root page number per rep. Rep
    /// `i` maps the child's guest page `first + i` to the root frame of element `i`; with
    /// [`GpaPagesHeader::LARGE_PAGE`], it maps the large page from guest page `first + 512 i` to
    /// the root frames from element `i`. Fails with `INVALID_PARAMETER` (reserved bits, invalid
    /// rights, a guest page beyond the child's address width, or a large page's guest page or
    /// frame that isn't a multiple of 512), `INVALID_PARTITION_ID` (not a child), `ACCESS_DENIED`
    /// (a frame isn't root RAM), `OBJECT_IN_USE` (a guest page is mapped, or a frame is shared or
    /// a run page), or `INSUFFICIENT_MEMORY`.
    pub const MAP_GPA_PAGES: Self = Self(0x0103);
    /// Rep: [`GpaPagesHeader`] with no flags but [`GpaPagesHeader::LARGE_PAGE`], for up to
    /// [`Control::MAX_REPS`] reps. Rep `i` unmaps the child's guest page `first + i` if it's
    /// mapped, and its frame is the root's alone again; a page that isn't mapped is skipped and
    /// changes nothing, so a range with holes unmaps too. With `LARGE_PAGE`, rep `i` unmaps every
    /// page of the large page from `first + 512 i`, however they were mapped. Fails with
    /// `INVALID_PARAMETER` (reserved bits, a large page's guest page that isn't a multiple of 512,
    /// or without `LARGE_PAGE` a page inside a large mapping) or `INVALID_PARTITION_ID` (not a
    /// child).
    ///
    /// [`Control::MAX_REPS`]: super::hypercall::Control::MAX_REPS
    pub const UNMAP_GPA_PAGES: Self = Self(0x0104);
    /// Rep: [`GpaPagesHeader`] with the new [`Access`] rights, for up to [`Control::MAX_REPS`]
    /// reps. Rep `i` sets the rights of the child's guest page `first + i`; with
    /// [`GpaPagesHeader::LARGE_PAGE`], those of the whole large mapping at `first + 512 i`. Fails
    /// with `INVALID_PARAMETER` (reserved bits, invalid rights, the page isn't mapped, with
    /// `LARGE_PAGE` no large mapping starts there, or without it the page is inside a large
    /// mapping) or `INVALID_PARTITION_ID` (not a child).
    ///
    /// [`Control::MAX_REPS`]: super::hypercall::Control::MAX_REPS
    pub const PROTECT_GPA_PAGES: Self = Self(0x0105);
    /// Rep: [`GpaPagesHeader`] with no flags; the output holds one [`GpaMapping`] per rep, for the
    /// partition's guest page `first + i`. Any partition, the root included. Fails with
    /// `INVALID_PARAMETER` (reserved bits) or `INVALID_PARTITION_ID`.
    pub const QUERY_GPA_PAGES: Self = Self(0x0106);
}

/// The input header of `DEPOSIT_MEMORY`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DepositHeader {
    /// Zero: no flags are defined.
    pub flags: u64,
}

/// The input of `WITHDRAW_MEMORY`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WithdrawHeader {
    /// Zero: no flags are defined.
    pub flags: u64,
}

/// The input header of the calls on guest pages, which apply to the pages from `first` on.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GpaPagesHeader {
    pub partition: PartitionId,
    /// The first guest page number. Rep `i` covers page `first + i`, or with
    /// [`Self::LARGE_PAGE`] the 512 pages from `first + 512 i`. Every rep's pages must be below
    /// 2^52, the pages of 64-bit addresses, or the call fails with `INVALID_PARAMETER` before it
    /// runs a rep.
    pub first: u64,
    /// [`Access`] rights for `MAP_GPA_PAGES` and `PROTECT_GPA_PAGES`, and [`Self::LARGE_PAGE`]
    /// for those and `UNMAP_GPA_PAGES`; zero for `QUERY_GPA_PAGES`. Other bits must be zero.
    pub flags: u64,
}

impl GpaPagesHeader {
    /// Each rep covers a large page, as the TLFS's `HV_MAP_GPA_LARGE_PAGE`.
    pub const LARGE_PAGE: u64 = 1 << 31;
}

/// The guest pages in a large page, and the root frames that it maps to: 2 MiB.
pub const LARGE_PAGE_PAGES: u64 = 512;

/// Access rights: readable, and writable or executable as well, as `READ` plus any of the others.
/// hv doesn't map execute-only or write-only pages: VMX's EPT rejects write-only translations, and
/// execute-only ones need a processor feature that not every processor has.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Access(pub u64);

impl Access {
    pub const READ: Self = Self(1 << 0);
    pub const WRITE: Self = Self(1 << 1);
    pub const EXECUTE: Self = Self(1 << 2);
    /// The bits that must be zero.
    pub const RESERVED: u64 = !0b111;

    /// The rights are valid for a mapping.
    pub const fn is_valid(self) -> bool {
        self.0 & Self::RESERVED == 0 && self.0 & Self::READ.0 != 0
    }
}

/// An output element of `QUERY_GPA_PAGES`: zero for an unmapped page, else the root frame's
/// address (bits 63:12) and the [`Access`] rights (bits 2:0).
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GpaMapping(pub u64);

impl GpaMapping {
    pub const fn is_mapped(self) -> bool {
        self.0 != 0
    }

    pub const fn frame(self) -> u64 {
        self.0 >> 12
    }

    pub const fn access(self) -> Access {
        Access(self.0 & !Access::RESERVED)
    }
}

/// The largest rep count of `DEPOSIT_MEMORY`.
pub const DEPOSIT_MAX_REPS: u16 = per_page(size_of::<DepositHeader>());
/// The largest rep count of `WITHDRAW_MEMORY`.
pub const WITHDRAW_MAX_REPS: u16 = per_page(0);
/// The largest rep count of `MAP_GPA_PAGES`.
pub const MAP_GPA_MAX_REPS: u16 = per_page(size_of::<GpaPagesHeader>());
/// The largest rep count of `QUERY_GPA_PAGES`.
pub const QUERY_GPA_MAX_REPS: u16 = per_page(0);

/// How many 8-byte elements fit in a page after a header of `header` bytes.
const fn per_page(header: usize) -> u16 {
    ((PAGE_SIZE - header) / size_of::<u64>()) as u16
}

const _: () = {
    assert!(size_of::<DepositHeader>() == 8);
    assert!(size_of::<WithdrawHeader>() == 8);
    assert!(size_of::<GpaPagesHeader>() == 24);
    assert!(size_of::<Access>() == 8);
    assert!(size_of::<GpaMapping>() == 8);
    assert!(DEPOSIT_MAX_REPS == 511 && WITHDRAW_MAX_REPS == 512);
    assert!(MAP_GPA_MAX_REPS == 509 && QUERY_GPA_MAX_REPS == 512);
    assert!(GpaPagesHeader::LARGE_PAGE & !Access::RESERVED == 0);
    assert!(LARGE_PAGE_PAGES * PAGE_SIZE as u64 == 2 << 20);
};

#[cfg(test)]
mod tests;
