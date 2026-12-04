// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Translation and event calls (class 3): translate a guest-virtual address as a VP's access
//! would, and make an interrupt or an NMI pending for a VP.
//!
//! hv injects a VP's pending events at its entries, one per entry: an NMI first, then the fixed
//! interrupt with the highest vector, each once the VP can take it, and it opens the interrupt or
//! NMI window when the VP can't yet. A pending event survives exits until hv injects it.

use super::hypercall::CallCode;
use super::partition::PartitionId;
use super::vp::VpIndex;

impl CallCode {
    /// [`TranslateGvaInput`] to [`TranslateGvaOutput`]. Walks an idle VP's guest page tables for
    /// a guest-virtual page, as an access with the [`TranslateFlags`] would in the VP's state,
    /// with the register page's dirty fields in place of hv's copy, as the calls that read
    /// registers see them. The walk only reads: it doesn't set accessed or dirty bits. A walk
    /// that fails isn't a failed call: its [`TranslateResult`] says why. Fails with
    /// `INVALID_PARAMETER` (reserved bits, or a reserved dirty bit in the register page),
    /// `INVALID_PARTITION_ID` (not a child), `INVALID_VP_INDEX`, or `INVALID_VP_STATE` (running).
    pub const TRANSLATE_GVA: Self = Self(0x0301);
    /// [`AssertInterruptInput`]. Makes an NMI or a fixed interrupt pending for a VP of a child,
    /// whatever the VP's state; asserting an event that is already pending changes nothing. If
    /// the VP is running, the event waits for its next entry. Fails with `INVALID_PARAMETER`
    /// (reserved bits, an unknown type, a fixed vector below 16 or above 255, or an NMI with a
    /// vector), `INVALID_PARTITION_ID` (not a child), or `INVALID_VP_INDEX`.
    pub const ASSERT_INTERRUPT: Self = Self(0x0302);
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TranslateGvaInput {
    pub partition: PartitionId,
    pub vp: VpIndex,
    /// Zero.
    pub reserved: u32,
    pub flags: TranslateFlags,
    /// The guest-virtual page number: the address divided by 4 KiB.
    pub gva_page: u64,
}

/// The checks of a translation, as TLFS `HV_TRANSLATE_GVA_CONTROL_FLAGS`. With none, the walk
/// only needs the pages to be present.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TranslateFlags(pub u64);

impl TranslateFlags {
    /// A data read.
    pub const VALIDATE_READ: Self = Self(1 << 0);
    /// A data write.
    pub const VALIDATE_WRITE: Self = Self(1 << 1);
    /// An instruction fetch.
    pub const VALIDATE_EXECUTE: Self = Self(1 << 2);
    /// No checks of the access mode: user and supervisor pages alike, with SMEP and SMAP off.
    pub const PRIVILEGE_EXEMPT: Self = Self(1 << 3);
    /// The bits that must be zero. They include bit 4, the TLFS's flag that sets the accessed and
    /// dirty bits as the access would: hv's walk only reads, so v0 doesn't take it.
    pub const RESERVED: u64 = !0b1111;
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TranslateGvaOutput {
    pub result: TranslateResult,
    /// Zero.
    pub reserved: u32,
    /// The guest-physical page number, on success: mapped RAM or not, such as MMIO.
    pub gpa_page: u64,
}

/// How a translation ended, as TLFS `HV_TRANSLATE_GVA_RESULT_CODE`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TranslateResult(pub u32);

impl TranslateResult {
    pub const SUCCESS: Self = Self(0);
    /// A paging-structure entry isn't present.
    pub const PAGE_NOT_PRESENT: Self = Self(1);
    /// The access mode or the rights deny the access.
    pub const PRIVILEGE_VIOLATION: Self = Self(2);
    /// A paging-structure entry sets reserved bits.
    pub const INVALID_PAGE_TABLE_FLAGS: Self = Self(3);
    /// A paging structure is at a guest page that the child's memory doesn't map.
    pub const GPA_UNMAPPED: Self = Self(4);
    /// A paging structure is at a guest page that isn't readable.
    pub const GPA_NO_READ_ACCESS: Self = Self(5);
    /// An entry whose bits the walk sets is at a guest page that isn't writable.
    pub const GPA_NO_WRITE_ACCESS: Self = Self(6);
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssertInterruptInput {
    pub partition: PartitionId,
    pub vp: VpIndex,
    pub kind: InterruptType,
    /// A fixed interrupt's vector, 16 to 255; zero for an NMI.
    pub vector: u32,
    /// Zero.
    pub reserved: u32,
}

/// An event's type, with the TLFS's `HV_INTERRUPT_TYPE` values.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InterruptType(pub u32);

impl InterruptType {
    pub const FIXED: Self = Self(0);
    pub const NMI: Self = Self(4);
}

const _: () = {
    assert!(size_of::<TranslateGvaInput>() == 32);
    assert!(size_of::<TranslateFlags>() == 8);
    assert!(size_of::<TranslateGvaOutput>() == 16);
    assert!(size_of::<TranslateResult>() == 4);
    assert!(size_of::<AssertInterruptInput>() == 24);
    assert!(size_of::<InterruptType>() == 4);
};
