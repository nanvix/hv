// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Translation and event calls (class 3): translate a guest-virtual address as a VP's access
//! would, and make an interrupt or an NMI pending for a VP, or, in a stage B partition, for the
//! VPs that an APIC destination names.
//!
//! hv injects a VP's pending events at its entries, one per entry: an NMI first, then the fixed
//! interrupt with the highest vector, each once the VP can take it, and it opens the interrupt or
//! NMI window when the VP can't yet. A pending event survives exits until hv injects it. In a
//! stage A partition, a fixed interrupt also waits while the VP's CR8 is at or above its class, its
//! vector's high 4 bits. In a stage B partition, the VP's fixed interrupts are its local APIC's,
//! which hv keeps (docs/abi.md, "Stage B").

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
    /// the VP is running, the event waits for its next entry. In a stage B partition, a fixed
    /// interrupt goes into the VP's local APIC, edge-triggered, which drops it while
    /// software-disabled, and hv kicks a running VP, so that its next entry comes at once. Fails
    /// with `INVALID_PARAMETER` (reserved bits, an unknown type, a fixed vector below 16 or above
    /// 255, or an NMI with a vector), `INVALID_PARTITION_ID` (not a child), or `INVALID_VP_INDEX`.
    pub const ASSERT_INTERRUPT: Self = Self(0x0302);
    /// [`AssertVirtualInterruptInput`] to a [`WakeSet`](super::vp::WakeSet), in a stage B
    /// partition: the interrupt that an IOAPIC route or an MSI delivers, as TLFS
    /// `HvCallAssertVirtualInterrupt` takes it. hv matches the destination against each VP's
    /// local APIC in that APIC's own mode, as an IPI's destination names a local APIC, but never
    /// against a globally disabled APIC, and a destination wider than the mode's field names no
    /// VP in that mode. Every VP that it names takes a fixed interrupt or an NMI, but a
    /// lowest-priority interrupt goes to one of them: the lowest-index one whose APIC is
    /// software-enabled, else the lowest-index one. A pulse of the LINT0 or LINT1 pin goes instead
    /// to each VP whose APIC ID is the destination, whatever its APIC's mode. A level-triggered
    /// interrupt sets its vector's TMR bit. hv kicks the receivers that run, and the output names
    /// those that were halted and took the interrupt, which hvdrv wakes, but never one that waits
    /// for a SIPI, which nothing that the call delivers starts. A destination that names no VP
    /// drops the interrupt, and the call still succeeds. Fails with `INVALID_PARAMETER` (reserved
    /// bits, an unknown type, a fixed or lowest-priority vector below 16 or above 255, a logical
    /// LINT0 or LINT1, or a VTL other than 0), `INVALID_PARTITION_ID` (not a child), or
    /// `FEATURE_UNAVAILABLE` (a stage A partition).
    pub const ASSERT_VIRTUAL_INTERRUPT: Self = Self(0x0303);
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

/// An event's type, with the TLFS's `HV_INTERRUPT_TYPE` values. `ASSERT_INTERRUPT` takes
/// [`Self::FIXED`] and [`Self::NMI`]; `ASSERT_VIRTUAL_INTERRUPT` takes the others too.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InterruptType(pub u32);

impl InterruptType {
    pub const FIXED: Self = Self(0);
    pub const LOWEST_PRIORITY: Self = Self(1);
    pub const NMI: Self = Self(4);
    /// A pulse of the LINT0 pin, which the APIC's LVT entry for the pin turns into an event, or,
    /// with the APIC globally disabled, the VP's INTR input, which the VMM's PIC serves.
    pub const LOCAL_INT0: Self = Self(8);
    /// A pulse of the LINT1 pin, as [`Self::LOCAL_INT0`], but with the APIC globally disabled,
    /// the VP's NMI input.
    pub const LOCAL_INT1: Self = Self(9);
}

/// TLFS `HV_INPUT_ASSERT_VIRTUAL_INTERRUPT`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssertVirtualInterruptInput {
    pub partition: PartitionId,
    pub control: InterruptControl,
    /// An APIC ID, or, with [`InterruptControl::LOGICAL_DESTINATION`], a logical destination,
    /// which hv matches against each VP's local APIC in that APIC's own mode; for a pulse of
    /// LINT0 or LINT1, the APIC ID of the VPs whose pin it signals, whatever their APICs' modes.
    pub destination: u64,
    /// A fixed or lowest-priority interrupt's vector, 16 to 255; the other types ignore it.
    pub vector: u32,
    /// Zero: the VTL.
    pub vtl: u8,
    /// Zero.
    pub reserved: [u8; 3],
}

/// TLFS `HV_INTERRUPT_CONTROL`: the interrupt's [`InterruptType`] in bits 31:0, then its trigger
/// mode and its destination mode.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InterruptControl(pub u64);

impl InterruptControl {
    /// The interrupt's [`InterruptType`].
    pub const TYPE: u64 = 0xffff_ffff;
    /// Level-triggered; edge-triggered when clear.
    pub const LEVEL_TRIGGERED: u64 = 1 << 32;
    /// A logical destination; physical when clear.
    pub const LOGICAL_DESTINATION: u64 = 1 << 33;
    /// The bits that must be zero.
    pub const RESERVED: u64 = !0x3_ffff_ffff;
}

const _: () = {
    assert!(size_of::<TranslateGvaInput>() == 32);
    assert!(size_of::<TranslateFlags>() == 8);
    assert!(size_of::<TranslateGvaOutput>() == 16);
    assert!(size_of::<TranslateResult>() == 4);
    assert!(size_of::<AssertInterruptInput>() == 24);
    assert!(size_of::<InterruptType>() == 4);
    assert!(size_of::<AssertVirtualInterruptInput>() == 32);
    assert!(core::mem::offset_of!(AssertVirtualInterruptInput, vector) == 24);
    assert!(core::mem::offset_of!(AssertVirtualInterruptInput, vtl) == 28);
    assert!(size_of::<InterruptControl>() == 8);
};
