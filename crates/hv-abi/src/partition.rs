// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Partition calls (class 0): create and delete child partitions, read and write their
//! properties, and finalize them.
//!
//! A child starts in setup, in which its VMM sets its properties, its CPUID and MSR policy, its
//! memory, and its VPs. [`CallCode::FINALIZE_PARTITION`] ends setup: from then on the child's VPs
//! can run, its properties and policy are fixed, and no VP can be created; teardown still deletes
//! its VPs.

use super::hypercall::CallCode;

impl CallCode {
    /// Creates a child, in setup: [`CreatePartitionInput`] to [`CreatePartitionOutput`].
    /// Fails with `INVALID_PARAMETER` (reserved bits, or [`CreatePartitionInput::FLAG_APIC`]
    /// from an hv whose discovery leaf `LEAF_FEATURES` doesn't report `Features::APIC`),
    /// `NO_RESOURCES` (hv already hosts its most partitions, the root's included, which the
    /// discovery leaf `LEAF_LIMITS` reports, until a `DELETE_PARTITION` frees one: depositing
    /// doesn't help), or `INSUFFICIENT_MEMORY`.
    pub const CREATE_PARTITION: Self = Self(0x0001);
    /// Fast: `RDX` holds a child's [`PartitionId`]. Deletes a child that has no mapped guest pages
    /// and no VPs, and returns its metadata to hv's pool; so the call's work is bounded. Fails with
    /// `INVALID_PARTITION_ID` (not a child) or `OBJECT_IN_USE` (the child still has mapped guest
    /// pages or VPs). hvdrv tears a child down with `UNMAP_GPA_PAGES` over its memory, `DELETE_VP`
    /// for each VP, then `DELETE_PARTITION`, and then withdraws the pool frames that the child's
    /// metadata freed.
    pub const DELETE_PARTITION: Self = Self(0x0002);
    /// Reads a property of any partition, the root included: [`GetPropertyInput`] to
    /// [`PropertyOutput`]. Fails with `INVALID_PARAMETER` (reserved bits), `INVALID_PARTITION_ID`,
    /// or `UNKNOWN_PROPERTY`.
    pub const GET_PARTITION_PROPERTY: Self = Self(0x0003);
    /// Writes a property of a child in setup: [`SetPropertyInput`]. Fails with
    /// `INVALID_PARAMETER` (reserved bits), `INVALID_PARTITION_ID` (not a child),
    /// `INVALID_PARTITION_STATE` (finalized), `UNKNOWN_PROPERTY`, or `PROPERTY_VALUE_OUT_OF_RANGE`,
    /// and for [`Property::APIC_FREQUENCY`] also with `FEATURE_UNAVAILABLE` (a stage A partition)
    /// or `OBJECT_IN_USE` (the child has a VP).
    pub const SET_PARTITION_PROPERTY: Self = Self(0x0004);
    /// Fast: `RDX` holds a child's [`PartitionId`]. Ends the child's setup. Fails with
    /// `INVALID_PARTITION_ID` (not a child) or `INVALID_PARTITION_STATE` (already finalized). With
    /// fast paths (not in v0), it also fails with `INVALID_PARAMETER` if the child's hypercall
    /// policy isn't empty but its MSR policy lacks the hypercall page's MSRs
    /// (`policy::FAST_PATHS`), and so it does in a stage B partition two of whose VPs have the
    /// same `INITIAL_APIC_ID`.
    pub const FINALIZE_PARTITION: Self = Self(0x0005);
}

/// A partition: [`Self::ROOT`], or a child that `CREATE_PARTITION` returned. A child's ID isn't
/// reused while hv still holds translations tagged with it.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PartitionId(pub u64);

impl PartitionId {
    pub const ROOT: Self = Self(0);
}

/// A partition property. A child's properties start at their defaults.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Property(pub u32);

impl Property {
    /// The TSC offset: the child's TSC reads as the host's plus this value, modulo 2^64. The
    /// default is 0. The root's is always 0, and only a child's can be written: with
    /// `SET_PARTITION_PROPERTY` in setup, or at any time by writing any of its VPs' `TSC`
    /// register, which sets the one offset that all its VPs share, as in Hyper-V.
    pub const TSC_OFFSET: Self = Self(0x0001);
    /// The frequency, in Hz, of the clock on which the APIC timers of a stage B child's VPs count
    /// in their one-shot and periodic modes: the TLFS's `HvPartitionPropertyApicFrequency`. The
    /// default is 0. Only a stage B child's can be written, with `SET_PARTITION_PROPERTY` before
    /// the child's first `CREATE_VP`, and only below the TSC's frequency. With 0, their clock
    /// stands still. An hv has it if its discovery leaf `LEAF_FEATURES` reports
    /// `Features::APIC_FREQUENCY`.
    pub const APIC_FREQUENCY: Self = Self(0x0003_0004);
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CreatePartitionInput {
    /// [`Self::FLAG_APIC`], or zero; [`Self::FLAGS_RESERVED`] must be zero.
    pub flags: u64,
}

impl CreatePartitionInput {
    /// Stage B: hv's verified local APIC keeps the child's VPs' APICs, for the child's lifetime
    /// (docs/abi.md, "Stage B"). Without it the child runs stage A, whose APICs are its VMM's.
    /// Only an hv whose discovery reports `Features::APIC` takes it.
    pub const FLAG_APIC: u64 = 1 << 0;
    /// The flags that must be zero.
    pub const FLAGS_RESERVED: u64 = !Self::FLAG_APIC;
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CreatePartitionOutput {
    /// The new child.
    pub partition: PartitionId,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GetPropertyInput {
    pub partition: PartitionId,
    pub property: Property,
    /// Zero.
    pub reserved: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SetPropertyInput {
    pub partition: PartitionId,
    pub property: Property,
    /// Zero.
    pub reserved: u32,
    pub value: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PropertyOutput {
    pub value: u64,
}

const _: () = {
    assert!(size_of::<PartitionId>() == 8);
    assert!(size_of::<Property>() == 4);
    assert!(size_of::<CreatePartitionInput>() == 8);
    assert!(size_of::<CreatePartitionOutput>() == 8);
    assert!(size_of::<GetPropertyInput>() == 16);
    assert!(size_of::<SetPropertyInput>() == 24);
    assert!(size_of::<PropertyOutput>() == 8);
};
