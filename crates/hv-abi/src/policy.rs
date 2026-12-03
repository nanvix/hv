// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Policy calls (class 4): the CPUID that hv can virtualize, and a child's CPUID and MSR policy,
//! which setup sets and `FINALIZE_PARTITION` fixes.
//!
//! - **CPUID** is per VP, because leaves 1, 0Bh, and 1Fh carry the VP's APIC ID. hv answers a
//!   child VP's CPUID from the VP's CPUID table: the entry for the leaf and subleaf, else the
//!   leaf's entry for every subleaf, else zeros. hv then sets the bits that follow the VP's
//!   registers, as the CPU does: CPUID.01H:ECX.OSXSAVE follows CR4.OSXSAVE,
//!   CPUID.(07H,0):ECX.OSPKE follows CR4.PKE, and leaf 0Dh's XSAVE sizes for the enabled features
//!   (EBX of subleaves 0 and 1) follow XCR0 and `IA32_XSS`. The hypervisor range, leaves
//!   4000_0000h to 4FFF_FFFFh, is the VMM's, such as for the Hyper-V leaves of OpenVMM's emulator.
//! - **MSRs** are per partition: hv handles a child's accesses to the MSRs in its partition's
//!   policy, natively or through an exit to hv, and the others exit to the VMM. hv can handle
//!   [`HANDLEABLE_MSRS`], whose state it switches, and a new child's policy holds all of them.

use super::hypercall::{CallCode, PAGE_SIZE};
use super::partition::PartitionId;
use super::vp::VpIndex;

impl CallCode {
    /// [`SupportedCpuidHeader`], then `count` [`CpuidQuery`]s; the output holds one
    /// [`CpuidResult`] per query, in order: what hv can virtualize for a child at that leaf and
    /// subleaf, with the features that it supports set and the others clear. Fails with
    /// `INVALID_PARAMETER` (reserved bits, or `count` above [`SUPPORTED_CPUID_MAX`]).
    pub const GET_SUPPORTED_CPUID: Self = Self(0x0401);
    /// [`VpCpuidHeader`], then `count` [`CpuidEntry`]s. Merges the entries into the CPUID table
    /// of a VP of a child in setup, all of them or none: each replaces the table's entry with its
    /// leaf, subleaf, and flags. Fails with `INVALID_PARAMETER` (reserved bits, `count` above
    /// [`SET_CPUID_MAX`], or two entries for the same leaf, subleaf, and flags),
    /// `INVALID_PARTITION_ID` (not a child), `INVALID_PARTITION_STATE` (finalized),
    /// `INVALID_VP_INDEX`, `CPUID_FEATURE_VALIDATION_ERROR` (an entry outside the hypervisor range
    /// sets a feature that `GET_SUPPORTED_CPUID` reports clear),
    /// `CPUID_XSAVE_FEATURE_VALIDATION_ERROR` (the same for an XSAVE feature, in leaf 0Dh), or
    /// `INSUFFICIENT_MEMORY`.
    pub const SET_VP_CPUID: Self = Self(0x0402);
    /// [`MsrPolicyHeader`], then `count` [`MsrRange`]s. Replaces the MSR policy of a child in
    /// setup with the MSRs in the ranges. Fails with `INVALID_PARAMETER` (reserved bits, `count`
    /// above [`MSR_POLICY_MAX`], a range that ends before it starts, or an MSR outside
    /// [`HANDLEABLE_MSRS`]), `INVALID_PARTITION_ID` (not a child), or `INVALID_PARTITION_STATE`
    /// (finalized).
    pub const SET_MSR_POLICY: Self = Self(0x0403);
}

/// The input header of `GET_SUPPORTED_CPUID`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SupportedCpuidHeader {
    /// The number of queries.
    pub count: u32,
    /// Zero.
    pub reserved: u32,
}

/// A CPUID input: the leaf, in EAX, and the subleaf, in ECX.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CpuidQuery {
    pub leaf: u32,
    pub subleaf: u32,
}

/// A CPUID output.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CpuidResult {
    pub eax: u32,
    pub ebx: u32,
    pub ecx: u32,
    pub edx: u32,
}

/// The input header of `SET_VP_CPUID`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VpCpuidHeader {
    pub partition: PartitionId,
    pub vp: VpIndex,
    /// The number of entries.
    pub count: u32,
}

/// An entry of a VP's CPUID table, laid out as KVM's `kvm_cpuid_entry2` up to its padding.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CpuidEntry {
    pub leaf: u32,
    /// The subleaf with [`Self::SUBLEAF_SIGNIFICANT`], else zero.
    pub subleaf: u32,
    pub flags: u32,
    pub result: CpuidResult,
    /// Zero.
    pub reserved: u32,
}

impl CpuidEntry {
    /// The entry answers only its subleaf. Without it, the entry answers every subleaf of its leaf
    /// that has no entry of its own.
    pub const SUBLEAF_SIGNIFICANT: u32 = 1 << 0;
    /// The flags that must be zero.
    pub const RESERVED: u32 = !Self::SUBLEAF_SIGNIFICANT;
}

/// The input header of `SET_MSR_POLICY`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MsrPolicyHeader {
    pub partition: PartitionId,
    /// The number of ranges.
    pub count: u32,
    /// Zero.
    pub reserved: u32,
}

/// The MSRs from `first` to `last`, both included.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MsrRange {
    pub first: u32,
    pub last: u32,
}

/// The most queries of `GET_SUPPORTED_CPUID`: its results fill the output page.
pub const SUPPORTED_CPUID_MAX: u32 = (PAGE_SIZE / size_of::<CpuidResult>()) as u32;
/// The most entries of `SET_VP_CPUID`: they fill the input page.
pub const SET_CPUID_MAX: u32 =
    ((PAGE_SIZE - size_of::<VpCpuidHeader>()) / size_of::<CpuidEntry>()) as u32;
/// The most ranges of `SET_MSR_POLICY`: they fill the input page.
pub const MSR_POLICY_MAX: u32 =
    ((PAGE_SIZE - size_of::<MsrPolicyHeader>()) / size_of::<MsrRange>()) as u32;

/// The MSRs that hv can handle for a child: those whose state VM transitions or hv switch at
/// every world switch. A new child's MSR policy holds all of them, and `SET_MSR_POLICY` takes
/// only these.
pub const HANDLEABLE_MSRS: [u32; 16] = [
    0x174,       // IA32_SYSENTER_CS
    0x175,       // IA32_SYSENTER_ESP
    0x176,       // IA32_SYSENTER_EIP
    0x1d9,       // IA32_DEBUGCTL
    0x277,       // IA32_PAT
    0x48,        // IA32_SPEC_CTRL
    0xda0,       // IA32_XSS
    0xc000_0080, // IA32_EFER
    0xc000_0081, // IA32_STAR
    0xc000_0082, // IA32_LSTAR
    0xc000_0083, // IA32_CSTAR
    0xc000_0084, // IA32_FMASK
    0xc000_0100, // IA32_FS_BASE
    0xc000_0101, // IA32_GS_BASE
    0xc000_0102, // IA32_KERNEL_GS_BASE
    0xc000_0103, // IA32_TSC_AUX
];

const _: () = {
    assert!(size_of::<SupportedCpuidHeader>() == 8);
    assert!(size_of::<CpuidQuery>() == 8);
    assert!(size_of::<CpuidResult>() == 16);
    assert!(size_of::<VpCpuidHeader>() == 16);
    assert!(size_of::<CpuidEntry>() == 32);
    assert!(size_of::<MsrPolicyHeader>() == 16);
    assert!(size_of::<MsrRange>() == 8);
    assert!(SUPPORTED_CPUID_MAX == 256 && SET_CPUID_MAX == 127 && MSR_POLICY_MAX == 510);
};
