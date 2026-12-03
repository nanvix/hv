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
//!   follow XCR0 and `IA32_XSS`: EBX of subleaf 0, and EBX of subleaf 1 if its EAX reports XSAVEC
//!   or XSAVES, as KVM does. The hypervisor range, leaves 4000_0000h to 4FFF_FFFFh, is the VMM's,
//!   such as for the Hyper-V leaves of OpenVMM's emulator.
//!   Elsewhere, an entry may set only the features that `GET_SUPPORTED_CPUID` reports: the bits
//!   that [`feature_bits`] names, leaf 0Dh's XSAVE components, and leaf 8000_0008h's address
//!   widths, which it may narrow but not widen. Its other bits are the VMM's: the vendor, the
//!   signature, the topology and APIC IDs, the caches, and the brand. A new VP's table is empty,
//!   so it reports no features, and hv checks register values against it: a VMM sets a VP's
//!   CPUID before its registers.
//! - **MSRs** are per partition: hv handles a child's accesses to the MSRs in its partition's
//!   policy, natively or through an exit to hv, and the others exit to the VMM. hv can handle
//!   [`HANDLEABLE_MSRS`]: those whose state it switches, and `IA32_PRED_CMD`, which it emulates. A
//!   new child's policy holds all of them.

use super::hypercall::{CallCode, PAGE_SIZE};
use super::partition::PartitionId;
use super::vp::VpIndex;

impl CallCode {
    /// [`SupportedCpuidHeader`], then `count` [`CpuidQuery`]s; the output holds one
    /// [`CpuidResult`] per query, in order: what hv can virtualize for a child at that leaf and
    /// subleaf. That's the CPU's features among those that hv offers ([`child_features`]); leaf
    /// 0Dh's XSAVE layout for [`XSAVE_COMPONENTS`], with the CPU's largest XSAVE area in subleaf
    /// 0's ECX; and leaf 8000_0008h's address widths. Every other field is zero, for the VMM to
    /// set: the vendor, the signature, the topology, the caches, and leaf 7's highest subleaf.
    /// Fails with `INVALID_PARAMETER` (reserved bits, or `count` above [`SUPPORTED_CPUID_MAX`]).
    pub const GET_SUPPORTED_CPUID: Self = Self(0x0401);
    /// [`VpCpuidHeader`], then `count` [`CpuidEntry`]s. Merges the entries into the CPUID table
    /// of a VP of a child in setup, all of them or none: each replaces the table's entry with its
    /// leaf, subleaf, and flags. If that changes the XSAVE components that the table enables, the
    /// VP's XCR0 and XSAVE state, but XMM0 to XMM15, return to their reset values. Fails with
    /// `INVALID_PARAMETER` (reserved bits, `count` above [`SET_CPUID_MAX`], or two entries for
    /// the same leaf, subleaf, and flags), `INVALID_PARTITION_ID` (not a child),
    /// `INVALID_PARTITION_STATE` (finalized), `INVALID_VP_INDEX`, `CPUID_FEATURE_VALIDATION_ERROR`
    /// (an entry outside the hypervisor range sets a feature bit, as [`feature_bits`] names them,
    /// that `GET_SUPPORTED_CPUID` reports clear, widens leaf 8000_0008h's address widths, or
    /// doesn't name its subleaf in leaf 7), `CPUID_XSAVE_FEATURE_VALIDATION_ERROR` (the same for
    /// leaf 0Dh, whose rules [`XSAVE_COMPONENTS`] gives), or `INSUFFICIENT_MEMORY`.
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
/// every world switch, and `IA32_PRED_CMD`, a command MSR that hv emulates. A child's write of 1
/// to `IA32_PRED_CMD` runs IBPB, and a write of 0 does nothing. Any other value, and every read,
/// raise #GP, as do all its accesses on a CPU without IBPB. A new child's MSR policy holds all of
/// them, and `SET_MSR_POLICY` takes only these. The list only grows, at its end.
pub const HANDLEABLE_MSRS: [u32; 17] = [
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
    0x49,        // IA32_PRED_CMD
];

/// Leaf 1's feature bits, by register (EAX, EBX, ECX, EDX): ECX's and EDX's, but OSXSAVE (ECX
/// bit 27), which follows CR4, and the hypervisor bit (ECX bit 31), which the VMM sets for its
/// children. EAX and EBX hold the signature, the brand index, the CLFLUSH line size, and the
/// topology.
pub const LEAF_1_FEATURES: [u32; 4] = [0, 0, !(1 << 27 | 1 << 31), u32::MAX];

/// Leaf 7's feature bits in subleaf 0: EBX's, ECX's, and EDX's, but OSPKE (ECX bit 4), which
/// follows CR4. EAX holds the highest subleaf.
pub const LEAF_7_0_FEATURES: [u32; 4] = [0, u32::MAX, !(1 << 4), u32::MAX];

/// Leaf 7's feature bits in its other subleaves: every bit.
pub const LEAF_7_N_FEATURES: [u32; 4] = [u32::MAX; 4];

/// Leaf 8000_0001h's feature bits: ECX's and EDX's.
pub const LEAF_8000_0001_FEATURES: [u32; 4] = [0, 0, u32::MAX, u32::MAX];

/// Leaf 8000_0007h's feature bits: EDX's, such as the invariant TSC.
pub const LEAF_8000_0007_FEATURES: [u32; 4] = [0, 0, 0, u32::MAX];

/// Leaf 8000_0008h's feature bits: EBX's. EAX's physical and linear address widths, in bits 7:0
/// and 15:8, aren't features, but an entry can't widen them beyond what `GET_SUPPORTED_CPUID`
/// reports.
pub const LEAF_8000_0008_FEATURES: [u32; 4] = [0, u32::MAX, 0, 0];

/// The XSAVE components that a child may enable, by bit: x87, SSE, AVX, the AVX-512 opmask,
/// ZMM_Hi256, and Hi16_ZMM, and PKRU, all of them user components. An entry for leaf 0Dh names
/// its subleaf. Subleaf 0's EAX enables only these components, among those that
/// `GET_SUPPORTED_CPUID` reports, and its EDX none. Subleaf 1 reports only the XSAVE
/// instructions that `GET_SUPPORTED_CPUID` reports, without XFD, and no supervisor component
/// (ECX and EDX zero). The subleaf of each of these components is the CPU's, as
/// `GET_SUPPORTED_CPUID` reports it, and every other subleaf is zeros.
pub const XSAVE_COMPONENTS: u64 = 0x2e7;

/// The feature bits of CPUID leaf `leaf` and subleaf `subleaf`, by register (EAX, EBX, ECX, EDX).
/// `SET_VP_CPUID` refuses an entry that sets one that `GET_SUPPORTED_CPUID` reports clear for the
/// entry's subleaf, or for subleaf 0 if the entry answers every subleaf, which an entry for leaf 7
/// can't. The leaves that the constants above don't list have none, leaf 0Dh included, which
/// [`XSAVE_COMPONENTS`] covers.
pub const fn feature_bits(leaf: u32, subleaf: u32) -> [u32; 4] {
    match leaf {
        0x1 => LEAF_1_FEATURES,
        0x7 if subleaf == 0 => LEAF_7_0_FEATURES,
        0x7 => LEAF_7_N_FEATURES,
        0x8000_0001 => LEAF_8000_0001_FEATURES,
        0x8000_0007 => LEAF_8000_0007_FEATURES,
        0x8000_0008 => LEAF_8000_0008_FEATURES,
        _ => [0; 4],
    }
}

/// Leaf 1's features that hv offers a child, by register: the instruction-set extensions, PCID,
/// x2APIC and the APIC, MTRRs, PAT, and machine checks, but not the debug store, MONITOR and
/// MWAIT, VMX, SMX, the power and thermal controls, the performance capabilities, direct cache
/// access, or the TSC deadline.
pub const LEAF_1_OFFERED: [u32; 4] = [0, 0, 0x76fa_3203, 0x1f8b_fbff];

/// Leaf 7's features that hv offers a child in subleaf 0: the instruction-set extensions,
/// FSGSBASE, SMEP, SMAP, UMIP, PKU, RDPID, and the speculation controls of `IA32_SPEC_CTRL`
/// (STIBP and SSBD), but not SGX, MPX, RDT, Processor Trace, WAITPKG, CET, Key Locker, PKS, user
/// interrupts, ENQCMD, PCONFIG, architectural LBRs, AMX, the hybrid flag, or the MSRs that only
/// the VMM could answer (`IA32_TSC_ADJUST`, `IA32_ARCH_CAPABILITIES`, `IA32_CORE_CAPABILITIES`,
/// and `IA32_FLUSH_CMD`). Not yet LA57, until hv's checks before entry take 57-bit addresses, or
/// IBRS and IBPB (EDX bit 26), until hv handles a child's `IA32_PRED_CMD`.
pub const LEAF_7_0_OFFERED: [u32; 4] = [0, 0xfdbf_2ff9, 0x1a40_5f4f, 0x8881_4d1c];

/// Leaf 7's features that hv offers a child in subleaf 1: the instruction-set extensions, LASS,
/// and LAM, but not FRED, LKGS, AMX, HRESET, or the immediate and list forms of RDMSR and WRMSR.
pub const LEAF_7_1_OFFERED: [u32; 4] = [0x0480_1cf0, 0, 0, 0x4430];

/// Leaf 7's features that hv offers a child in subleaf 2: the speculation controls of
/// `IA32_SPEC_CTRL`.
pub const LEAF_7_2_OFFERED: [u32; 4] = [0, 0, 0, 0x3f];

/// Leaf 8000_0001h's features that hv offers a child: LAHF, LZCNT, PREFETCHW, SYSCALL, NX,
/// 1-GByte pages, RDTSCP, and long mode.
pub const LEAF_8000_0001_OFFERED: [u32; 4] = [0, 0, 0x121, 0x2c10_0800];

/// Leaf 8000_0007h's features that hv offers a child: the invariant TSC.
pub const LEAF_8000_0007_OFFERED: [u32; 4] = [0, 0, 0, 0x100];

/// Leaf 8000_0008h's features that hv offers a child: WBNOINVD.
pub const LEAF_8000_0008_OFFERED: [u32; 4] = [0, 0x200, 0, 0];

/// The features of CPUID leaf `leaf` and subleaf `subleaf` that hv offers a child, by register:
/// an allowlist among [`feature_bits`], since a feature stays hidden until hv supports its state.
/// `GET_SUPPORTED_CPUID` reports the CPU's features among these, and no others. A later hv may
/// offer more, so a VMM asks `GET_SUPPORTED_CPUID` rather than rely on this list.
pub const fn child_features(leaf: u32, subleaf: u32) -> [u32; 4] {
    match (leaf, subleaf) {
        (0x1, _) => LEAF_1_OFFERED,
        (0x7, 0) => LEAF_7_0_OFFERED,
        (0x7, 1) => LEAF_7_1_OFFERED,
        (0x7, 2) => LEAF_7_2_OFFERED,
        (0x8000_0001, _) => LEAF_8000_0001_OFFERED,
        (0x8000_0007, _) => LEAF_8000_0007_OFFERED,
        (0x8000_0008, _) => LEAF_8000_0008_OFFERED,
        _ => [0; 4],
    }
}

// Every feature that hv offers a child is a feature bit of its leaf and subleaf.
const _: () = {
    let offered: [(u32, u32); 7] = [
        (0x1, 0),
        (0x7, 0),
        (0x7, 1),
        (0x7, 2),
        (0x8000_0001, 0),
        (0x8000_0007, 0),
        (0x8000_0008, 0),
    ];
    let mut i = 0;
    while i < offered.len() {
        let (leaf, subleaf) = offered[i];
        let mut word = 0;
        while word < 4 {
            assert!(child_features(leaf, subleaf)[word] & !feature_bits(leaf, subleaf)[word] == 0);
            word += 1;
        }
        i += 1;
    }
};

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
