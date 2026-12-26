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
//!   widths, which it may narrow but not widen. A stage B partition's entries may also set the
//!   features of hv's own local APIC ([`LEAF_1_APIC`]). An entry's other bits are the VMM's: the
//!   vendor, the signature, the topology and APIC IDs, the caches, and the brand. A new VP's table
//!   is empty, so it reports no features, and hv checks register values against it: a VMM sets a
//!   VP's CPUID before its registers.
//! - **MSRs** are per partition: hv handles a child's accesses to the MSRs in its partition's
//!   policy, natively or through an exit to hv, and the others exit to the VMM, but for the
//!   accesses that a child makes natively in v0. hv can handle [`HANDLEABLE_MSRS`]: those whose
//!   state it switches, and `IA32_PRED_CMD`, which it emulates, and the MSRs of the fast paths
//!   that it has (below). A new child's policy holds all of them but the fast paths' MSRs, v0's
//!   handleable MSRs. In v0, every child runs with the same MSR filter, so a
//!   child always reaches some of them natively, whatever its policy: the SYSENTER and SYSCALL
//!   MSRs, `IA32_PAT`, `IA32_SPEC_CTRL`, `IA32_EFER`, the FS, GS, and kernel GS bases,
//!   `IA32_TSC_AUX`, and `IA32_DEBUGCTL`'s reads. The policy decides for the accesses that exit:
//!   `IA32_XSS`'s, `IA32_PRED_CMD`'s, and `IA32_DEBUGCTL`'s writes, of which hv accepts LBR and
//!   BTF and ignores both, so the register reads back 0, and raises #GP for any other bit.
//! - **Hypercalls** are per partition too, with hv's Hyper-V enlightenment fast paths, which a
//!   child's VMM opts into during setup ([`FAST_PATHS`]; an addition to v0, docs/abi.md,
//!   "Enlightenment fast paths"). hv then handles a child's TLFS hypercalls in its partition's
//!   hypercall policy, and the fast paths' MSRs in its MSR policy, and the VMM gets the
//!   others. A new child's policies hold none of them.

use super::discovery::FastPaths;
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
    /// that `GET_SUPPORTED_CPUID` reports clear, but for [`LEAF_1_APIC`]'s in a stage B partition,
    /// widens leaf 8000_0008h's address widths, or doesn't name its subleaf in leaf 7),
    /// `CPUID_XSAVE_FEATURE_VALIDATION_ERROR` (the same for leaf 0Dh, whose rules
    /// [`XSAVE_COMPONENTS`] gives, or a table, once the entries are merged into it, that reports
    /// protection keys, CPUID.(07H,0):ECX.PKU, without XSAVE's PKRU component, which hv's world
    /// switch then wouldn't save), or `INSUFFICIENT_MEMORY`.
    pub const SET_VP_CPUID: Self = Self(0x0402);
    /// [`MsrPolicyHeader`], then `count` [`MsrRange`]s. Replaces the MSR policy of a child in
    /// setup with the MSRs in the ranges. In v0, the policy decides only for the accesses that
    /// exit, since a child makes some natively, whatever its policy (the module's doc). Fails with
    /// `INVALID_PARAMETER` (reserved bits, `count` above [`MSR_POLICY_MAX`], a range that ends
    /// before it starts, or an MSR outside [`HANDLEABLE_MSRS`]), `INVALID_PARTITION_ID` (not a
    /// child), or `INVALID_PARTITION_STATE` (finalized). It also fails with `INVALID_PARAMETER` for
    /// part of a fast path's MSRs, or for those of a fast path that discovery doesn't report or
    /// whose needs the partition doesn't meet ([`FastPath`]).
    pub const SET_MSR_POLICY: Self = Self(0x0403);
    /// [`HypercallPolicyHeader`], then `count` [`TlfsCallCode`]s. Replaces the hypercall policy of
    /// a child in setup with the codes: the TLFS hypercalls that hv handles for the child rather
    /// than forward to its VMM ([`FAST_PATHS`]). A new child's is empty, and `FINALIZE_PARTITION`
    /// fixes it. Fails with `INVALID_PARAMETER` (reserved bits, `count` above
    /// [`HYPERCALL_POLICY_MAX`], a code of no fast path that discovery reports, part of a fast
    /// path's codes, or a fast path whose needs the partition doesn't meet),
    /// `INVALID_PARTITION_ID` (not a child), or `INVALID_PARTITION_STATE` (finalized). An addition
    /// to v0: while hv has no fast path with hypercalls, it takes only an empty list, and an hv
    /// from before the call fails it with `INVALID_HYPERCALL_CODE`, as any unknown call.
    pub const SET_HYPERCALL_POLICY: Self = Self(0x0404);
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

/// The input header of `SET_HYPERCALL_POLICY`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HypercallPolicyHeader {
    pub partition: PartitionId,
    /// The number of codes.
    pub count: u32,
    /// Zero.
    pub reserved: u32,
}

/// A TLFS hypercall's call code, which a child's VMCALL carries in its control word. The TLFS's
/// codes and hv's own [`CallCode`]s may share numbers: a child's VMCALL is always a TLFS
/// hypercall, and only the root makes hv's calls (docs/abi.md, "Calling convention").
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TlfsCallCode(pub u16);

impl TlfsCallCode {
    /// `HvCallFlushVirtualAddressSpace`.
    pub const FLUSH_VIRTUAL_ADDRESS_SPACE: Self = Self(0x0002);
    /// `HvCallFlushVirtualAddressList`.
    pub const FLUSH_VIRTUAL_ADDRESS_LIST: Self = Self(0x0003);
    /// `HvCallSendSyntheticClusterIpi`.
    pub const SEND_SYNTHETIC_CLUSTER_IPI: Self = Self(0x000b);
    /// `HvCallFlushVirtualAddressSpaceEx`.
    pub const FLUSH_VIRTUAL_ADDRESS_SPACE_EX: Self = Self(0x0013);
    /// `HvCallFlushVirtualAddressListEx`.
    pub const FLUSH_VIRTUAL_ADDRESS_LIST_EX: Self = Self(0x0014);
    /// `HvCallSendSyntheticClusterIpiEx`.
    pub const SEND_SYNTHETIC_CLUSTER_IPI_EX: Self = Self(0x0015);
}

/// The most queries of `GET_SUPPORTED_CPUID`: its results fill the output page.
pub const SUPPORTED_CPUID_MAX: u32 = (PAGE_SIZE / size_of::<CpuidResult>()) as u32;
/// The most entries of `SET_VP_CPUID`: they fill the input page.
pub const SET_CPUID_MAX: u32 =
    ((PAGE_SIZE - size_of::<VpCpuidHeader>()) / size_of::<CpuidEntry>()) as u32;
/// The most ranges of `SET_MSR_POLICY`: they fill the input page.
pub const MSR_POLICY_MAX: u32 =
    ((PAGE_SIZE - size_of::<MsrPolicyHeader>()) / size_of::<MsrRange>()) as u32;
/// The most codes of `SET_HYPERCALL_POLICY`: they fill the input page.
pub const HYPERCALL_POLICY_MAX: u32 =
    ((PAGE_SIZE - size_of::<HypercallPolicyHeader>()) / size_of::<TlfsCallCode>()) as u32;

/// The MSRs that hv can handle for a child: those whose state VM transitions or hv switch at
/// every world switch, and `IA32_PRED_CMD`, a command MSR that hv emulates. A child's write of 1
/// to `IA32_PRED_CMD` runs IBPB, and a write of 0 does nothing. Any other value, and every read,
/// raise #GP, as do all its accesses on a CPU without IBPB. A new child's MSR policy holds all of
/// them but the fast paths' MSRs, v0's first 17, and `SET_MSR_POLICY` takes only these. The list
/// only grows, at its end, with the MSRs of the fast paths that hv has among the additions.
pub const HANDLEABLE_MSRS: [u32; 53] = [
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
    0x4000_0000, // HV_X64_MSR_GUEST_OS_ID, the hypercall page's (fast path 0)
    0x4000_0001, // HV_X64_MSR_HYPERCALL, the hypercall page's (fast path 0)
    0x4000_0002, // HV_X64_MSR_VP_INDEX, the VP index's (fast path 3)
    0x4000_0022, // HV_X64_MSR_TSC_FREQUENCY, the VP index's (fast path 3)
    0x4000_0020, // HV_X64_MSR_TIME_REF_COUNT, reference time's (fast path 4)
    0x4000_0021, // HV_X64_MSR_REFERENCE_TSC, reference time's (fast path 4)
    0xfe,        // IA32_MTRRCAP, the MTRRs' (fast path 5)
    0x200,       // IA32_MTRR_PHYSBASE0 (fast path 5)
    0x201,       // IA32_MTRR_PHYSMASK0 (fast path 5)
    0x202,       // IA32_MTRR_PHYSBASE1 (fast path 5)
    0x203,       // IA32_MTRR_PHYSMASK1 (fast path 5)
    0x204,       // IA32_MTRR_PHYSBASE2 (fast path 5)
    0x205,       // IA32_MTRR_PHYSMASK2 (fast path 5)
    0x206,       // IA32_MTRR_PHYSBASE3 (fast path 5)
    0x207,       // IA32_MTRR_PHYSMASK3 (fast path 5)
    0x208,       // IA32_MTRR_PHYSBASE4 (fast path 5)
    0x209,       // IA32_MTRR_PHYSMASK4 (fast path 5)
    0x20a,       // IA32_MTRR_PHYSBASE5 (fast path 5)
    0x20b,       // IA32_MTRR_PHYSMASK5 (fast path 5)
    0x20c,       // IA32_MTRR_PHYSBASE6 (fast path 5)
    0x20d,       // IA32_MTRR_PHYSMASK6 (fast path 5)
    0x20e,       // IA32_MTRR_PHYSBASE7 (fast path 5)
    0x20f,       // IA32_MTRR_PHYSMASK7 (fast path 5)
    0x250,       // IA32_MTRR_FIX64K_00000 (fast path 5)
    0x258,       // IA32_MTRR_FIX16K_80000 (fast path 5)
    0x259,       // IA32_MTRR_FIX16K_A0000 (fast path 5)
    0x268,       // IA32_MTRR_FIX4K_C0000 (fast path 5)
    0x269,       // IA32_MTRR_FIX4K_C8000 (fast path 5)
    0x26a,       // IA32_MTRR_FIX4K_D0000 (fast path 5)
    0x26b,       // IA32_MTRR_FIX4K_D8000 (fast path 5)
    0x26c,       // IA32_MTRR_FIX4K_E0000 (fast path 5)
    0x26d,       // IA32_MTRR_FIX4K_E8000 (fast path 5)
    0x26e,       // IA32_MTRR_FIX4K_F0000 (fast path 5)
    0x26f,       // IA32_MTRR_FIX4K_F8000 (fast path 5)
    0x2ff,       // IA32_MTRR_DEF_TYPE (fast path 5)
    0xc001_0010, // SYSCFG, AMD's (fast path 5)
];

/// The hypervisor range of MSRs, where the Hyper-V interface's synthetic MSRs are. A new child's
/// MSR policy holds none of them, so a VMM gets their accesses unless it opts into a fast path.
pub const HYPERVISOR_MSRS: MsrRange = MsrRange {
    first: 0x4000_0000,
    last: 0x4fff_ffff,
};

/// `HV_X64_MSR_GUEST_OS_ID`: the guest's identity, a plain value that it sets before it enables
/// its hypercall page.
pub const MSR_GUEST_OS_ID: u32 = 0x4000_0000;
/// `HV_X64_MSR_HYPERCALL`: the hypercall page's guest page, and whether it's enabled, as a
/// [`HypercallMsr`].
pub const MSR_HYPERCALL: u32 = 0x4000_0001;

/// `HV_X64_MSR_VP_INDEX`: the VP's index, which the guest only reads.
pub const MSR_VP_INDEX: u32 = 0x4000_0002;
/// `HV_X64_MSR_TIME_REF_COUNT`: the partition's reference time, in 100 ns units, which the guest
/// only reads (docs/abi.md, "Enlightenment fast paths").
pub const MSR_TIME_REF_COUNT: u32 = 0x4000_0020;
/// `HV_X64_MSR_REFERENCE_TSC`: the reference TSC page's guest page, and whether it's enabled, as
/// a [`ReferenceTscMsr`].
pub const MSR_REFERENCE_TSC: u32 = 0x4000_0021;
/// `HV_X64_MSR_TSC_FREQUENCY`: the TSC's frequency in Hz, which discovery reports too
/// (`discovery::LEAF_TSC_FREQUENCY`), and which the guest only reads.
pub const MSR_TSC_FREQUENCY: u32 = 0x4000_0022;

/// Fast path 5's MSRs: IA32_MTRRCAP; the MTRRs that hv keeps for each VP, the registers of their
/// TLFS names (docs/abi.md, "Registers"): the 8 variable ranges' bases and masks, the 11 fixed
/// ranges, and IA32_MTRR_DEF_TYPE; and AMD's SYSCFG. None of them is among v0's handleable MSRs.
pub const MTRR_MSRS: [u32; 30] = [
    0xfe,        // IA32_MTRRCAP
    0x200,       // IA32_MTRR_PHYSBASE0
    0x201,       // IA32_MTRR_PHYSMASK0
    0x202,       // IA32_MTRR_PHYSBASE1
    0x203,       // IA32_MTRR_PHYSMASK1
    0x204,       // IA32_MTRR_PHYSBASE2
    0x205,       // IA32_MTRR_PHYSMASK2
    0x206,       // IA32_MTRR_PHYSBASE3
    0x207,       // IA32_MTRR_PHYSMASK3
    0x208,       // IA32_MTRR_PHYSBASE4
    0x209,       // IA32_MTRR_PHYSMASK4
    0x20a,       // IA32_MTRR_PHYSBASE5
    0x20b,       // IA32_MTRR_PHYSMASK5
    0x20c,       // IA32_MTRR_PHYSBASE6
    0x20d,       // IA32_MTRR_PHYSMASK6
    0x20e,       // IA32_MTRR_PHYSBASE7
    0x20f,       // IA32_MTRR_PHYSMASK7
    0x250,       // IA32_MTRR_FIX64K_00000
    0x258,       // IA32_MTRR_FIX16K_80000
    0x259,       // IA32_MTRR_FIX16K_A0000
    0x268,       // IA32_MTRR_FIX4K_C0000
    0x269,       // IA32_MTRR_FIX4K_C8000
    0x26a,       // IA32_MTRR_FIX4K_D0000
    0x26b,       // IA32_MTRR_FIX4K_D8000
    0x26c,       // IA32_MTRR_FIX4K_E0000
    0x26d,       // IA32_MTRR_FIX4K_E8000
    0x26e,       // IA32_MTRR_FIX4K_F0000
    0x26f,       // IA32_MTRR_FIX4K_F8000
    0x2ff,       // IA32_MTRR_DEF_TYPE
    0xc001_0010, // SYSCFG, AMD's (APM Vol. 2, §3.2.1)
];

/// A value of `HV_X64_MSR_HYPERCALL`: TLFS `HV_X64_MSR_HYPERCALL_CONTENTS`. A write that sets a
/// [`Self::RESERVED`] bit, or any write while [`Self::LOCKED`] is set, raises #GP. A write that
/// enables the page, or moves it, writes the page into the frame that the child maps at its guest
/// page, and raises #GP without a change if the child maps none there that it can write.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HypercallMsr(pub u64);

impl HypercallMsr {
    /// The page is enabled.
    pub const ENABLE: u64 = 1 << 0;
    /// The guest's writes to the MSR raise #GP while it's set.
    pub const LOCKED: u64 = 1 << 1;
    /// The bits that must be zero.
    pub const RESERVED: u64 = 0xffc;
    /// The page's guest page number is the value shifted right by this.
    pub const PAGE_SHIFT: u32 = 12;
}

/// A value of `HV_X64_MSR_REFERENCE_TSC`: TLFS `HV_REFERENCE_TSC_MSR`. A write that sets a
/// [`Self::RESERVED`] bit raises #GP. A write that enables the page, or moves it, writes the page
/// (`tlfs::ReferenceTscPage`) into the frame that the child maps at its guest page, and raises #GP
/// without a change if the child maps none there that it can write. It has no lock bit.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReferenceTscMsr(pub u64);

impl ReferenceTscMsr {
    /// The page is enabled.
    pub const ENABLE: u64 = 1 << 0;
    /// The bits that must be zero.
    pub const RESERVED: u64 = 0xffe;
    /// The page's guest page number is the value shifted right by this.
    pub const PAGE_SHIFT: u32 = 12;
}

/// A Hyper-V enlightenment fast path: TLFS hypercalls and MSRs that hv handles for a child, all of
/// them or none, once its VMM puts them into the partition's hypercall and MSR policies during
/// setup. A policy that names a fast path whose needs the partition doesn't meet fails, and so
/// does `FINALIZE_PARTITION` with a hypercall policy that isn't empty while the MSR policy lacks
/// the hypercall page's MSRs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FastPath {
    /// Its bit in the discovery leaf's EAX ([`super::discovery::LEAF_FAST_PATHS`]).
    pub bit: FastPaths,
    /// The TLFS hypercalls that hv handles.
    pub hypercalls: &'static [TlfsCallCode],
    /// The MSRs that hv handles, which a new child's MSR policy doesn't hold: synthetic MSRs, or
    /// MSRs that v0 doesn't let a policy hold.
    pub msrs: &'static [u32],
    /// The fast paths that the partition needs too.
    pub needs: FastPaths,
    /// Whether the partition needs hv's own local APICs (stage B,
    /// [`super::discovery::Features::APIC`]).
    pub needs_apic: bool,
}

/// hv's Hyper-V enlightenment fast paths, fast path `n` at index `n` (docs/abi.md, "Enlightenment
/// fast paths"). Discovery reports the ones that hv has. The list only grows, at its end.
pub const FAST_PATHS: [FastPath; 6] = [
    // hv writes the hypercall page in place when the guest enables it, and raises #UD for a
    // VMCALL outside protected mode, above CPL 0, or while the page is disabled.
    FastPath {
        bit: FastPaths::HYPERCALL_PAGE,
        hypercalls: &[],
        msrs: &[MSR_GUEST_OS_ID, MSR_HYPERCALL],
        needs: FastPaths(0),
        needs_apic: false,
    },
    // When a flush returns, none of its targets uses a translation that it cached before the call.
    FastPath {
        bit: FastPaths::REMOTE_FLUSH,
        hypercalls: &[
            TlfsCallCode::FLUSH_VIRTUAL_ADDRESS_SPACE,
            TlfsCallCode::FLUSH_VIRTUAL_ADDRESS_LIST,
            TlfsCallCode::FLUSH_VIRTUAL_ADDRESS_SPACE_EX,
            TlfsCallCode::FLUSH_VIRTUAL_ADDRESS_LIST_EX,
        ],
        msrs: &[],
        needs: FastPaths::HYPERCALL_PAGE,
        needs_apic: false,
    },
    // Each target's local APIC accepts the vector, from 16 to 255, as from an x2APIC ICR write in
    // physical destination mode.
    FastPath {
        bit: FastPaths::IPI,
        hypercalls: &[
            TlfsCallCode::SEND_SYNTHETIC_CLUSTER_IPI,
            TlfsCallCode::SEND_SYNTHETIC_CLUSTER_IPI_EX,
        ],
        msrs: &[],
        needs: FastPaths::HYPERCALL_PAGE,
        needs_apic: true,
    },
    // A read gives the VP's index, or the TSC's frequency, and a write raises #GP.
    FastPath {
        bit: FastPaths::VP_INDEX,
        hypercalls: &[],
        msrs: &[MSR_VP_INDEX, MSR_TSC_FREQUENCY],
        needs: FastPaths(0),
        needs_apic: false,
    },
    // The counter reads the reference time, which the page that hv writes has the guest compute
    // too: the guest's TSC in 100 ns units.
    FastPath {
        bit: FastPaths::REFERENCE_TIME,
        hypercalls: &[],
        msrs: &[MSR_TIME_REF_COUNT, MSR_REFERENCE_TSC],
        needs: FastPaths(0),
        needs_apic: false,
    },
    // An MTRR reads the VP's register, and a write sets it to a value that `SET_VP_REGISTERS`
    // takes, or raises #GP. IA32_MTRRCAP reads 508h, and SYSCFG reads 0 on CPUs that have it; a
    // write to either raises #GP, and so does any access to SYSCFG on other CPUs.
    FastPath {
        bit: FastPaths::MTRRS,
        hypercalls: &[],
        msrs: &MTRR_MSRS,
        needs: FastPaths(0),
        needs_apic: false,
    },
];

/// How many of [`HANDLEABLE_MSRS`] v0 has, the list's first ones: those that a new child's MSR
/// policy holds.
const V0_HANDLEABLE: usize = 17;

/// Whether `msr` is one of a fast path's MSRs.
const fn fast_path_msr(msr: u32) -> bool {
    let mut n = 0;
    while n < FAST_PATHS.len() {
        let mut i = 0;
        while i < FAST_PATHS[n].msrs.len() {
            if FAST_PATHS[n].msrs[i] == msr {
                return true;
            }
            i += 1;
        }
        n += 1;
    }
    false
}

// Fast path `n` has bit `n`, and needs only fast paths before it. A new child's MSR policy, v0's
// handleable MSRs, holds no fast path's MSR, and every handleable MSR after v0's is a fast path's.
const _: () = {
    let mut n = 0;
    while n < FAST_PATHS.len() {
        let path = FAST_PATHS[n];
        assert!(path.bit.0 == 1 << n);
        assert!(path.needs.0 & !(path.bit.0 - 1) == 0);
        n += 1;
    }
    let mut k = 0;
    while k < HANDLEABLE_MSRS.len() {
        assert!(fast_path_msr(HANDLEABLE_MSRS[k]) == (k >= V0_HANDLEABLE));
        k += 1;
    }
};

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
/// can't, but for [`LEAF_1_APIC`]'s in a stage B partition. The leaves that the constants above
/// don't list have none, leaf 0Dh included, which [`XSAVE_COMPONENTS`] covers.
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
/// access, or the TSC deadline, which only hv's own local APIC has ([`LEAF_1_APIC`]).
pub const LEAF_1_OFFERED: [u32; 4] = [0, 0, 0x76fa_3203, 0x1f8b_fbff];

/// Leaf 1's features of hv's own local APIC for children (stage B,
/// [`Features::APIC`](super::discovery::Features::APIC)), by register: its timer's TSC-deadline
/// mode (ECX bit 24). `GET_SUPPORTED_CPUID` never reports them, since they aren't the CPU's, but
/// `SET_VP_CPUID` takes them in a stage B partition's entries, on every host, AMD hosts that lack
/// them included, and refuses them in a stage A partition's, whose VMM keeps the VPs' APICs
/// (docs/abi.md, "Stage B").
pub const LEAF_1_APIC: [u32; 4] = [0, 0, 1 << 24, 0];

/// Leaf 7's features that hv offers a child in subleaf 0: the instruction-set extensions,
/// FSGSBASE, SMEP, SMAP, UMIP, PKU, LA57, RDPID, the speculation controls of `IA32_SPEC_CTRL`
/// (IBRS, STIBP, and SSBD), and IBPB, which hv runs for a child's `IA32_PRED_CMD`, but not SGX,
/// MPX, RDT, Processor Trace, WAITPKG, CET, Key Locker, PKS, user interrupts, ENQCMD, PCONFIG,
/// architectural LBRs, AMX, the hybrid flag, or the MSRs that only the VMM could answer
/// (`IA32_TSC_ADJUST`, `IA32_ARCH_CAPABILITIES`, `IA32_CORE_CAPABILITIES`, and `IA32_FLUSH_CMD`).
pub const LEAF_7_0_OFFERED: [u32; 4] = [0, 0xfdbf_2ff9, 0x1a41_5f4f, 0x8c81_4d1c];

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

/// Leaf 8000_0008h's features that hv offers a child, in EBX: WBNOINVD; AMD's controls of
/// `IA32_SPEC_CTRL` (IBRS, STIBP, SSBD, and PSFD), with the hints of IBRS's and STIBP's always-on
/// modes, of IBRS's preference, and of its same-mode protection; IBPB, which hv runs for a child's
/// `IA32_PRED_CMD`, and that IBPB also drops the return predictions (IBPB_RET); and that
/// speculative store bypass and Branch Type Confusion don't affect the CPU (SSB_NO, BTC_NO), as
/// leaf 7 offers Intel's. Not VIRT_SSBD, INVLPGB and TLBSYNC, RDPRU, IRPERF, PPIN, or the rest.
pub const LEAF_8000_0008_OFFERED: [u32; 4] = [0, 0x750f_d200, 0, 0];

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

// The features of hv's own local APIC are feature bits of leaf 1 that hv doesn't offer otherwise:
// `GET_SUPPORTED_CPUID` never reports them.
const _: () = {
    let mut word = 0;
    while word < 4 {
        assert!(LEAF_1_APIC[word] & !LEAF_1_FEATURES[word] == 0);
        assert!(LEAF_1_APIC[word] & LEAF_1_OFFERED[word] == 0);
        word += 1;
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
    assert!(size_of::<HypercallPolicyHeader>() == 16);
    assert!(size_of::<TlfsCallCode>() == 2);
    assert!(size_of::<HypercallMsr>() == 8);
    assert!(SUPPORTED_CPUID_MAX == 256 && SET_CPUID_MAX == 127 && MSR_POLICY_MAX == 510);
    assert!(HYPERCALL_POLICY_MAX == 2040);
};
