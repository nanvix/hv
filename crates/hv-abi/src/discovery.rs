// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's CPUID discovery leaves, from 4000_0000h. Only the root sees them: a child's hypervisor
//! leaves are its VMM's (`policy`). The root's CPUID keeps the hypervisor-present bit
//! (CPUID.01H:ECX bit 31) clear, so the root probes [`LEAF_VENDOR`] directly and checks
//! [`SIGNATURE`]. For the root, the leaves ignore the subleaf, the leaves after the highest one
//! ([`LEAF_VENDOR`]'s EAX) in the hypervisor range, up to 4FFF_FFFFh, read as zeros, and so do the
//! registers that a leaf doesn't describe.

use super::hypercall::CallCode;

/// EAX: the highest leaf, [`LEAF_MAX`], or [`LEAF_FAST_PATHS`] in an hv with a fast path; EBX,
/// ECX, and EDX: [`SIGNATURE`].
pub const LEAF_VENDOR: u32 = 0x4000_0000;
/// EAX: the ABI version, [`VERSION`].
pub const LEAF_VERSION: u32 = 0x4000_0001;
/// EAX: the [`Features`].
pub const LEAF_FEATURES: u32 = 0x4000_0002;
/// EAX: the partition's [`Privileges`].
pub const LEAF_PRIVILEGES: u32 = 0x4000_0003;
/// EAX: the most VPs that a partition can have, above every VP index ([`MAX_VPS`]). EBX: the
/// width of a child's guest-physical addresses, in bits ([`GUEST_WIDTH`]), which bounds the guest
/// pages that `MAP_GPA_PAGES` maps. ECX: the most partitions that hv hosts, the root's included,
/// which `hv.toml` sets at boot (from 1 to `boot::MAX_PARTITIONS`, 256 by default), or 1, the root
/// alone, where children can't run on the platform: a VMM can create at most ECX - 1 children, and
/// `CREATE_PARTITION` fails with `NO_RESOURCES` beyond that.
pub const LEAF_LIMITS: u32 = 0x4000_0004;
/// EAX and EBX: the low and high halves of the TSC's frequency, in Hz, at which a child's TSC
/// counts too (its `TSC_OFFSET` only shifts it).
pub const LEAF_TSC_FREQUENCY: u32 = 0x4000_0005;
/// EAX: the [`FastPaths`] that hv has, the Hyper-V enlightenment fast paths that a child's VMM
/// may opt into (`policy::FAST_PATHS`). Not in v0: an hv without fast paths reports
/// [`LEAF_TSC_FREQUENCY`] as its highest leaf, so this leaf reads as zeros, and an hv with one
/// reports this leaf instead.
pub const LEAF_FAST_PATHS: u32 = 0x4000_0006;
/// The highest discovery leaf of an hv without fast paths. An hv with one reports
/// [`LEAF_FAST_PATHS`] instead.
pub const LEAF_MAX: u32 = LEAF_TSC_FREQUENCY;

/// The vendor signature, "Nanvix hv" padded with NULs, in EBX, ECX, and EDX.
pub const SIGNATURE: [u32; 3] = [
    u32::from_le_bytes(*b"Nanv"),
    u32::from_le_bytes(*b"ix h"),
    u32::from_le_bytes(*b"v\0\0\0"),
];

/// The ABI version: 0 for v0. Later versions announce what they add with [`Features`].
pub const VERSION: u32 = 0;

/// The most VPs that a partition can have in v0, as [`LEAF_LIMITS`] reports it: VP indices are
/// below it. It's above every root VP index too, since the root's VPs are its CPUs, and hv runs
/// on CPUs whose x2APIC IDs are below 255. A VMM reads the leaf rather than assume this value.
pub const MAX_VPS: u32 = 256;

/// The width, in bits, of a child's guest-physical addresses in v0, as [`LEAF_LIMITS`] reports
/// it: 48, since hv maps a child's memory with 4-level EPT.
pub const GUEST_WIDTH: u32 = 48;

/// What this hv offers beyond v0's calls.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Features(pub u32);

impl Features {
    /// hv's own local APIC for children (stage B): set when hv runs stage B partitions, which
    /// `CREATE_PARTITION` makes with `CreatePartitionInput::FLAG_APIC`. Such a partition has the
    /// `APIC` state of `GET_VP_STATE` and `SET_VP_STATE`, `ASSERT_VIRTUAL_INTERRUPT`, and
    /// `DispatchOutcome::HALTED` (docs/abi.md, "Stage B").
    pub const APIC: Self = Self(1 << 0);
    /// The registers of the events that hv holds for a stage A VP, `RegisterName::HELD_EVENTS0` and
    /// `RegisterName::HELD_EVENTS1` (docs/abi.md, "Registers"). An hv without them fails every
    /// register call that names one with `UNKNOWN_REGISTER_NAME`.
    pub const HELD_EVENTS: Self = Self(1 << 1);
    /// The one-shot and periodic modes of the timer of hv's own local APIC, at the partition's
    /// `Property::APIC_FREQUENCY` (docs/abi.md, "Stage B"). An hv without them fails the property's
    /// calls with `UNKNOWN_PROPERTY`.
    pub const APIC_FREQUENCY: Self = Self(1 << 2);
    /// The register of a stage B VP's latched INIT and SIPI, `RegisterName::LATCHED_INIT_SIPI`
    /// (docs/abi.md, "Stage B"). An hv without it fails every register call that names it with
    /// `UNKNOWN_REGISTER_NAME`.
    pub const LATCHED_INIT_SIPI: Self = Self(1 << 3);
}

/// The Hyper-V enlightenment fast paths that hv has ([`LEAF_FAST_PATHS`]): bit `n` for fast path
/// `n` of `policy::FAST_PATHS`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FastPaths(pub u32);

impl FastPaths {
    /// The hypercall page: hv keeps the guest OS ID and hypercall MSRs, writes the page, and
    /// raises #UD for the VMCALLs that the TLFS doesn't allow.
    pub const HYPERCALL_PAGE: Self = Self(1 << 0);
    /// The remote TLB flush hypercalls.
    pub const REMOTE_FLUSH: Self = Self(1 << 1);
    /// The synthetic cluster IPI hypercalls, into hv's own local APICs ([`Features::APIC`]).
    pub const IPI: Self = Self(1 << 2);
    /// The VP index and the TSC's frequency: hv answers both MSRs, which the guest only reads.
    pub const VP_INDEX: Self = Self(1 << 3);
    /// Reference time: hv answers the reference counter and keeps the reference TSC page, which it
    /// writes in place. An hv has it only where the TSC runs faster than 10 MHz
    /// ([`LEAF_TSC_FREQUENCY`]), so that the page's scale fits in 64 bits.
    pub const REFERENCE_TIME: Self = Self(1 << 4);
    /// The MTRRs: hv answers a child's accesses to its MTRRs, which are the VP's registers, to
    /// IA32_MTRRCAP, and to AMD's SYSCFG.
    pub const MTRRS: Self = Self(1 << 5);
}

/// The call classes that a partition may use: bit `n` for class `n` ([`CallCode::class`]).
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Privileges(pub u32);

impl Privileges {
    /// The root's in v0: every class, 0 to 5.
    pub const ROOT: Self = Self(0b11_1111);

    /// The partition may make calls of `code`'s class. This checks the class's bit only, not
    /// that `code` names a call: an unknown code still fails with `INVALID_HYPERCALL_CODE`.
    pub const fn allows(self, code: CallCode) -> bool {
        let class = code.class() as u32;
        class < u32::BITS && self.0 & (1 << class) != 0
    }
}

const _: () = {
    assert!(size_of::<Features>() == 4);
    assert!(size_of::<FastPaths>() == 4);
    assert!(size_of::<Privileges>() == 4);
};

#[cfg(test)]
mod tests;
