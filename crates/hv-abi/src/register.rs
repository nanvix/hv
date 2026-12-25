// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VP registers: their names, with the TLFS numbering (`HV_REGISTER_NAME`), and the TLFS formats of
//! their values, so that OpenVMM's register conversions apply unchanged.
//!
//! A value is 128 bits, little-endian, and zero-extended from the register's width. A segment
//! register's value is a [`SegmentRegister`], a table register's a [`TableRegister`], and the
//! event registers' are described with their names.

/// A register name. Only the names below are valid; others fail with `UNKNOWN_REGISTER_NAME`.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RegisterName(pub u32);

impl RegisterName {
    /// TLFS `HV_X64_INTERNAL_ACTIVITY_REGISTER`: bit 0, waiting for a SIPI; bit 1, halted; bit
    /// 2, idle. In v0 the VMM keeps these states itself (it doesn't dispatch such a VP), so the
    /// register reads as zero and takes only zero. Writing it makes a VP that a triple fault shut
    /// down active again, as a reset does. In a stage B partition, hv keeps the first two states,
    /// so the register takes 0, bit 0, or bit 1, and a write clears an INIT or a SIPI that the VP
    /// latched.
    pub const INTERNAL_ACTIVITY_STATE: Self = Self(0x0000_0004);
    /// The [`PendingInterruption`] that hv delivers at the VP's next entry, such as one whose
    /// delivery an exit interrupted. Its type can be any of the TLFS's, 0 to 6: an exit can
    /// interrupt the delivery of a software interrupt or exception (types 4 to 6), so the VMM
    /// must accept those too, which `virt_mshv`'s conversion doesn't.
    pub const PENDING_INTERRUPTION: Self = Self(0x0001_0002);
    /// The [`InterruptState`].
    pub const INTERRUPT_STATE: Self = Self(0x0001_0003);
    /// A [`PendingException`] that hv delivers at the VP's next entry, as an emulator raises it:
    /// an exception with its error code, if it has one (none in real mode), and with a #PF's
    /// parameter in CR2 or a #DB's debug conditions in DR6 (B0 to B3, BLD, BD, BS, BT, and RTM,
    /// active high); hv ignores a #DB parameter's other bits. It then reads as not pending, and
    /// [`Self::PENDING_INTERRUPTION`] holds it until its delivery completes. `DISPATCH_VP` fails
    /// with `INVALID_REGISTER_VALUE` if both it and [`Self::PENDING_INTERRUPTION`] are pending.
    /// `SET_VP_REGISTERS` accepts the pair, but an exit never leaves both pending. It takes a
    /// parameter only for #DB and #PF: any other exception's must be zero, or the call fails with
    /// `INVALID_REGISTER_VALUE`.
    pub const PENDING_EVENT0: Self = Self(0x0001_0004);
    /// The second half of a TLFS pending event, which an emulator writes along with
    /// [`Self::PENDING_EVENT0`]. An exception's event fits in the first half, so in v0 this
    /// register reads as zero and takes only zero.
    pub const PENDING_EVENT1: Self = Self(0x0001_0005);
    /// The [`PendingDebugException`]s that the VP's next entry delivers: those that an interrupt
    /// shadow or a halt held back when it exited, such as a single step over `MOV SS`. hv sets the
    /// single-step bit itself when it completes an instruction for a VP whose RFLAGS.TF is set, as
    /// the processor would, and no other write changes the register implicitly. With an interrupt
    /// shadow, VM entry on Intel needs the single-step bit set exactly when RFLAGS.TF is (and the
    /// guest's IA32_DEBUGCTL.BTF clear), so `DISPATCH_VP` fails with `INVALID_REGISTER_VALUE`
    /// otherwise. On AMD, with an interrupt shadow, it fails so if the register holds a single step,
    /// or a breakpoint that DR7 enables. A VMM that saves and restores a VP's registers saves and
    /// restores this one too. It resets to zero, and INIT clears it.
    pub const PENDING_DEBUG_EXCEPTION: Self = Self(0x0001_0007);

    pub const RAX: Self = Self(0x0002_0000);
    pub const RCX: Self = Self(0x0002_0001);
    pub const RDX: Self = Self(0x0002_0002);
    pub const RBX: Self = Self(0x0002_0003);
    pub const RSP: Self = Self(0x0002_0004);
    pub const RBP: Self = Self(0x0002_0005);
    pub const RSI: Self = Self(0x0002_0006);
    pub const RDI: Self = Self(0x0002_0007);
    pub const R8: Self = Self(0x0002_0008);
    pub const R9: Self = Self(0x0002_0009);
    pub const R10: Self = Self(0x0002_000a);
    pub const R11: Self = Self(0x0002_000b);
    pub const R12: Self = Self(0x0002_000c);
    pub const R13: Self = Self(0x0002_000d);
    pub const R14: Self = Self(0x0002_000e);
    pub const R15: Self = Self(0x0002_000f);
    pub const RIP: Self = Self(0x0002_0010);
    pub const RFLAGS: Self = Self(0x0002_0011);

    /// `XMM0 + n` for XMM register `n`, up to 15, so that an emulator reaches all of them. The
    /// register page holds XMM0 to XMM5 too, and the XSAVE state all 16.
    pub const XMM0: Self = Self(0x0003_0000);

    pub const CR0: Self = Self(0x0004_0000);
    pub const CR2: Self = Self(0x0004_0001);
    pub const CR3: Self = Self(0x0004_0002);
    pub const CR4: Self = Self(0x0004_0003);
    /// In a stage B partition, the local APIC's task-priority class: a write sets the TPR to the
    /// value shifted left by 4, and a read gives the TPR's bits 7:4, whether the APIC is enabled
    /// or not.
    pub const CR8: Self = Self(0x0004_0004);
    /// XCR0.
    pub const XFEM: Self = Self(0x0004_0005);

    pub const DR0: Self = Self(0x0005_0000);
    pub const DR1: Self = Self(0x0005_0001);
    pub const DR2: Self = Self(0x0005_0002);
    pub const DR3: Self = Self(0x0005_0003);
    pub const DR6: Self = Self(0x0005_0004);
    pub const DR7: Self = Self(0x0005_0005);

    pub const ES: Self = Self(0x0006_0000);
    pub const CS: Self = Self(0x0006_0001);
    pub const SS: Self = Self(0x0006_0002);
    pub const DS: Self = Self(0x0006_0003);
    pub const FS: Self = Self(0x0006_0004);
    pub const GS: Self = Self(0x0006_0005);
    pub const LDTR: Self = Self(0x0006_0006);
    pub const TR: Self = Self(0x0006_0007);
    pub const IDTR: Self = Self(0x0007_0000);
    pub const GDTR: Self = Self(0x0007_0001);

    /// The VP's TSC, as the child reads it: the host's TSC plus the partition's `TSC_OFFSET`.
    /// Writing it sets that offset, which every VP of the partition shares, as in Hyper-V, so
    /// that this VP's TSC reads as the value written; the VMM reads the new offset with
    /// `GET_PARTITION_PROPERTY`.
    pub const TSC: Self = Self(0x0008_0000);
    pub const EFER: Self = Self(0x0008_0001);
    pub const KERNEL_GS_BASE: Self = Self(0x0008_0002);
    /// Stage B only: `IA32_APIC_BASE`, which a stage A partition fails with
    /// `UNKNOWN_REGISTER_NAME`. A value that the guest's `WRMSR` would refuse fails with
    /// `INVALID_REGISTER_VALUE`, and a change of mode changes the local APIC's registers as that
    /// `WRMSR` would. A new VP's is FEE0_0800h, with the BSP flag for VP 0. The calls that set it
    /// take it before the `APIC` state, [`Self::TSC_DEADLINE`], and [`Self::CR8`], which depend on
    /// it (docs/abi.md, "Stage B").
    pub const APIC_BASE: Self = Self(0x0008_0003);
    pub const PAT: Self = Self(0x0008_0004);
    pub const SYSENTER_CS: Self = Self(0x0008_0005);
    pub const SYSENTER_EIP: Self = Self(0x0008_0006);
    pub const SYSENTER_ESP: Self = Self(0x0008_0007);
    pub const STAR: Self = Self(0x0008_0008);
    pub const LSTAR: Self = Self(0x0008_0009);
    pub const CSTAR: Self = Self(0x0008_000a);
    pub const SFMASK: Self = Self(0x0008_000b);
    /// Stage B only, as [`Self::APIC_BASE`]: the VP's x2APIC ID, whose low 8 bits are its xAPIC
    /// ID; the VP's index by default. A set fails with `INVALID_PARTITION_STATE` once the
    /// partition is finalized, and with `INVALID_REGISTER_VALUE` for FFFF_FFFFh, the x2APIC
    /// broadcast.
    pub const INITIAL_APIC_ID: Self = Self(0x0008_000c);
    pub const MTRR_DEF_TYPE: Self = Self(0x0008_000e);
    /// `MTRR_PHYS_BASE0 + n` for variable range `n`, up to 7.
    pub const MTRR_PHYS_BASE0: Self = Self(0x0008_0010);
    /// `MTRR_PHYS_MASK0 + n` for variable range `n`, up to 7.
    pub const MTRR_PHYS_MASK0: Self = Self(0x0008_0040);
    /// `MTRR_FIX64K_00000 + n` for the 11 fixed-range MTRRs, from `MTRRfix64K_00000` (n = 0),
    /// `MTRRfix16K_80000` and `MTRRfix16K_A0000`, to `MTRRfix4K_F8000` (n = 10).
    pub const MTRR_FIX64K_00000: Self = Self(0x0008_0070);
    pub const TSC_AUX: Self = Self(0x0008_007b);
    pub const XSS: Self = Self(0x0008_008b);
    /// `IA32_S_CET`. Children don't see CET in v0, whose CPUID bits hv hides, so this register,
    /// [`Self::SSP`], and [`Self::INTERRUPT_SSP_TABLE_ADDR`] read as zero and take only zero.
    pub const S_CET: Self = Self(0x0008_008d);
    /// The shadow-stack pointer: zero only in v0, as with [`Self::S_CET`].
    pub const SSP: Self = Self(0x0008_008e);
    /// `IA32_INTERRUPT_SSP_TABLE_ADDR`: zero only in v0, as with [`Self::S_CET`].
    pub const INTERRUPT_SSP_TABLE_ADDR: Self = Self(0x0008_0093);
    /// `IA32_TSC_DEADLINE`. The VMM's APIC (stage A) has no TSC-deadline mode, which the VP's
    /// CPUID then hides, so in v0 the register reads as zero and takes only zero. In a stage B
    /// partition it's the local APIC's, in the guest's TSC, read and written as the guest's
    /// `RDMSR` and `WRMSR` would: it reads 0 once the timer fires, and outside TSC-deadline mode.
    pub const TSC_DEADLINE: Self = Self(0x0008_0095);
    /// `HV_X64_MSR_HYPERCALL`'s value, a [`policy::HypercallMsr`](super::policy::HypercallMsr),
    /// for a child whose MSR policy holds the hypercall page's MSRs (an enlightenment fast path;
    /// not in v0); any other partition fails with `UNKNOWN_REGISTER_NAME`. The value is the
    /// partition's, read and written through any of its VPs. A set takes any value without a
    /// reserved bit, lock bit or not, and one that enables the page, or moves it, writes the page
    /// as the guest's write would, or fails with `INVALID_REGISTER_VALUE` if the child maps no
    /// frame there that it can write. Zero when the partition is created.
    pub const HYPERCALL: Self = Self(0x0009_0001);
    /// `HV_X64_MSR_GUEST_OS_ID`'s value, as [`Self::HYPERCALL`] for the same partitions: any value,
    /// zero when the partition is created.
    pub const GUEST_OS_ID: Self = Self(0x0009_0002);
    /// `HV_X64_MSR_REFERENCE_TSC`'s value, a
    /// [`policy::ReferenceTscMsr`](super::policy::ReferenceTscMsr), for a child whose MSR policy
    /// holds reference time's MSRs (an enlightenment fast path; not in v0); any other partition
    /// fails with `UNKNOWN_REGISTER_NAME`. The value is the partition's, read and written through any
    /// of its VPs. A set takes any value without a reserved bit, and one that enables the page, or
    /// moves it, writes the page as the guest's write would, or fails with `INVALID_REGISTER_VALUE`
    /// if the child maps no frame there that it can write. Zero when the partition is created. The
    /// TLFS's VP index and reference counter registers aren't hv's: a VMM knows its VPs' indexes,
    /// and derives reference time from the TSC offset.
    pub const REFERENCE_TSC: Self = Self(0x0009_0017);
    /// hv's own register, which no TLFS name can be: the TLFS numbers its names by class in bits
    /// 31:16, and its classes stop below 0010h, so bit 31 marks hv's names. Bit 0 says that a
    /// stage B VP's [`Self::PENDING_INTERRUPTION`] is the PIC's: an external interrupt that hv
    /// took from the run page's injection, whose delivery an exit cut short. An exit that
    /// displaces such a delivery gives its vector back to the run page's injection, not to the
    /// vLAPIC's IRR, unless the VMM left another vector there, which keeps its place: then the
    /// displaced one is lost. Bits 127:1 are reserved. It reads 0 while the pending interruption is
    /// the vLAPIC's, as one that the VMM sets is, or while nothing is pending. A stage B VP's
    /// `SetVpRegisters` takes 0, or 1 while the pending interruption, as the call's earlier pairs
    /// left it, is an external interrupt from vector 16, and a later pair for the pending
    /// interruption clears it, so a VMM restores the pending interruption first, then this
    /// register; a stage A VP's register calls fail it with `UNKNOWN_REGISTER_NAME`.
    pub const PENDING_INTERRUPTION_ORIGIN: Self = Self(0x8001_0002);
    /// hv's own register, as [`Self::PENDING_INTERRUPTION_ORIGIN`] is: the events with vectors 0 to
    /// 127 that hv holds for a stage A VP, as [`HeldEvents`]. [`Self::HELD_EVENTS1`] has those with
    /// vectors 128 to 255. hv holds an event from when it takes it, with `ASSERT_INTERRUPT` or from
    /// the run page's injection as a dispatch starts, until it injects it. If an exit then cuts the
    /// delivery short, the event is the VP's [`Self::PENDING_INTERRUPTION`]. If an exception that hv
    /// raises or reflects goes ahead of an NMI or an external interrupt that is pending there, even
    /// one that the VMM set, hv holds that event again. A write replaces the events with the
    /// register's vectors, and no others, so a VMM drops all of them with zeros in both registers.
    /// It doesn't change the run page's injection, which hv takes at the next dispatch. A value that
    /// sets a reserved bit fails with `INVALID_REGISTER_VALUE`. A stage B VP's register calls fail
    /// both names with `UNKNOWN_REGISTER_NAME`, since hv's local APIC holds its interrupts. An hv has
    /// both registers if its discovery leaf `LEAF_FEATURES` reports `Features::HELD_EVENTS`.
    pub const HELD_EVENTS0: Self = Self(0x8001_0004);
    /// The events with vectors 128 to 255 that hv holds for a stage A VP, as
    /// [`Self::HELD_EVENTS0`].
    pub const HELD_EVENTS1: Self = Self(0x8001_0005);
    /// hv's own register, as [`Self::PENDING_INTERRUPTION_ORIGIN`] is: the INIT and the SIPI that
    /// wait for a stage B VP's next dispatch, as [`LatchedInitSipi`]. hv latches each when an IPI
    /// sends it. The dispatch applies the INIT first, and then the SIPI, if the VP waits for one. No
    /// other register or state shows them, so a VMM that saves a VP saves this register too. A write
    /// replaces both, so zero drops them. A write of [`Self::INTERNAL_ACTIVITY_STATE`] or of the
    /// `APIC` state clears both, so a VMM restores those first, then this register. A value that sets
    /// a reserved bit, or a vector without a SIPI, fails with `INVALID_REGISTER_VALUE`. Zero when the
    /// VP is created. A stage A VP's register calls fail the name with `UNKNOWN_REGISTER_NAME`, since
    /// its VMM keeps its INITs and SIPIs. An hv has the register if its discovery leaf
    /// `LEAF_FEATURES` reports `Features::LATCHED_INIT_SIPI`.
    pub const LATCHED_INIT_SIPI: Self = Self(0x8001_0006);
}

/// An entry of `SET_VP_REGISTERS`: TLFS `HV_REGISTER_ASSOC`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegisterAssoc {
    pub name: RegisterName,
    /// Zero.
    pub reserved: [u32; 3],
    pub value: u128,
}

/// A segment register's value: TLFS `HV_X64_SEGMENT_REGISTER`. The attributes are those of
/// the descriptor (bits 8:15 and 20:23 of its high doubleword), as VMX keeps them. VMX's
/// "unusable" bit has no TLFS attribute: as KVM does, hv reports an unusable segment as not
/// present (P clear), and makes a segment that is set with P clear unusable.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SegmentRegister {
    pub base: u64,
    pub limit: u32,
    pub selector: u16,
    pub attributes: u16,
}

/// A table register's value (GDTR, IDTR): TLFS `HV_X64_TABLE_REGISTER`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TableRegister {
    /// Zero.
    pub reserved: [u16; 3],
    pub limit: u16,
    pub base: u64,
}

/// An interruption, pending or being delivered: TLFS `HV_X64_PENDING_INTERRUPTION_REGISTER`.
/// Bit 0: pending; bits 3:1: the type; bit 4: deliver an error code; bits 8:5: the
/// instruction length; bit 9: nested; bits 31:16: the vector; bits 63:32: the error code.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PendingInterruption(pub u64);

impl PendingInterruption {
    pub const PENDING: u64 = 1 << 0;
    pub const TYPE_SHIFT: u32 = 1;
    pub const DELIVER_ERROR_CODE: u64 = 1 << 4;
    pub const VECTOR_SHIFT: u32 = 16;
    pub const ERROR_CODE_SHIFT: u32 = 32;
    pub const EXTERNAL_INTERRUPT: u8 = 0;
    pub const NMI: u8 = 2;
    pub const EXCEPTION: u8 = 3;
    pub const SOFTWARE_INTERRUPT: u8 = 4;
    pub const PRIVILEGED_SOFTWARE_EXCEPTION: u8 = 5;
    pub const SOFTWARE_EXCEPTION: u8 = 6;

    /// A pending interruption of `kind`, a type above, with `vector`.
    pub const fn new(kind: u8, vector: u8) -> Self {
        Self(
            Self::PENDING
                | ((kind & 0b111) as u64) << Self::TYPE_SHIFT
                | (vector as u64) << Self::VECTOR_SHIFT,
        )
    }

    pub const fn is_pending(self) -> bool {
        self.0 & Self::PENDING != 0
    }

    pub const fn kind(self) -> u8 {
        (self.0 >> Self::TYPE_SHIFT) as u8 & 0b111
    }

    pub const fn vector(self) -> u16 {
        (self.0 >> Self::VECTOR_SHIFT) as u16
    }
}

/// TLFS `HV_X64_INTERRUPT_STATE_REGISTER`: bit 0, the STI or MOV SS interrupt shadow; bit 1, NMIs
/// are blocked.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InterruptState(pub u64);

impl InterruptState {
    pub const INTERRUPT_SHADOW: u64 = 1 << 0;
    pub const NMI_MASKED: u64 = 1 << 1;
}

/// An exception to deliver: TLFS `HV_X64_PENDING_EXCEPTION_EVENT`. Bit 0: pending; bits 3:1:
/// the event type, 0 for an exception; bit 8: deliver an error code; bits 31:16: the vector;
/// bits 63:32: the error code; bits 127:64: the parameter (CR2 for a page fault).
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PendingException(pub u128);

impl PendingException {
    pub const PENDING: u128 = 1 << 0;
    pub const DELIVER_ERROR_CODE: u128 = 1 << 8;
    pub const VECTOR_SHIFT: u32 = 16;
    pub const ERROR_CODE_SHIFT: u32 = 32;
    pub const PARAMETER_SHIFT: u32 = 64;
}

/// Pending debug exceptions, in WHP's `WHV_X64_PENDING_DEBUG_EXCEPTION` format: bits 3:0, the
/// breakpoints 0 to 3 that were met; bit 4, a single step. The other bits are zero.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PendingDebugException(pub u64);

impl PendingDebugException {
    pub const BREAKPOINTS: u64 = 0xf;
    pub const SINGLE_STEP: u64 = 1 << 4;
}

/// Half of the events that hv holds for a stage A VP, by vector: bit `v` of
/// [`RegisterName::HELD_EVENTS0`] is vector `v`'s event, and bit `v` of
/// [`RegisterName::HELD_EVENTS1`] is vector `128 + v`'s. Vector 2's event is an NMI, and those from
/// vector 16 on are fixed interrupts.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeldEvents(pub u128);

impl HeldEvents {
    /// The NMI, in the first register.
    pub const NMI: u128 = 1 << 2;
    /// The first register's reserved bits, which are zero: hv holds no event with vector 0, 1, or 3
    /// to 15. The second has none.
    pub const RESERVED: u128 = 0xfffb;
}

/// The INIT and the SIPI that wait for a stage B VP's next dispatch
/// ([`RegisterName::LATCHED_INIT_SIPI`]). Bit 0: the INIT; bit 1: the SIPI; bits 15:8: the SIPI's
/// vector, zero without a SIPI. The other bits are zero.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LatchedInitSipi(pub u128);

impl LatchedInitSipi {
    pub const INIT: u128 = 1 << 0;
    pub const SIPI: u128 = 1 << 1;
    pub const VECTOR_SHIFT: u32 = 8;
}

const _: () = {
    assert!(size_of::<RegisterName>() == 4);
    assert!(size_of::<RegisterAssoc>() == 32 && align_of::<RegisterAssoc>() == 16);
    assert!(size_of::<SegmentRegister>() == 16);
    assert!(size_of::<TableRegister>() == 16);
    assert!(size_of::<PendingInterruption>() == 8);
    assert!(size_of::<InterruptState>() == 8);
    assert!(size_of::<PendingException>() == 16);
    assert!(size_of::<PendingDebugException>() == 8);
    assert!(size_of::<HeldEvents>() == 16);
    assert!(size_of::<LatchedInitSipi>() == 16);
};

#[cfg(test)]
mod tests;
