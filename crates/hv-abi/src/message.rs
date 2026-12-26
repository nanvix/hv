// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Exit messages: what hv writes into a VP's run page when a dispatch ends with an exit for the
//! VMM. They follow the TLFS layouts (`HV_MESSAGE` and its x64 intercept messages), so OpenVMM
//! decodes them with `hvdef`'s types, as its MSHV backend does.
//!
//! A [`Message`] is a [`MessageHeader`] and a payload, whose type the header's [`MessageType`]
//! names. Every intercept payload starts with an [`InterceptHeader`]. hv fills the fields that
//! are documented here, and zeroes the others.

use super::register::SegmentRegister;
use super::vp::VpIndex;

/// An exit message: TLFS `HV_MESSAGE`.
#[repr(C, align(16))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    pub header: MessageHeader,
    /// The payload, of the type that `header.kind` names, in its first `header.payload_size`
    /// bytes.
    pub payload: [u8; PAYLOAD_SIZE],
}

/// The room for a payload in a [`Message`].
pub const PAYLOAD_SIZE: usize = 240;

/// TLFS `HV_MESSAGE_HEADER`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MessageHeader {
    pub kind: MessageType,
    /// The size of the payload's type.
    pub payload_size: u8,
    /// Zero.
    pub flags: u8,
    /// Zero.
    pub reserved: u16,
    /// Zero.
    pub id: u64,
}

/// What a message reports, with the TLFS's `HV_MESSAGE_TYPE` values.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MessageType(pub u32);

impl MessageType {
    /// An access to a guest page that the child's memory doesn't map, such as MMIO, or under SVM to
    /// an address that the processor refuses, whatever the memory maps there: [`MemoryIntercept`].
    pub const UNMAPPED_GPA: Self = Self(0x8000_0000);
    /// An access to a mapped guest page that its rights deny: [`MemoryIntercept`].
    pub const GPA_INTERCEPT: Self = Self(0x8000_0001);
    /// hv's checks before a VM entry refuse the VP's state, which the VMM must fix before the VP
    /// runs again: [`InvalidVpRegister`].
    pub const INVALID_VP_REGISTER_VALUE: Self = Self(0x8000_0020);
    /// A triple fault, or hv can't run the VP on: the VP is shut down until its VMM writes its
    /// activity state. The payload is an [`InterceptHeader`].
    pub const UNRECOVERABLE_EXCEPTION: Self = Self(0x8000_0021);
    /// `VMCALL`, a Hyper-V hypercall for the VMM's emulator: [`HypercallIntercept`].
    pub const HYPERCALL_INTERCEPT: Self = Self(0x8000_0050);
    /// Port I/O: [`IoPortIntercept`].
    pub const X64_IO_PORT_INTERCEPT: Self = Self(0x8001_0000);
    /// `RDMSR` or `WRMSR` of an MSR outside the partition's policy: [`MsrIntercept`].
    pub const MSR_INTERCEPT: Self = Self(0x8001_0001);
    /// Stage B: the EOI of a level-triggered vector, which hv has completed: [`ApicEoi`].
    pub const X64_APIC_EOI: Self = Self(0x8001_0004);
    /// `HLT`, which hv has completed: an [`InterceptHeader`]. Stage A only: in a stage B
    /// partition, `DISPATCH_VP` returns `HALTED` instead.
    pub const X64_HALT: Self = Self(0x8001_0007);
    /// The VP can take the kind of event whose window the run page requested:
    /// [`InterruptionDeliverable`].
    pub const X64_INTERRUPTION_DELIVERABLE: Self = Self(0x8001_0008);
}

/// The start of every intercept payload: TLFS `HV_X64_INTERCEPT_MESSAGE_HEADER`. `cs`, `rip`, and
/// `rflags` are the VP's at the exit: at the instruction that exited, or past it for `HLT`, which
/// hv completes.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterceptHeader {
    pub vp: VpIndex,
    /// Bits 3:0: the length of the instruction that exited, for port I/O, MSRs, and `VMCALL`,
    /// else zero; bits 7:4: CR8.
    pub instruction_length_and_cr8: u8,
    pub access_type: AccessType,
    pub execution_state: ExecutionState,
    pub cs: SegmentRegister,
    pub rip: u64,
    pub rflags: u64,
}

/// What an access did, with the TLFS's `HV_INTERCEPT_ACCESS_TYPE` values: a memory access, a port
/// read (`IN`) or write (`OUT`), or `RDMSR` (read) or `WRMSR` (write); zero for the others.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AccessType(pub u8);

impl AccessType {
    pub const READ: Self = Self(0);
    pub const WRITE: Self = Self(1);
    pub const EXECUTE: Self = Self(2);
}

/// The VP's mode at the exit: TLFS `HV_X64_VP_EXECUTION_STATE`. hv fills the bits below.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExecutionState(pub u16);

impl ExecutionState {
    /// The CPL, in bits 1:0.
    pub const CPL: u16 = 0b11;
    pub const CR0_PE: u16 = 1 << 2;
    pub const CR0_AM: u16 = 1 << 3;
    pub const EFER_LMA: u16 = 1 << 4;
    /// The exit interrupted the delivery of an event, which hv delivers again at the next entry:
    /// the VMM can't emulate the access.
    pub const INTERRUPTION_PENDING: u16 = 1 << 6;
    /// An STI or MOV SS interrupt shadow.
    pub const INTERRUPT_SHADOW: u16 = 1 << 12;
}

/// TLFS `HV_X64_IO_PORT_INTERCEPT_MESSAGE`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IoPortIntercept {
    pub header: InterceptHeader,
    pub port: u16,
    /// Bits 2:0: the access size, 1, 2, or 4 bytes; bit 3: a string instruction (`INS`,
    /// `OUTS`); bit 4: with a REP prefix.
    pub access_info: u8,
    /// The number of valid `instruction_bytes`. hv fetches none yet, so it's zero, and a VMM that
    /// needs a string instruction's bytes reads them at RIP itself. A later hv may report up to
    /// the instruction's bytes, which then agree with what the VP's page tables give.
    pub instruction_byte_count: u8,
    /// Zero.
    pub reserved: u32,
    pub rax: u64,
    pub instruction_bytes: [u8; 16],
    pub ds: SegmentRegister,
    pub es: SegmentRegister,
    pub rcx: u64,
    pub rsi: u64,
    pub rdi: u64,
}

/// TLFS `HV_X64_MEMORY_INTERCEPT_MESSAGE`, for both memory messages. The header's access type
/// says whether the access read, wrote, or fetched.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryIntercept {
    pub header: InterceptHeader,
    /// Zero.
    pub cache_type: u32,
    /// The number of valid `instruction_bytes`. hv fetches none yet, so it's zero, and the VMM
    /// reads the instruction at RIP itself. A later hv may report up to the instruction's bytes,
    /// which it fetches through the VP's page tables, fewer if a fetch fails.
    pub instruction_byte_count: u8,
    /// Bit 0: `gva` is valid; bit 1: `gva` translates to `gpa`, so the emulator needn't walk. Under
    /// SVM, `gva` is never valid: its nested page faults report no guest-linear address.
    pub access_info: u8,
    /// Zero.
    pub tpr_priority: u8,
    /// Zero.
    pub reserved: u8,
    pub gva: u64,
    pub gpa: u64,
    pub instruction_bytes: [u8; 16],
}

/// TLFS `HV_X64_MSR_INTERCEPT_MESSAGE`. The header's access type says `RDMSR` or `WRMSR`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MsrIntercept {
    pub header: InterceptHeader,
    pub msr: u32,
    /// Zero.
    pub reserved: u32,
    pub rdx: u64,
    pub rax: u64,
}

/// TLFS `HV_X64_HYPERCALL_INTERCEPT_MESSAGE`: the registers of the TLFS calling convention.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HypercallIntercept {
    pub header: InterceptHeader,
    pub rax: u64,
    pub rbx: u64,
    pub rcx: u64,
    pub rdx: u64,
    pub r8: u64,
    pub rsi: u64,
    pub rdi: u64,
    pub xmm: [u128; 6],
    /// Zero.
    pub flags: u32,
    /// Zero.
    pub reserved: [u32; 3],
}

/// TLFS `HV_X64_INTERRUPTION_DELIVERABLE_MESSAGE`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterruptionDeliverable {
    pub header: InterceptHeader,
    /// The kind of event that the VP can take: `EXTERNAL_INTERRUPT` or `NMI`, as in a
    /// `PendingInterruption`.
    pub deliverable_type: u8,
    /// Zero.
    pub reserved: [u8; 3],
    /// Zero.
    pub reserved2: u32,
}

/// TLFS `HV_INVALID_VP_REGISTER_MESSAGE`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidVpRegister {
    pub vp: VpIndex,
    /// Zero.
    pub reserved: u32,
}

/// TLFS `HV_X64_APIC_EOI_MESSAGE`: the VP's EOI of a level-triggered vector, which the VMM's
/// IOAPIC takes. hv has completed the EOI, so the VMM completes nothing.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ApicEoi {
    pub vp: VpIndex,
    pub vector: u32,
}

const _: () = {
    assert!(size_of::<Message>() == 256 && align_of::<Message>() == 16);
    assert!(core::mem::offset_of!(Message, payload) == 16);
    assert!(size_of::<MessageHeader>() == 16);
    assert!(size_of::<InterceptHeader>() == 40);
    assert!(size_of::<IoPortIntercept>() == 128);
    assert!(size_of::<MemoryIntercept>() == 80);
    assert!(size_of::<MsrIntercept>() == 64);
    assert!(size_of::<HypercallIntercept>() == 208);
    assert!(core::mem::offset_of!(HypercallIntercept, xmm) == 96);
    assert!(size_of::<InterruptionDeliverable>() == 48);
    assert!(size_of::<InvalidVpRegister>() == 8);
    assert!(size_of::<ApicEoi>() == 8);
};
