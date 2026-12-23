// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Exit messages, by type (docs/abi.md, "Exit messages").

use hv_abi::message::{
    ApicEoi, HypercallIntercept, InterceptHeader, InterruptionDeliverable, InvalidVpRegister,
    IoPortIntercept, MemoryIntercept, Message, MessageType, MsrIntercept, PAYLOAD_SIZE,
};

/// An exit's message: its payload, as the message's type says.
#[derive(Clone, Copy, Debug)]
pub enum Exit<'a> {
    IoPort(&'a IoPortIntercept),
    /// An access to an unmapped guest page, such as MMIO, or under SVM to an address that the
    /// processor refuses, or one that the page's rights deny: the message's type tells the last one
    /// from the others.
    Memory(MessageType, &'a MemoryIntercept),
    Msr(&'a MsrIntercept),
    Hypercall(&'a HypercallIntercept),
    /// `HLT`, which hv completed.
    Halt(&'a InterceptHeader),
    InterruptionDeliverable(&'a InterruptionDeliverable),
    /// A triple fault, which shut the VP down.
    UnrecoverableException(&'a InterceptHeader),
    InvalidVpRegisterValue(&'a InvalidVpRegister),
    /// Stage B: the EOI of a level-triggered vector, which hv completed, for the VMM's IOAPIC.
    ApicEoi(&'a ApicEoi),
    /// A message whose type v0 doesn't define.
    Other(&'a Message),
}

impl<'a> Exit<'a> {
    pub fn decode(message: &'a Message) -> Self {
        let kind = message.header.kind;
        match kind {
            MessageType::X64_IO_PORT_INTERCEPT => Self::IoPort(payload(message)),
            MessageType::UNMAPPED_GPA | MessageType::GPA_INTERCEPT => {
                Self::Memory(kind, payload(message))
            }
            MessageType::MSR_INTERCEPT => Self::Msr(payload(message)),
            MessageType::HYPERCALL_INTERCEPT => Self::Hypercall(payload(message)),
            MessageType::X64_HALT => Self::Halt(payload(message)),
            MessageType::X64_INTERRUPTION_DELIVERABLE => {
                Self::InterruptionDeliverable(payload(message))
            }
            MessageType::UNRECOVERABLE_EXCEPTION => Self::UnrecoverableException(payload(message)),
            MessageType::INVALID_VP_REGISTER_VALUE => {
                Self::InvalidVpRegisterValue(payload(message))
            }
            MessageType::X64_APIC_EOI => Self::ApicEoi(payload(message)),
            _ => Self::Other(message),
        }
    }
}

/// A payload type: integers only, so that any bytes are one.
///
/// # Safety
/// Every bit pattern of the type's size is a valid value.
unsafe trait Payload {}

// SAFETY: hv-abi's messages are `repr(C)` structs of integers.
unsafe impl Payload for IoPortIntercept {}
// SAFETY: As above.
unsafe impl Payload for MemoryIntercept {}
// SAFETY: As above.
unsafe impl Payload for MsrIntercept {}
// SAFETY: As above.
unsafe impl Payload for HypercallIntercept {}
// SAFETY: As above.
unsafe impl Payload for InterceptHeader {}
// SAFETY: As above.
unsafe impl Payload for InterruptionDeliverable {}
// SAFETY: As above.
unsafe impl Payload for InvalidVpRegister {}
// SAFETY: As above.
unsafe impl Payload for ApicEoi {}

/// The message's payload as a `T`.
fn payload<T: Payload>(message: &Message) -> &T {
    const {
        // The payload is at offset 16 of a message, which is 16-byte aligned.
        assert!(size_of::<T>() <= PAYLOAD_SIZE && align_of::<T>() <= 16);
    }
    // SAFETY: The payload has room for a `T`, aligned, and its bytes are a valid `T`.
    unsafe { &*message.payload.as_ptr().cast::<T>() }
}
