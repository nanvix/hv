// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`MessageType`]'s associated constants.
use vstd::prelude::*;

use super::MessageType;

verus! {

pub const UNMAPPED_GPA: MessageType = MessageType(0x8000_0000);

pub const GPA_INTERCEPT: MessageType = MessageType(0x8000_0001);

pub const INVALID_VP_REGISTER_VALUE: MessageType = MessageType(0x8000_0020);

pub const UNRECOVERABLE_EXCEPTION: MessageType = MessageType(0x8000_0021);

pub const HYPERCALL_INTERCEPT: MessageType = MessageType(0x8000_0050);

pub const X64_IO_PORT_INTERCEPT: MessageType = MessageType(0x8001_0000);

pub const MSR_INTERCEPT: MessageType = MessageType(0x8001_0001);

pub const X64_APIC_EOI: MessageType = MessageType(0x8001_0004);

pub const X64_HALT: MessageType = MessageType(0x8001_0007);

pub const X64_INTERRUPTION_DELIVERABLE: MessageType = MessageType(0x8001_0008);

} // verus!

const _: () = {
    assert!(UNMAPPED_GPA.0 == MessageType::UNMAPPED_GPA.0);
    assert!(GPA_INTERCEPT.0 == MessageType::GPA_INTERCEPT.0);
    assert!(INVALID_VP_REGISTER_VALUE.0 == MessageType::INVALID_VP_REGISTER_VALUE.0);
    assert!(UNRECOVERABLE_EXCEPTION.0 == MessageType::UNRECOVERABLE_EXCEPTION.0);
    assert!(HYPERCALL_INTERCEPT.0 == MessageType::HYPERCALL_INTERCEPT.0);
    assert!(X64_IO_PORT_INTERCEPT.0 == MessageType::X64_IO_PORT_INTERCEPT.0);
    assert!(MSR_INTERCEPT.0 == MessageType::MSR_INTERCEPT.0);
    assert!(X64_APIC_EOI.0 == MessageType::X64_APIC_EOI.0);
    assert!(X64_HALT.0 == MessageType::X64_HALT.0);
    assert!(X64_INTERRUPTION_DELIVERABLE.0 == MessageType::X64_INTERRUPTION_DELIVERABLE.0);
};
