// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`Status`]'s associated constants.
use vstd::prelude::*;

use super::Status;

verus! {

pub const SUCCESS: Status = Status(0x0000);

pub const INVALID_HYPERCALL_CODE: Status = Status(0x0002);

pub const INVALID_HYPERCALL_INPUT: Status = Status(0x0003);

pub const INVALID_ALIGNMENT: Status = Status(0x0004);

pub const INVALID_PARAMETER: Status = Status(0x0005);

pub const ACCESS_DENIED: Status = Status(0x0006);

pub const INVALID_PARTITION_STATE: Status = Status(0x0007);

pub const UNKNOWN_PROPERTY: Status = Status(0x0009);

pub const PROPERTY_VALUE_OUT_OF_RANGE: Status = Status(0x000a);

pub const INSUFFICIENT_MEMORY: Status = Status(0x000b);

pub const INVALID_PARTITION_ID: Status = Status(0x000d);

pub const INVALID_VP_INDEX: Status = Status(0x000e);

pub const INVALID_VP_STATE: Status = Status(0x0015);

pub const OBJECT_IN_USE: Status = Status(0x0019);

pub const NO_RESOURCES: Status = Status(0x001d);

pub const FEATURE_UNAVAILABLE: Status = Status(0x001e);

pub const INSUFFICIENT_BUFFER: Status = Status(0x0033);

pub const CPUID_FEATURE_VALIDATION_ERROR: Status = Status(0x003c);

pub const CPUID_XSAVE_FEATURE_VALIDATION_ERROR: Status = Status(0x003d);

pub const INVALID_REGISTER_VALUE: Status = Status(0x0050);

pub const UNKNOWN_REGISTER_NAME: Status = Status(0x0087);

} // verus!

const _: () = {
    assert!(SUCCESS.0 == Status::SUCCESS.0);
    assert!(INVALID_HYPERCALL_CODE.0 == Status::INVALID_HYPERCALL_CODE.0);
    assert!(INVALID_HYPERCALL_INPUT.0 == Status::INVALID_HYPERCALL_INPUT.0);
    assert!(INVALID_ALIGNMENT.0 == Status::INVALID_ALIGNMENT.0);
    assert!(INVALID_PARAMETER.0 == Status::INVALID_PARAMETER.0);
    assert!(ACCESS_DENIED.0 == Status::ACCESS_DENIED.0);
    assert!(INVALID_PARTITION_STATE.0 == Status::INVALID_PARTITION_STATE.0);
    assert!(UNKNOWN_PROPERTY.0 == Status::UNKNOWN_PROPERTY.0);
    assert!(PROPERTY_VALUE_OUT_OF_RANGE.0 == Status::PROPERTY_VALUE_OUT_OF_RANGE.0);
    assert!(INSUFFICIENT_MEMORY.0 == Status::INSUFFICIENT_MEMORY.0);
    assert!(INVALID_PARTITION_ID.0 == Status::INVALID_PARTITION_ID.0);
    assert!(INVALID_VP_INDEX.0 == Status::INVALID_VP_INDEX.0);
    assert!(INVALID_VP_STATE.0 == Status::INVALID_VP_STATE.0);
    assert!(OBJECT_IN_USE.0 == Status::OBJECT_IN_USE.0);
    assert!(NO_RESOURCES.0 == Status::NO_RESOURCES.0);
    assert!(FEATURE_UNAVAILABLE.0 == Status::FEATURE_UNAVAILABLE.0);
    assert!(INSUFFICIENT_BUFFER.0 == Status::INSUFFICIENT_BUFFER.0);
    assert!(CPUID_FEATURE_VALIDATION_ERROR.0 == Status::CPUID_FEATURE_VALIDATION_ERROR.0);
    assert!(
        CPUID_XSAVE_FEATURE_VALIDATION_ERROR.0 == Status::CPUID_XSAVE_FEATURE_VALIDATION_ERROR.0
    );
    assert!(INVALID_REGISTER_VALUE.0 == Status::INVALID_REGISTER_VALUE.0);
    assert!(UNKNOWN_REGISTER_NAME.0 == Status::UNKNOWN_REGISTER_NAME.0);
};
