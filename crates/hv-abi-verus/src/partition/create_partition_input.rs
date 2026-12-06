// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`CreatePartitionInput`]'s associated constants.
use vstd::prelude::*;

use super::CreatePartitionInput;

verus! {

pub const FLAG_APIC: u64 = 1 << 0;

pub const FLAGS_RESERVED: u64 = !FLAG_APIC;

} // verus!

const _: () = {
    assert!(FLAG_APIC == CreatePartitionInput::FLAG_APIC);
    assert!(FLAGS_RESERVED == CreatePartitionInput::FLAGS_RESERVED);
};
