// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition calls' inputs (class 0).
use vstd::prelude::*;

use hv_abi_verus::partition::call_code::*;
use hv_abi_verus::partition::create_partition_input::{FLAG_APIC, FLAGS_RESERVED};

use super::*;

verus! {

/// The form of partition call `code`, or `None` if no partition call has that code.
pub open spec fn form(code: nat) -> Option<Form> {
    if code == value(CREATE_PARTITION) || code == value(GET_PARTITION_PROPERTY) {
        Some(Form::Simple { output: true })
    } else if code == value(SET_PARTITION_PROPERTY) {
        Some(Form::Simple { output: false })
    } else if code == value(DELETE_PARTITION) || code == value(FINALIZE_PARTITION) {
        Some(Form::Fast)
    } else {
        None
    }
}

/// The partition call that the well-formed VMCALL with inputs `i` makes on `platform`. The fast
/// calls take the partition in RDX and ignore R8. CreatePartition's flags take stage B's only
/// where hv runs stage B, which the features leaf reports (`Platform::apic`), as hv fails any
/// reserved flag.
pub open spec fn decode(platform: Platform, i: Inputs) -> Hypercall {
    let p = i.page;
    let code = code(i.rcx);
    if code == value(CREATE_PARTITION) {
        let flags = le_u64(p, 0);
        if flags & FLAGS_RESERVED != 0 || (flags & FLAG_APIC != 0 && !platform.apic) {
            invalid(i)
        } else {
            simple(Call::CreatePartition { apic: flags & FLAG_APIC != 0 })
        }
    } else if code == value(DELETE_PARTITION) {
        simple(Call::DeletePartition { partition: i.rdx })
    } else if code == value(FINALIZE_PARTITION) {
        simple(Call::FinalizePartition { partition: i.rdx })
    } else if le_u32(p, 12) != 0 {
        invalid(i)
    } else if code == value(GET_PARTITION_PROPERTY) {
        simple(Call::GetProperty { partition: le_u64(p, 0) as nat, prop: le_u32(p, 8) as nat })
    } else {
        simple(
            Call::SetProperty {
                partition: le_u64(p, 0) as nat,
                prop: le_u32(p, 8) as nat,
                value: le_u64(p, 16) as int,
            },
        )
    }
}

} // verus!

const _: () = {
    use core::mem::offset_of;
    use hv_abi_verus::partition::{CreatePartitionInput, GetPropertyInput, SetPropertyInput};

    assert!(size_of::<CreatePartitionInput>() == 8);
    assert!(offset_of!(GetPropertyInput, property) == 8);
    assert!(offset_of!(GetPropertyInput, reserved) == 12);
    assert!(offset_of!(SetPropertyInput, property) == 8);
    assert!(offset_of!(SetPropertyInput, reserved) == 12);
    assert!(offset_of!(SetPropertyInput, value) == 16);
};
