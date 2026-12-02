// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The memory calls' inputs (class 1): all rep calls. Rep `r` of a call on guest pages is on
//! guest page `first + r`.
use vstd::prelude::*;

use hv_abi_verus::memory::call_code::*;
use hv_abi_verus::memory::{
    DEPOSIT_MAX_REPS, MAP_GPA_MAX_REPS, QUERY_GPA_MAX_REPS, WITHDRAW_MAX_REPS, access,
};

use super::*;
use crate::hypercall::Rep;

verus! {

/// The form of memory call `code`, or `None` if no memory call has that code.
pub open spec fn form(code: nat) -> Option<Form> {
    if code == value(DEPOSIT_MEMORY) {
        Some(Form::Rep { max: DEPOSIT_MAX_REPS as nat, header: 8, element: true, output: false })
    } else if code == value(WITHDRAW_MEMORY) {
        Some(Form::Rep { max: WITHDRAW_MAX_REPS as nat, header: 8, element: false, output: true })
    } else if code == value(MAP_GPA_PAGES) {
        Some(Form::Rep { max: MAP_GPA_MAX_REPS as nat, header: 24, element: true, output: false })
    } else if code == value(UNMAP_GPA_PAGES) || code == value(PROTECT_GPA_PAGES) {
        Some(Form::Rep { max: control::MAX_REPS as nat, header: 24, element: false, output: false })
    } else if code == value(QUERY_GPA_PAGES) {
        Some(Form::Rep { max: QUERY_GPA_MAX_REPS as nat, header: 24, element: false, output: true })
    } else {
        None
    }
}

/// The guest pages of a call stay below it: the pages of 64-bit addresses.
pub spec const GFN_RANGE: nat = 0x10_0000_0000_0000;

/// The rights of `Access` bits `bits`.
pub open spec fn perms(bits: u64) -> Perms {
    Perms {
        read: bits & access::READ.0 != 0,
        write: bits & access::WRITE.0 != 0,
        execute: bits & access::EXECUTE.0 != 0,
    }
}

/// Rep `r` of the guest-page call with code `code`, from input page `p`.
pub open spec fn gpa_rep(code: nat, p: Seq<u8>, r: int) -> Rep {
    let partition = le_u64(p, 0) as nat;
    let gfn = (le_u64(p, 8) + r) as nat;
    if code == value(MAP_GPA_PAGES) {
        Rep::MapGpa {
            partition,
            gfn,
            frame: le_u64(p, 24 + 8 * r) as nat,
            perms: perms(le_u64(p, 16)),
        }
    } else if code == value(UNMAP_GPA_PAGES) {
        Rep::UnmapGpa { partition, gfn }
    } else if code == value(PROTECT_GPA_PAGES) {
        Rep::ProtectGpa { partition, gfn, perms: perms(le_u64(p, 16)) }
    } else {
        Rep::QueryGpa { partition, gfn }
    }
}

/// `reps` as a rep call from the VMCALL's rep start index.
pub open spec fn from_start(i: Inputs, reps: Seq<Rep>) -> Hypercall {
    Hypercall::Rep { reps, start: rep_start(i.rcx) }
}

/// The memory call that the well-formed VMCALL with inputs `i` makes. A withdraw rep's frame is
/// hv's pick, which the rep's output names.
pub open spec fn decode(i: Inputs) -> Hypercall {
    let p = i.page;
    let code = code(i.rcx);
    let count = rep_count(i.rcx);
    let flags = le_u64(p, 16);
    let rights = code == value(MAP_GPA_PAGES) || code == value(PROTECT_GPA_PAGES);
    if code == value(DEPOSIT_MEMORY) || code == value(WITHDRAW_MEMORY) {
        if le_u64(p, 0) != 0 {
            invalid(i)
        } else if code == value(DEPOSIT_MEMORY) {
            from_start(
                i,
                Seq::new(count, |r: int| Rep::Deposit { frame: le_u64(p, 8 + 8 * r) as nat }),
            )
        } else {
            from_start(i, Seq::new(count, |_r: int| Rep::Withdraw))
        }
    } else if (rights && flags & access::RESERVED != 0) || (!rights && flags != 0) || le_u64(p, 8)
        + count > GFN_RANGE {
        invalid(i)
    } else {
        from_start(i, Seq::new(count, |r: int| gpa_rep(code, p, r)))
    }
}

} // verus!

const _: () = {
    use core::mem::offset_of;
    use hv_abi_verus::memory::{DepositHeader, GpaPagesHeader, WithdrawHeader};

    assert!(size_of::<DepositHeader>() == 8 && size_of::<WithdrawHeader>() == 8);
    assert!(offset_of!(GpaPagesHeader, first) == 8);
    assert!(offset_of!(GpaPagesHeader, flags) == 16);
    assert!(size_of::<GpaPagesHeader>() == 24);
};
