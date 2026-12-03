// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition calls (docs/abi.md, `hypercall-core`). A child starts in setup, with its
//! properties at their defaults; `FinalizePartition` ends setup and fixes them; `DeletePartition`
//! removes a child that maps no guest page and has no VP. The calls fail for a partition that isn't
//! a child, in the wrong phase, and for a property that v0 doesn't have. A child's EPT root comes
//! from hv's pool, so a create fails with INSUFFICIENT_MEMORY until the root deposits a page, which
//! it withdraws again once the child is gone. The case first takes every page from hv's pool, so
//! that the pool starts empty.

use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::partition::{PartitionId, Property};

use crate::catch::Exception;
use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};

/// The page that the case deposits for its child's EPT root.
static TABLE: Frames<1> = Frames::new();

/// A property that v0 doesn't have.
const UNKNOWN: Property = Property(2);
/// A partition ID above the most partitions that hv can hold, 16,384.
const NOBODY: u64 = 0xffff_ffff;
/// A TSC offset for the child.
const OFFSET: u64 = 0x1234_5678_9abc_def0;
/// What the case puts in R8 for a fast call that has no second input.
const MARK: u64 = 0x5a5a_5a5a_5a5a_5a5a;

pub fn run(h: &mut Harness) {
    if !hypercall::ready(h, "the partition calls") {
        return;
    }
    h.check(
        "WithdrawMemory takes every page from hv's pool, then fails with NO_RESOURCES",
        hypercall::drain() == Status::NO_RESOURCES,
    );
    h.check(
        "CreatePartition fails with INSUFFICIENT_MEMORY while hv's pool is empty",
        hypercall::create(0) == Err(Status::INSUFFICIENT_MEMORY),
    );
    h.check(
        "CreatePartition with a flag set fails with INVALID_PARAMETER",
        hypercall::create(1) == Err(Status::INVALID_PARAMETER),
    );
    let frame = TABLE.frame(0);
    // SAFETY: the payload never touches `TABLE`.
    let deposited = unsafe { hypercall::deposit(0, &[frame]) };
    h.check(
        "DepositMemory moves a page to hv's pool",
        deposited == (Status::SUCCESS, 1),
    );
    match hypercall::create(0) {
        Ok(child) => {
            h.check(
                "CreatePartition makes a child from the deposited page",
                child != PartitionId::ROOT.0,
            );
            child_calls(h, child);
        }
        Err(status) => h.check(
            format_args!("CreatePartition makes a child from the deposited page ({status:?})"),
            false,
        ),
    }
    h.check(
        "WithdrawMemory returns the deposited page once the child is gone",
        hypercall::withdraw(1) == (Status::SUCCESS, 1) && hypercall::output(0) == frame,
    );
    h.check(
        "WithdrawMemory fails with NO_RESOURCES once hv's pool is empty",
        hypercall::withdraw(1) == (Status::NO_RESOURCES, 0),
    );
}

/// The calls on `child`, which is new: its properties, then finalization and deletion.
fn child_calls(h: &mut Harness, child: u64) {
    let root = PartitionId::ROOT.0;
    h.check(
        "a child's TSC_OFFSET starts at 0",
        get(child, Property::TSC_OFFSET, 0) == Ok(0),
    );
    h.check(
        "SetPartitionProperty sets a child's TSC_OFFSET in setup",
        set(child, Property::TSC_OFFSET, OFFSET) == Status::SUCCESS
            && get(child, Property::TSC_OFFSET, 0) == Ok(OFFSET),
    );
    h.check(
        "the root's TSC_OFFSET reads 0",
        get(root, Property::TSC_OFFSET, 0) == Ok(0),
    );
    h.check(
        "SetPartitionProperty on the root fails with INVALID_PARTITION_ID",
        set(root, Property::TSC_OFFSET, OFFSET) == Status::INVALID_PARTITION_ID,
    );
    h.check(
        "an unknown property fails with UNKNOWN_PROPERTY",
        get(child, UNKNOWN, 0) == Err(Status::UNKNOWN_PROPERTY)
            && set(child, UNKNOWN, 0) == Status::UNKNOWN_PROPERTY,
    );
    h.check(
        "a property input with its reserved field set fails with INVALID_PARAMETER",
        get(child, Property::TSC_OFFSET, 1) == Err(Status::INVALID_PARAMETER),
    );
    h.check(
        "a partition that doesn't exist fails with INVALID_PARTITION_ID",
        get(NOBODY, Property::TSC_OFFSET, 0) == Err(Status::INVALID_PARTITION_ID)
            && status(fast(CallCode::FINALIZE_PARTITION, NOBODY)) == Status::INVALID_PARTITION_ID,
    );
    h.check(
        "FinalizePartition on the root fails with INVALID_PARTITION_ID",
        status(fast(CallCode::FINALIZE_PARTITION, root)) == Status::INVALID_PARTITION_ID,
    );
    h.check(
        "FinalizePartition ends the child's setup",
        status(fast(CallCode::FINALIZE_PARTITION, child)) == Status::SUCCESS,
    );
    h.check(
        "a second FinalizePartition fails with INVALID_PARTITION_STATE",
        status(fast(CallCode::FINALIZE_PARTITION, child)) == Status::INVALID_PARTITION_STATE,
    );
    h.check(
        "a finalized child's TSC_OFFSET can't be set, and keeps its value",
        set(child, Property::TSC_OFFSET, 0) == Status::INVALID_PARTITION_STATE
            && get(child, Property::TSC_OFFSET, 0) == Ok(OFFSET),
    );
    h.check(
        "DeletePartition on the root fails with INVALID_PARTITION_ID",
        status(fast(CallCode::DELETE_PARTITION, root)) == Status::INVALID_PARTITION_ID,
    );
    let deleted = fast(CallCode::DELETE_PARTITION, child);
    h.check(
        "DeletePartition deletes the child, which maps nothing",
        status(deleted) == Status::SUCCESS,
    );
    h.check(
        "a fast call without outputs leaves RDX and R8 as they were",
        deleted.is_ok_and(|regs| regs.rdx == child && regs.r8 == MARK),
    );
    h.check(
        "a deleted child is gone",
        status(fast(CallCode::DELETE_PARTITION, child)) == Status::INVALID_PARTITION_ID
            && get(child, Property::TSC_OFFSET, 0) == Err(Status::INVALID_PARTITION_ID),
    );
}

/// A call's status, or [`hypercall::RAISED`].
fn status(regs: Result<Regs, Exception>) -> Status {
    hypercall::outcome(regs).0
}

/// GetPartitionProperty of `property` of `partition`, with `reserved` in the input's reserved
/// field: the value, or the status.
fn get(partition: u64, property: Property, reserved: u32) -> Result<u64, Status> {
    let input = [partition, u64::from(property.0) | u64::from(reserved) << 32];
    let control = Control::simple(CallCode::GET_PARTITION_PROPERTY);
    // SAFETY: GetPartitionProperty writes only the output page.
    match status(unsafe { hypercall::paged(control, input) }) {
        Status::SUCCESS => Ok(hypercall::output(0)),
        status => Err(status),
    }
}

/// SetPartitionProperty of `property` of `partition` to `value`.
fn set(partition: u64, property: Property, value: u64) -> Status {
    let input = [partition, u64::from(property.0), value];
    let control = Control::simple(CallCode::SET_PARTITION_PROPERTY);
    // SAFETY: SetPartitionProperty touches none of the root's memory.
    status(unsafe { hypercall::paged(control, input) })
}

/// The fast call `code` on `partition`, with [`MARK`] in R8.
fn fast(code: CallCode, partition: u64) -> Result<Regs, Exception> {
    // SAFETY: the fast partition calls touch none of the root's memory.
    unsafe { hypercall::call(Control::fast(code), partition, MARK) }
}
