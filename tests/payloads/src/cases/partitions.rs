// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition calls (docs/abi.md, `hypercall-core`). A child starts in setup, with its
//! properties at their defaults; `FinalizePartition` ends setup and fixes them; `DeletePartition`
//! removes a child that maps no guest page and has no VP. The calls fail for a partition that isn't
//! a child, in the wrong phase, and for a property that v0 doesn't have. A child's EPT root comes
//! from hv's pool, so a create fails with INSUFFICIENT_MEMORY until the root deposits a page, which
//! it withdraws again once the child is gone. So does a stage B child's create, since hv runs stage
//! B, while a reserved flag fails the call with INVALID_PARAMETER. The case first takes every page
//! from hv's pool, so that the pool starts empty. Last, it fills hv's partition table up to the cap
//! that discovery reports: one more child fails with NO_RESOURCES, even with a page in the pool,
//! until a deletion frees a slot.

use hv_abi::discovery::LEAF_LIMITS;
use hv_abi::hypercall::{CallCode, Control, Status};
use hv_abi::memory::WITHDRAW_MAX_REPS;
use hv_abi::partition::{CreatePartitionInput, PartitionId, Property};

use crate::catch::Exception;
use crate::child::status;
use crate::harness::Harness;
use crate::hypercall::{self, Frames, Regs};
use crate::x86;

/// The page that the case deposits for its child's EPT root.
static TABLE: Frames<1> = Frames::new();
/// The most children that the case fills hv's table with: those of hv's default cap, 256
/// partitions, the root's included.
const CHILDREN: usize = 255;
/// The pages that the case deposits to fill the table: an EPT root for each child, and one more,
/// which stays in hv's pool.
static ROOTS: Frames<{ CHILDREN + 1 }> = Frames::new();

/// A property that v0 doesn't have.
const UNKNOWN: Property = Property(2);
/// A flag that CreatePartition reserves: the one above stage B's.
const RESERVED: u64 = CreatePartitionInput::FLAG_APIC << 1;
/// A partition ID above the most partitions that hv can hold, 16,384.
const NOBODY: u64 = 0xffff_ffff;
/// A TSC offset for the child.
const OFFSET: u64 = 0x1234_5678_9abc_def0;
/// What the case puts in R8 for a fast call that has no second input, and for DispatchVp, whose VP
/// index it's then: one that no partition has.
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
        "CreatePartition with the stage B flag fails with INSUFFICIENT_MEMORY too, since hv runs \
         stage B",
        hypercall::create(CreatePartitionInput::FLAG_APIC) == Err(Status::INSUFFICIENT_MEMORY),
    );
    h.check(
        "CreatePartition with a reserved flag set fails with INVALID_PARAMETER, with the stage B \
         flag or without",
        hypercall::create(RESERVED) == Err(Status::INVALID_PARAMETER)
            && hypercall::create(RESERVED | CreatePartitionInput::FLAG_APIC)
                == Err(Status::INVALID_PARAMETER),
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
    full_table(h);
}

/// Fills hv's partition table, whose cap, the root's slot included, is ECX of discovery leaf
/// 4000_0004h. With the cap's children, CreatePartition fails with NO_RESOURCES, never
/// INSUFFICIENT_MEMORY, though hv's pool still has a page, and a deletion frees a slot. Leaves no
/// child, and hv's pool empty.
fn full_table(h: &mut Harness) {
    const WHAT: &str = "a full partition table";
    let cap = x86::cpuid(LEAF_LIMITS, 0).ecx as usize;
    if cap == 0 {
        return h.skip(WHAT, "hv doesn't report its partition cap");
    }
    if cap > CHILDREN + 1 {
        return h.skip(WHAT, "hv's cap needs more pages than the case has");
    }
    let frames: [u64; CHILDREN + 1] = core::array::from_fn(|i| ROOTS.frame(i));
    let pages = &frames[..cap];
    // SAFETY: the payload never touches `ROOTS`.
    let deposited = unsafe { hypercall::deposit(0, pages) };
    if deposited != (Status::SUCCESS, cap as u16) {
        h.check(
            format_args!("DepositMemory takes a page for each child, and one more ({deposited:?})"),
            false,
        );
        hypercall::drain();
        return;
    }
    let mut children = [0; CHILDREN];
    let mut made = 0;
    let refused = loop {
        let result = hypercall::create(0);
        match result {
            Ok(child) if made < CHILDREN => {
                children[made] = child;
                made += 1;
            }
            // A child past the cap fails the checks below; it mustn't outlive the case.
            Ok(child) => {
                delete(child);
                break result;
            }
            Err(_) => break result,
        }
    };
    h.check(
        "CreatePartition makes one child fewer than hv's cap, which counts the root",
        made == cap - 1,
    );
    h.check(
        "a full table refuses a child with NO_RESOURCES, though hv's pool has a page",
        refused == Err(Status::NO_RESOURCES),
    );
    if made > 0 {
        let freed = delete(children[0]) == Status::SUCCESS;
        let again = hypercall::create(0);
        h.check(
            "a deletion frees a slot for a new child",
            freed && again.is_ok(),
        );
        match again {
            Ok(child) => children[0] = child,
            Err(_) if freed => {
                made -= 1;
                children[0] = children[made];
            }
            Err(_) => {}
        }
    }
    let failed = children[..made]
        .iter()
        .filter(|&&child| delete(child) != Status::SUCCESS)
        .count();
    h.check("DeletePartition deletes every child", failed == 0);
    let (withdrawn, reps) = hypercall::withdraw(WITHDRAW_MAX_REPS);
    h.check(
        "WithdrawMemory returns every page, then fails with NO_RESOURCES",
        withdrawn == Status::NO_RESOURCES
            && usize::from(reps) == cap
            && pages
                .iter()
                .all(|&page| (0..cap).any(|i| hypercall::output(i) == page)),
    );
}

/// DeletePartition of `child`.
fn delete(child: u64) -> Status {
    status(fast(CallCode::DELETE_PARTITION, child))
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
    let refused = fast(CallCode::DISPATCH_VP, child);
    h.check(
        "a DispatchVp that fails leaves RDX and R8 as they were",
        status(refused) == Status::INVALID_VP_INDEX
            && refused.is_ok_and(|regs| regs.rdx == child && regs.r8 == MARK),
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
    // SAFETY: the fast partition calls touch none of the root's memory, nor does a DispatchVp that
    // fails for its VP index.
    unsafe { hypercall::call(Control::fast(code), partition, MARK) }
}
