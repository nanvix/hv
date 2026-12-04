// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::event::interrupt_type::{FIXED, NMI};
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::policy::{HYPERCALL_POLICY_MAX, MSR_POLICY_MAX};
use hv_hypercall::page::Page;
use hv_mm::frames::Frames;
use hv_mm::region::{Region, RegionKind};
use hv_mm::table::FrameTable;

use super::*;
use crate::doubles::ports::{Cpus, Domain, RootMap, Space, ram};
use crate::doubles::vps::Directory;
use crate::partition::TSC_OFFSET;
use crate::ports::vps::MAX_VPS;

type Table = Partitions<Space, Cpus, RootMap, Domain, Directory>;

/// A table with `capacity` slots, the root's included, over RAM at frames 0..0x100 and hv's memory
/// at 0x100..0x200, whose pool holds the root's deposits of frames 0x80..0x84, and whose root EPT's
/// root table is hv's frame 0x100.
fn table(capacity: usize) -> Table {
    let regions = [
        Region {
            start: 0,
            pages: 0x100,
            kind: RegionKind::Ram,
        },
        Region {
            start: 0x100,
            pages: 0x100,
            kind: RegionKind::Hv,
        },
    ];
    let mut frames = Frames::new(FrameTable::new(&regions, 1 << 24), 16, ram());
    let deposits = 0x80..0x84;
    for frame in deposits.clone() {
        assert_eq!(frames.deposit(frame), Ok(()));
    }
    let ept = RootMap {
        hidden: deposits.clone().collect(),
        root: 0x100 << 12,
        ..RootMap::default()
    };
    let iommu = Domain {
        map: RootMap {
            hidden: deposits.collect(),
            ..RootMap::default()
        },
        ..Domain::default()
    };
    Partitions::new(
        frames,
        capacity,
        Cpus::default(),
        ept,
        iommu,
        Directory::default(),
    )
    .unwrap()
}

fn pre() -> Ghost<State> {
    Ghost::assume_new()
}

const READ_EXECUTE: Access = Access(access::READ.0 | access::EXECUTE.0);
const READ_WRITE: Access = Access(access::READ.0 | access::WRITE.0);

/// Writes the little-endian `width` low bytes of `value` at offset `off` of `page`.
fn put(page: &mut Page, off: usize, value: u64, width: usize) {
    page[off..off + width].copy_from_slice(&value.to_le_bytes()[..width]);
}

/// CREATE_VP's input for VP `index` of child `p`, with flags `flags` and run page `run_page`.
fn create_vp(p: u64, index: u32, flags: u32, run_page: [u64; 2]) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, p, 8);
    put(&mut page, 8, index.into(), 4);
    put(&mut page, 12, flags.into(), 4);
    put(&mut page, 16, run_page[0], 8);
    put(&mut page, 24, run_page[1], 8);
    page
}

/// ASSERT_INTERRUPT's input for VP `index` of child `p`: an event of type `kind` with vector
/// `vector`, and the reserved field `reserved`.
fn interrupt(p: u64, index: u32, kind: u32, vector: u32, reserved: u32) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, p, 8);
    put(&mut page, 8, index.into(), 4);
    put(&mut page, 12, kind.into(), 4);
    put(&mut page, 16, vector.into(), 4);
    put(&mut page, 20, reserved.into(), 4);
    page
}

/// SET_MSR_POLICY's input for child `p`: the count `count`, the reserved field `reserved`, and
/// `ranges`.
fn msr_policy(p: u64, count: u32, reserved: u32, ranges: &[(u32, u32)]) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, p, 8);
    put(&mut page, 8, count.into(), 4);
    put(&mut page, 12, reserved.into(), 4);
    for (k, &(first, last)) in ranges.iter().enumerate() {
        put(&mut page, 16 + 8 * k, first.into(), 4);
        put(&mut page, 20 + 8 * k, last.into(), 4);
    }
    page
}

/// SET_HYPERCALL_POLICY's input for child `p`: the count `count`, the reserved field `reserved`,
/// and `codes`.
fn hypercall_policy(p: u64, count: u32, reserved: u32, codes: &[u16]) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, p, 8);
    put(&mut page, 8, count.into(), 4);
    put(&mut page, 12, reserved.into(), 4);
    for (k, &code) in codes.iter().enumerate() {
        put(&mut page, 16 + 2 * k, code.into(), 2);
    }
    page
}

#[test]
fn create_vp_decodes_its_input_and_fails_with_the_status_of_its_reason() {
    let mut t = table(2);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    let cases = [
        (create_vp(1, 0, 1, [0x30, 0x31]), code::INVALID_PARAMETER),
        (create_vp(1, 0, 0, [0x30, 0x30]), code::INVALID_PARAMETER),
        (create_vp(2, 0, 0, [0x30, 0x31]), code::INVALID_PARTITION_ID),
        (
            create_vp(1, MAX_VPS, 0, [0x30, 0x31]),
            code::INVALID_VP_INDEX,
        ),
        (create_vp(1, 0, 0, [0x30, 0x100]), code::ACCESS_DENIED),
        (create_vp(1, 0, 0, [0x30, 0x31]), code::SUCCESS),
        (create_vp(1, 0, 0, [0x40, 0x41]), code::OBJECT_IN_USE),
        (create_vp(1, 1, 0, [0x40, 0x31]), code::OBJECT_IN_USE),
        (create_vp(1, 1, 0, [0x40, 0x41]), code::INSUFFICIENT_MEMORY),
    ];
    for (page, status) in cases {
        assert_eq!(t.create_vp_call(pre(), &page).0, status);
    }
    assert_eq!(
        PartitionCalls::finalize_partition(&mut t, pre(), 1).0,
        Ok(())
    );
    assert_eq!(
        t.create_vp_call(pre(), &create_vp(1, 1, 0, [0x40, 0x41])).0,
        code::INVALID_PARTITION_STATE
    );
}

#[test]
fn assert_interrupt_takes_fixed_interrupts_and_nmis_only() {
    let mut t = table(2);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    let cases = [
        (interrupt(1, 0, FIXED.0, 15, 0), code::INVALID_PARAMETER),
        (interrupt(1, 0, FIXED.0, 256, 0), code::INVALID_PARAMETER),
        (interrupt(1, 0, NMI.0, 2, 0), code::INVALID_PARAMETER),
        (interrupt(1, 0, 1, 32, 0), code::INVALID_PARAMETER),
        (interrupt(1, 0, FIXED.0, 32, 1), code::INVALID_PARAMETER),
        (interrupt(2, 0, FIXED.0, 32, 0), code::INVALID_PARTITION_ID),
        (interrupt(1, 1, FIXED.0, 32, 0), code::INVALID_VP_INDEX),
        (interrupt(1, 0, FIXED.0, 16, 0), code::SUCCESS),
        (interrupt(1, 0, FIXED.0, 255, 0), code::SUCCESS),
        (interrupt(1, 0, NMI.0, 0, 0), code::SUCCESS),
    ];
    for (page, status) in cases {
        assert_eq!(t.assert_interrupt_call(pre(), &page).0, status);
    }
}

#[test]
fn set_msr_policy_reads_as_many_ranges_as_its_count_says() {
    let mut t = table(2);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    let handled = [(0x174, 0x176), (0xc000_0080, 0xc000_0080)];
    let cases = [
        (
            msr_policy(1, 1, 0, &[(0x175, 0x174)]),
            code::INVALID_PARAMETER,
        ),
        (msr_policy(1, 0, 1, &[]), code::INVALID_PARAMETER),
        (
            msr_policy(1, MSR_POLICY_MAX + 1, 0, &[]),
            code::INVALID_PARAMETER,
        ),
        (
            msr_policy(1, 1, 0, &[(0x174, 0x177)]),
            code::INVALID_PARAMETER,
        ),
        (msr_policy(2, 0, 0, &[]), code::INVALID_PARTITION_ID),
        (msr_policy(1, 2, 0, &handled), code::SUCCESS),
        (
            msr_policy(1, 1, 0, &[(0x174, 0x174), (1, 0)]),
            code::SUCCESS,
        ),
    ];
    for (page, status) in cases {
        assert_eq!(t.msr_policy_call(pre(), &page).0, status);
    }
    assert_eq!(
        PartitionCalls::finalize_partition(&mut t, pre(), 1).0,
        Ok(())
    );
    assert_eq!(
        t.msr_policy_call(pre(), &msr_policy(1, 0, 0, &[])).0,
        code::INVALID_PARTITION_STATE
    );
}

#[test]
fn set_hypercall_policy_reads_as_many_codes_as_its_count_says() {
    let mut t = table(2);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    let cases = [
        (hypercall_policy(1, 0, 1, &[]), code::INVALID_PARAMETER),
        (
            hypercall_policy(1, HYPERCALL_POLICY_MAX + 1, 0, &[]),
            code::INVALID_PARAMETER,
        ),
        // hv has no fast path yet, so it takes no code.
        (
            hypercall_policy(1, 1, 0, &[0x0002]),
            code::INVALID_PARAMETER,
        ),
        (
            hypercall_policy(1, HYPERCALL_POLICY_MAX, 0, &[]),
            code::INVALID_PARAMETER,
        ),
        (
            hypercall_policy(2, 1, 0, &[0x0002]),
            code::INVALID_PARTITION_ID,
        ),
        (hypercall_policy(1, 0, 0, &[0x0002]), code::SUCCESS),
    ];
    for (page, status) in cases {
        assert_eq!(t.hypercall_policy_call(pre(), &page).0, status);
    }
    assert_eq!(
        PartitionCalls::finalize_partition(&mut t, pre(), 1).0,
        Ok(())
    );
    let page = hypercall_policy(1, 0, 0, &[]);
    assert_eq!(
        t.hypercall_policy_call(pre(), &page).0,
        code::INVALID_PARTITION_STATE
    );
}

#[test]
fn refuses_partition_calls_with_the_status_of_their_reason() {
    let mut t = table(2);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    assert_eq!(
        PartitionCalls::create_partition(&mut t, pre()).0,
        Err(code::NO_RESOURCES)
    );
    assert_eq!(
        PartitionCalls::delete_partition(&mut t, pre(), 2).0,
        Err(code::INVALID_PARTITION_ID)
    );
    assert_eq!(
        PartitionCalls::get_property(&t, pre(), 1, TSC_OFFSET + 1),
        Err(code::UNKNOWN_PROPERTY)
    );
    assert_eq!(
        PartitionCalls::finalize_partition(&mut t, pre(), 1).0,
        Ok(())
    );
    assert_eq!(
        PartitionCalls::set_property(&mut t, pre(), 1, TSC_OFFSET, 7).0,
        Err(code::INVALID_PARTITION_STATE)
    );
}

#[test]
fn refuses_reps_with_the_status_of_their_reason() {
    let mut t = table(3);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    MemoryCalls::begin_reps(&mut t, pre());
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 0, 0x10, READ_WRITE, false).0,
        Ok(())
    );
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 0, 0x11, READ_WRITE, false).0,
        Err(code::OBJECT_IN_USE)
    );
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 1, 0x100, READ_WRITE, false).0,
        Err(code::ACCESS_DENIED)
    );
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 2, 1, 0x11, READ_WRITE, false).0,
        Err(code::INVALID_PARTITION_ID)
    );
    assert_eq!(
        MemoryCalls::protect_gpa(&mut t, pre(), 1, 1, READ_WRITE, false).0,
        Err(code::INVALID_PARAMETER)
    );
    assert_eq!(
        MemoryCalls::query_gpa(&t, pre(), 2, 0),
        Err(code::INVALID_PARTITION_ID)
    );
    assert_eq!(
        MemoryCalls::deposit(&mut t, pre(), 0x10).0,
        Err(code::OBJECT_IN_USE)
    );
    assert_eq!(
        MemoryCalls::deposit(&mut t, pre(), 0x100).0,
        Err(code::ACCESS_DENIED)
    );
    assert!(matches!(
        MemoryCalls::withdraw(&mut t, pre()).0,
        Ok(0x80..0x84)
    ));
    assert!(matches!(
        MemoryCalls::withdraw(&mut t, pre()).0,
        Ok(0x80..0x84)
    ));
    assert_eq!(
        MemoryCalls::withdraw(&mut t, pre()).0,
        Err(code::NO_RESOURCES)
    );
    MemoryCalls::end_reps(&mut t, pre());
    assert_eq!(
        PartitionCalls::delete_partition(&mut t, pre(), 1).0,
        Err(code::OBJECT_IN_USE)
    );
}

#[test]
fn passes_the_abi_access_rights_both_ways() {
    let mut t = table(2);
    assert_eq!(PartitionCalls::create_partition(&mut t, pre()).0, Ok(1));
    MemoryCalls::begin_reps(&mut t, pre());
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 5, 0x10, READ_EXECUTE, false).0,
        Ok(())
    );
    assert_eq!(
        MemoryCalls::query_gpa(&t, pre(), 1, 5),
        Ok(Some((0x10, READ_EXECUTE)))
    );
    assert_eq!(
        MemoryCalls::protect_gpa(&mut t, pre(), 1, 5, READ_WRITE, false).0,
        Ok(())
    );
    assert_eq!(
        MemoryCalls::query_gpa(&t, pre(), 1, 5),
        Ok(Some((0x10, READ_WRITE)))
    );
    assert_eq!(MemoryCalls::query_gpa(&t, pre(), 1, 6), Ok(None));
    MemoryCalls::end_reps(&mut t, pre());
}
