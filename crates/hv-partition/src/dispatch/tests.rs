// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_abi_verus::event::call_code::{ASSERT_INTERRUPT, ASSERT_VIRTUAL_INTERRUPT, TRANSLATE_GVA};
use hv_abi_verus::event::interrupt_type::{FIXED, NMI};
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_abi_verus::policy::call_code::{
    GET_SUPPORTED_CPUID, SET_HYPERCALL_POLICY, SET_MSR_POLICY, SET_VP_CPUID,
};
use hv_abi_verus::policy::cpuid_entry::SUBLEAF_SIGNIFICANT;
use hv_abi_verus::policy::{
    HYPERCALL_POLICY_MAX, MSR_POLICY_MAX, SET_CPUID_MAX, SUPPORTED_CPUID_MAX,
};
use hv_abi_verus::register::register_name;
use hv_abi_verus::vp::WakeSet;
use hv_abi_verus::vp::call_code::{
    CREATE_VP, DELETE_VP, GET_VP_REGISTERS, GET_VP_STATE, SET_VP_REGISTERS, SET_VP_STATE,
};
use hv_abi_verus::vp::state_type;
use hv_hypercall::handler::VpCalls;
use hv_hypercall::page::Page;
use hv_hypercall::vmcall::VmcallRegs;
use hv_mm::frames::Frames;
use hv_mm::region::{Region, RegionKind};
use hv_mm::table::FrameTable;

use super::*;
use crate::doubles::interrupt::{SCAN, Scan};
use crate::doubles::ports::{Cpus, Domain, RootMap, Space, ram};
use crate::doubles::vps::{Directory, HIDDEN_LEAF, INVALID, STATE_SIZE, reset_state};
use crate::partition::{APIC_FREQUENCY, TSC_OFFSET};
use crate::ports::interrupt::{Kind, Outcome, Request};
use crate::ports::vps::MAX_VPS;

type Table = Partitions<Space, Cpus, RootMap, Domain, Directory>;

/// A table with `capacity` slots, the root's included, over RAM at frames 0..0x100 and hv's memory
/// at 0x100..0x200, whose pool holds the root's deposits of frames 0x80..0x84, and whose root EPT's
/// root table is hv's frame 0x100. Its platform runs no stage B partitions, unlike hv's:
/// `table_with` builds one that does.
fn table(capacity: usize) -> Table {
    table_with(capacity, false)
}

/// The table that `table` builds, on a platform that runs stage B partitions if `apic`.
fn table_with(capacity: usize, apic: bool) -> Table {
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
        None,
        None,
        &[],
        2_000_000_000,
        apic,
    )
    .unwrap()
}

fn pre() -> Ghost<State> {
    Ghost::assume_new()
}

/// CreatePartition through the dispatcher's interface, with stage B's flag `apic`.
fn create(t: &mut Table, apic: bool) -> Result<u64, Status> {
    PartitionCalls::create_partition(t, pre(), apic).0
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

/// SET_VP_CPUID's input for VP `index` of child `p`: the count `count`, and `entries`, each a
/// leaf, a subleaf, the flags, EAX, and the reserved field.
fn vp_cpuid(p: u64, index: u32, count: u32, entries: &[(u32, u32, u32, u32, u32)]) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, p, 8);
    put(&mut page, 8, index.into(), 4);
    put(&mut page, 12, count.into(), 4);
    for (k, &(leaf, subleaf, flags, eax, reserved)) in entries.iter().enumerate() {
        for (off, value) in [
            (0, leaf),
            (4, subleaf),
            (8, flags),
            (12, eax),
            (28, reserved),
        ] {
            put(&mut page, 16 + 32 * k + off, value.into(), 4);
        }
    }
    page
}

/// GET_SUPPORTED_CPUID's input: the count `count`, the reserved field `reserved`, and `queries`,
/// each a leaf and a subleaf.
fn supported(count: u32, reserved: u32, queries: &[(u32, u32)]) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, count.into(), 4);
    put(&mut page, 4, reserved.into(), 4);
    for (k, &(leaf, subleaf)) in queries.iter().enumerate() {
        put(&mut page, 8 + 8 * k, leaf.into(), 4);
        put(&mut page, 12 + 8 * k, subleaf.into(), 4);
    }
    page
}

#[test]
fn create_vp_decodes_its_input_and_fails_with_the_status_of_its_reason() {
    let mut t = table(2);
    assert_eq!(create(&mut t, false), Ok(1));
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
    assert_eq!(create(&mut t, false), Ok(1));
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
        assert_eq!(t.assert_interrupt_call(pre(), ME, &page).0, status);
    }
}

#[test]
fn create_partition_refuses_the_stage_b_flag_on_a_platform_without_stage_b() {
    // One slot for a child: a child that the refused call made would hold ID 1 and the slot.
    let mut t = table(2);
    assert_eq!(create(&mut t, true), Err(code::INVALID_PARAMETER));
    assert_eq!(
        PartitionCalls::get_property(&t, pre(), 1, TSC_OFFSET),
        Err(code::INVALID_PARTITION_ID)
    );
    assert_eq!(create(&mut t, false), Ok(1));
}

#[test]
fn finalized_addressed_interrupts_return_success_without_writing_output() {
    for enabled in [false, true] {
        let mut t = table_with(2, true);
        assert_eq!(create(&mut t, true), Ok(1));
        let vp = create_vp(1, 0, 0, [0x30, 0x31]);
        assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
        if enabled {
            let mut s = t.directory().get_apic_state(1, 0);
            s[4] |= 1 << 8;
            t.directory().apic_states.insert((1, 0), s);
        }
        assert_eq!(
            PartitionCalls::finalize_partition(&mut t, pre(), 1).0,
            Ok(())
        );
        t.directory().running.insert((1, 0), 3);
        // A caller other than CPU 0, so that a hard-coded CPU can't pass.
        let caller = 1;
        let mut out = [0xff; PAGE_SIZE];
        for (kind, vector) in [(FIXED.0, 0x51), (NMI.0, 0)] {
            let page = interrupt(1, 0, kind, vector, 0);
            let regs = vmcall(ASSERT_INTERRUPT.0, false, 0, 0);
            let (st, len, ..) = t.vp_call(pre(), caller, regs, &page, &mut out);
            assert_eq!((st, len), (code::SUCCESS, 0));
        }
        assert_eq!(out, [0xff; PAGE_SIZE]);
        assert_eq!(t.directory().assert_cpus, [caller, caller]);
        let events = &t.directory().events[&(1, 0)];
        assert!(events.contains(&2));
        assert_eq!(events.contains(&0x51), enabled);
    }
}

#[test]
fn virtual_interrupts_reach_the_tables_method_and_return_its_wake_set() {
    let mut t = table_with(3, true);
    assert_eq!(create(&mut t, false), Ok(1));
    assert_eq!(create(&mut t, true), Ok(2));
    // A fixed interrupt with vector 0x40 to physical destination 7 of child `p`.
    let page = |p: u64| {
        let mut page = [0; PAGE_SIZE];
        page[0..8].copy_from_slice(&p.to_le_bytes());
        page[16..24].copy_from_slice(&7u64.to_le_bytes());
        page[24..28].copy_from_slice(&0x40u32.to_le_bytes());
        page
    };
    let regs = vmcall(ASSERT_VIRTUAL_INTERRUPT.0, false, 0, 0);
    let before = [0x5a; PAGE_SIZE];
    let mut out = before;
    // A caller other than CPU 0, so that a hard-coded CPU can't pass.
    let caller = 1;
    // Child 1 is a stage A one.
    let (st, len, ..) = t.vp_call(pre(), caller, regs, &page(1), &mut out);
    assert_eq!((st, len), (code::FEATURE_UNAVAILABLE, 0));
    assert_eq!(out, before);
    assert_eq!(
        PartitionCalls::finalize_partition(&mut t, pre(), 2).0,
        Ok(())
    );
    let mut wake = [0; 32];
    wake[3] = 0x81;
    SCAN.set(Some(Scan {
        child: 2,
        caller: u64::from(caller),
        request: Request {
            kind: Kind::Fixed,
            dest: 7,
            logical: false,
            vector: 0x40,
            level: false,
        },
        out: Outcome {
            wake: WakeSet(wake),
            empty_destination: false,
        },
    }));
    let (st, len, ..) = t.vp_call(pre(), caller, regs, &page(2), &mut out);
    assert!(SCAN.take().is_none());
    assert_eq!((st, len), (code::SUCCESS, 32));
    assert_eq!(out[..32], wake);
    assert_eq!(out[32..], before[32..]);
}

#[test]
fn set_msr_policy_reads_as_many_ranges_as_its_count_says() {
    let mut t = table(2);
    assert_eq!(create(&mut t, false), Ok(1));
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
    assert_eq!(create(&mut t, false), Ok(1));
    let cases = [
        (hypercall_policy(1, 0, 1, &[]), code::INVALID_PARAMETER),
        (
            hypercall_policy(1, HYPERCALL_POLICY_MAX + 1, 0, &[]),
            code::INVALID_PARAMETER,
        ),
        // hv has no fast path with hypercalls yet, so it takes no code.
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
fn set_vp_cpuid_refuses_malformed_or_duplicate_entries_and_features_that_hv_cannot_virtualize() {
    let mut t = table(2);
    assert_eq!(create(&mut t, false), Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    let ss = SUBLEAF_SIGNIFICANT;
    let two = [(7, 0, ss, 0, 0), (7, 1, ss, 5, 0)];
    let cases = [
        (
            vp_cpuid(1, 0, SET_CPUID_MAX + 1, &[]),
            code::INVALID_PARAMETER,
        ),
        (
            vp_cpuid(1, 0, 1, &[(1, 0, 2, 0, 0)]),
            code::INVALID_PARAMETER,
        ),
        (
            vp_cpuid(1, 0, 1, &[(1, 0, 0, 0, 1)]),
            code::INVALID_PARAMETER,
        ),
        (
            vp_cpuid(1, 0, 1, &[(1, 3, 0, 0, 0)]),
            code::INVALID_PARAMETER,
        ),
        (
            vp_cpuid(1, 0, 2, &[(7, 1, ss, 0, 0), (7, 1, ss, 5, 0)]),
            code::INVALID_PARAMETER,
        ),
        (
            vp_cpuid(1, 0, 2, &[(7, 0, 0, 0, 0), (7, 0, 0, 5, 0)]),
            code::INVALID_PARAMETER,
        ),
        (
            vp_cpuid(1, 0, 1, &[(HIDDEN_LEAF, 0, 0, 0, 0)]),
            code::CPUID_FEATURE_VALIDATION_ERROR,
        ),
        (
            vp_cpuid(1, 0, 1, &[(0xd, 0, ss, 1 << 17, 0)]),
            code::CPUID_XSAVE_FEATURE_VALIDATION_ERROR,
        ),
        (vp_cpuid(2, 0, 0, &[]), code::INVALID_PARTITION_ID),
        (vp_cpuid(1, 1, 0, &[]), code::INVALID_VP_INDEX),
        // The VP's first table takes a pool frame, and the pool has none.
        (vp_cpuid(1, 0, 2, &two), code::INSUFFICIENT_MEMORY),
    ];
    for (page, status) in cases {
        assert_eq!(t.cpuid_call(pre(), &page).0, status);
    }
    MemoryCalls::begin_reps(&mut t, pre());
    assert_eq!(MemoryCalls::deposit(&mut t, pre(), 0x50).0, Ok(()));
    MemoryCalls::end_reps(&mut t, pre());
    // Only as many entries as the count says are read.
    let malformed_third = [two[0], two[1], (1, 3, 0, 0, 1)];
    assert_eq!(
        t.cpuid_call(pre(), &vp_cpuid(1, 0, 2, &malformed_third)).0,
        code::SUCCESS
    );
    assert_eq!(
        PartitionCalls::finalize_partition(&mut t, pre(), 1).0,
        Ok(())
    );
    assert_eq!(
        t.cpuid_call(pre(), &vp_cpuid(1, 0, 0, &[])).0,
        code::INVALID_PARTITION_STATE
    );
}

#[test]
fn set_vp_cpuid_takes_the_tsc_deadline_mode_only_in_a_stage_b_child() {
    let mut t = table_with(3, true);
    assert_eq!(create(&mut t, false), Ok(1));
    assert_eq!(create(&mut t, true), Ok(2));
    MemoryCalls::begin_reps(&mut t, pre());
    for frame in 0x50..0x58 {
        assert_eq!(MemoryCalls::deposit(&mut t, pre(), frame).0, Ok(()));
    }
    MemoryCalls::end_reps(&mut t, pre());
    for (p, run_page) in [(1, [0x30, 0x31]), (2, [0x32, 0x33])] {
        let vp = create_vp(p, 0, 0, run_page);
        assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    }
    // A leaf 1 entry for every subleaf with ECX `ecx`, for VP 0 of child `p`.
    let leaf_1 = |p: u64, ecx: u32| {
        let mut page = vp_cpuid(p, 0, 1, &[(1, 0, 0, 0, 0)]);
        put(&mut page, 16 + 20, ecx.into(), 4);
        page
    };
    // CPUID.01H:ECX's TSC-deadline mode, which the VP port takes whatever the child's stage.
    let deadline = 1 << 24;
    let refused = t.cpuid_call(pre(), &leaf_1(1, deadline)).0;
    assert_eq!(refused, code::CPUID_FEATURE_VALIDATION_ERROR);
    assert!(!t.directory().cpuid.contains_key(&(1, 0)));
    assert_eq!(t.cpuid_call(pre(), &leaf_1(1, 0)).0, code::SUCCESS);
    assert_eq!(t.cpuid_call(pre(), &leaf_1(2, deadline)).0, code::SUCCESS);
    assert_eq!(
        t.directory().cpuid[&(2, 0)][&(1, None)],
        [0, 0, deadline, 0]
    );
}

#[test]
fn get_supported_cpuid_writes_16_bytes_of_results_per_query() {
    let t = table(1);
    let mut out = [0xff; PAGE_SIZE];
    for page in [
        supported(1, 1, &[]),
        supported(SUPPORTED_CPUID_MAX + 1, 0, &[]),
    ] {
        let (status, length, _) = t.supported_cpuid_call(pre(), &page, &mut out);
        assert_eq!((status, length), (code::INVALID_PARAMETER, 0));
    }
    let page = supported(2, 0, &[(7, 1), (0x4000_0000, 0), (3, 3)]);
    let (status, length, _) = t.supported_cpuid_call(pre(), &page, &mut out);
    assert_eq!((status, length), (code::SUCCESS, 32));
    // The double supports a leaf's own number and subleaf, and nothing in the hypervisor range.
    assert_eq!(out[..16], [7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    assert_eq!(out[16..32], [0; 16]);
    assert_eq!(out[32], 0xff);
}

/// The CPU that the tests' calls come from. The VPs that the tests run, run on CPU 3.
const ME: u32 = 0;

/// TRANSLATE_GVA's input for VP `index` of child `p`: the reserved field `reserved`, the checks
/// `flags`, and guest-virtual page `gva_page`.
fn translate(p: u64, index: u32, reserved: u32, flags: u64, gva_page: u64) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, p, 8);
    put(&mut page, 8, index.into(), 4);
    put(&mut page, 12, reserved.into(), 4);
    put(&mut page, 16, flags, 8);
    put(&mut page, 24, gva_page, 8);
    page
}

/// A table with child 1, finalized if `finalized`, and its VP 0.
fn child_with_vp(finalized: bool) -> Table {
    let mut t = table(2);
    assert_eq!(create(&mut t, false), Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    if finalized {
        let r = PartitionCalls::finalize_partition(&mut t, pre(), 1).0;
        assert_eq!(r, Ok(()));
    }
    t
}

#[test]
fn delete_vp_takes_a_64_bit_index_and_fails_on_a_running_vp() {
    let mut t = child_with_vp(true);
    let call = |t: &mut Table, p, index| t.delete_vp_call(pre(), ME, p, index).0;
    assert_eq!(call(&mut t, 2, 0), code::INVALID_PARTITION_ID);
    for index in [1, MAX_VPS.into(), 1 << 32, u64::MAX] {
        assert_eq!(call(&mut t, 1, index), code::INVALID_VP_INDEX);
    }
    t.directory().running.insert((1, 0), 3);
    assert_eq!(call(&mut t, 1, 0), code::INVALID_VP_STATE);
    t.directory().running.clear();
    assert_eq!(call(&mut t, 1, 0), code::SUCCESS);
    assert_eq!(call(&mut t, 1, 0), code::INVALID_VP_INDEX);
}

#[test]
fn translate_gva_writes_its_result_and_refuses_reserved_bits() {
    let mut t = child_with_vp(true);
    let mut out = [0xff; PAGE_SIZE];
    let cases = [
        (translate(1, 0, 1, 0b1011, 5), code::INVALID_PARAMETER),
        (translate(1, 0, 0, 1 << 4, 5), code::INVALID_PARAMETER),
        (translate(1, 0, 0, 1 << 63, 5), code::INVALID_PARAMETER),
        (translate(2, 0, 0, 0b1011, 5), code::INVALID_PARTITION_ID),
        (translate(1, 1, 0, 0b1011, 5), code::INVALID_VP_INDEX),
    ];
    for (page, status) in cases {
        let (st, length, ..) = t.translate_gva_call(pre(), ME, &page, &mut out);
        assert_eq!((st, length), (status, 0));
    }
    // The double maps guest-virtual page 5 to guest-physical page 0x105.
    let page = translate(1, 0, 0, 0b1011, 5);
    let (st, length, ..) = t.translate_gva_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 16));
    assert_eq!(out[..16], [0, 0, 0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 0, 0, 0, 0]);
    // A failed walk is still a successful call.
    let page = translate(1, 0, 0, 0, 0x1000);
    let (st, length, ..) = t.translate_gva_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 16));
    assert_eq!(out[..16], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    // A register page with a reserved dirty bit fails the call, which leaves the page as it was.
    let mut registers = [0; PAGE_SIZE];
    put(&mut registers, 4, 1 << 5, 4);
    t.directory()
        .register_pages
        .get_mut()
        .insert((1, 0), registers);
    let (st, length, ..) = t.translate_gva_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::INVALID_PARAMETER, 0));
    assert_eq!(t.directory().register_pages.borrow()[&(1, 0)], registers);
    t.directory().running.insert((1, 0), 3);
    let (st, length, ..) = t.translate_gva_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::INVALID_VP_STATE, 0));
}

/// GET_VP_REGISTERS' input for VP `index` of child `p`: the count `count`, and `names`.
fn get_registers(p: u64, index: u32, count: u32, names: &[u32]) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, p, 8);
    put(&mut page, 8, index.into(), 4);
    put(&mut page, 12, count.into(), 4);
    for (k, &name) in names.iter().enumerate() {
        put(&mut page, 16 + 4 * k, name.into(), 4);
    }
    page
}

#[test]
fn get_vp_registers_writes_16_bytes_per_name_from_the_register_page() {
    let mut t = child_with_vp(true);
    let (rax, rip) = (register_name::RAX.0, register_name::RIP.0);
    // The register page's dirty general registers give RAX.
    let mut registers = [0; PAGE_SIZE];
    put(&mut registers, 4, 1, 4);
    put(&mut registers, 8, 7, 8);
    t.directory()
        .register_pages
        .get_mut()
        .insert((1, 0), registers);
    let mut out = [0xff; PAGE_SIZE];
    let page = get_registers(1, 0, 2, &[rip, rax, rip]);
    let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 32));
    assert_eq!(out[..16], 0xfff0u128.to_le_bytes());
    assert_eq!(out[16..32], 7u128.to_le_bytes());
    assert_eq!(out[32], 0xff);
    let cases = [
        (get_registers(1, 0, 257, &[]), code::INVALID_PARAMETER),
        (
            get_registers(1, 0, 2, &[rip, 0x0009_9999]),
            code::UNKNOWN_REGISTER_NAME,
        ),
        (get_registers(2, 0, 1, &[rip]), code::INVALID_PARTITION_ID),
        (get_registers(1, 1, 1, &[rip]), code::INVALID_VP_INDEX),
    ];
    for (page, status) in cases {
        let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
        assert_eq!((st, length), (status, 0));
    }
    // A reserved dirty bit, and a VP that runs.
    put(&mut registers, 4, 1 << 5, 4);
    t.directory()
        .register_pages
        .get_mut()
        .insert((1, 0), registers);
    let page = get_registers(1, 0, 1, &[rip]);
    let (st, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
    assert_eq!(st, code::INVALID_PARAMETER);
    t.directory().running.insert((1, 0), 3);
    let (st, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
    assert_eq!(st, code::INVALID_VP_STATE);
}

#[test]
fn get_vp_registers_names_the_hypercall_pages_registers_only_while_hv_keeps_the_page() {
    let mut t = child_with_vp(true);
    let (hypercall, guest_os_id) = (register_name::HYPERCALL.0, register_name::GUEST_OS_ID.0);
    let page = get_registers(1, 0, 2, &[guest_os_id, hypercall]);
    let mut out = [0xff; PAGE_SIZE];
    let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::UNKNOWN_REGISTER_NAME, 0));
    let directory = t.directory();
    directory
        .msr_policies
        .insert(1, [(0x4000_0000, 0x4000_0001)].into());
    directory
        .page_msrs
        .insert(1, (0x8100_0000_0000_0000, 0x1001));
    let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 32));
    assert_eq!(out[..16], 0x8100_0000_0000_0000u128.to_le_bytes());
    assert_eq!(out[16..32], 0x1001u128.to_le_bytes());
}

#[test]
fn get_vp_registers_names_the_apic_registers_and_the_pic_origin_only_for_a_stage_b_child() {
    let (base, id) = (register_name::APIC_BASE.0, register_name::INITIAL_APIC_ID.0);
    let origin = register_name::PENDING_INTERRUPTION_ORIGIN.0;
    let mut out = [0xff; PAGE_SIZE];
    let mut t = child_with_vp(false);
    for name in [id, base, origin] {
        let page = get_registers(1, 0, 1, &[name]);
        let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
        assert_eq!((st, length), (code::UNKNOWN_REGISTER_NAME, 0));
    }
    // A stage B child's VP 0 starts with the BSP's IA32_APIC_BASE and ID 0, which its APIC side
    // holds, and owes no PIC delivery.
    let page = get_registers(1, 0, 3, &[id, base, origin]);
    let mut t = table_with(2, true);
    assert_eq!(create(&mut t, true), Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 48));
    assert_eq!(out[..16], 0u128.to_le_bytes());
    assert_eq!(out[16..32], 0xfee0_0900u128.to_le_bytes());
    assert_eq!(out[32..48], 0u128.to_le_bytes());
}

/// SET_VP_REGISTERS' input for VP `index` of child `p`: the count `count`, and `assocs`, each a
/// name, a value, and the reserved field at offset 8 of its `RegisterAssoc`.
fn set_registers(p: u64, index: u32, count: u32, assocs: &[(u32, u128, u32)]) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, p, 8);
    put(&mut page, 8, index.into(), 4);
    put(&mut page, 12, count.into(), 4);
    for (k, &(name, value, reserved)) in assocs.iter().enumerate() {
        let off = 16 + 32 * k;
        put(&mut page, off, name.into(), 4);
        put(&mut page, off + 8, reserved.into(), 4);
        page[off + 16..off + 32].copy_from_slice(&value.to_le_bytes());
    }
    page
}

#[test]
fn the_register_calls_take_the_latched_init_and_sipi_of_a_stage_b_childs_vp_only() {
    let latched = register_name::LATCHED_INIT_SIPI.0;
    let activity = register_name::INTERNAL_ACTIVITY_STATE.0;
    let get = get_registers(1, 0, 1, &[latched]);
    let both = (latched, 0x9a03, 0);
    let mut out = [0xff; PAGE_SIZE];
    let mut t = child_with_vp(false);
    let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &get, &mut out);
    assert_eq!((st, length), (code::UNKNOWN_REGISTER_NAME, 0));
    let set = set_registers(1, 0, 1, &[both]);
    let st = t.set_vp_registers_call(pre(), ME, &set).0;
    assert_eq!(st, code::UNKNOWN_REGISTER_NAME);
    let mut t = table_with(2, true);
    assert_eq!(create(&mut t, true), Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    // The activity's pair clears the latches, so only a pair after it restores them.
    for (pairs, value) in [
        ([both, (activity, 1, 0)], 0),
        ([(activity, 1, 0), both], 0x9a03),
    ] {
        let set = set_registers(1, 0, 2, &pairs);
        assert_eq!(t.set_vp_registers_call(pre(), ME, &set).0, code::SUCCESS);
        let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &get, &mut out);
        assert_eq!((st, length), (code::SUCCESS, 16));
        assert_eq!(out[..16], u128::to_le_bytes(value));
    }
    // A vector without a SIPI fails the call.
    let set = set_registers(1, 0, 1, &[(latched, 0x9a01, 0)]);
    let st = t.set_vp_registers_call(pre(), ME, &set).0;
    assert_eq!(st, code::INVALID_REGISTER_VALUE);
}

#[test]
fn set_vp_registers_takes_the_last_value_per_name_and_checks_every_value_first() {
    let mut t = child_with_vp(true);
    let (rax, rbx) = (register_name::RAX.0, register_name::RBX.0);
    let page = set_registers(1, 0, 3, &[(rax, 1, 0), (rbx, 2, 0), (rax, 3, 0)]);
    assert_eq!(t.set_vp_registers_call(pre(), ME, &page).0, code::SUCCESS);
    let regs = &t.directory().regs[&(1, 0)];
    assert_eq!((regs[&rax], regs[&rbx]), (3, 2));
    let cases = [
        (set_registers(1, 0, 128, &[]), code::INVALID_PARAMETER),
        (
            set_registers(1, 0, 1, &[(rax, 4, 1)]),
            code::INVALID_PARAMETER,
        ),
        (
            set_registers(1, 0, 2, &[(rax, 4, 0), (0x0009_9999, 0, 0)]),
            code::UNKNOWN_REGISTER_NAME,
        ),
        (
            set_registers(
                1,
                0,
                1,
                &[(register_name::PENDING_INTERRUPTION_ORIGIN.0, 0, 0)],
            ),
            code::UNKNOWN_REGISTER_NAME,
        ),
        (
            set_registers(2, 0, 1, &[(rax, 4, 0)]),
            code::INVALID_PARTITION_ID,
        ),
        (
            set_registers(1, 1, 1, &[(rax, 4, 0)]),
            code::INVALID_VP_INDEX,
        ),
        (
            set_registers(1, 0, 2, &[(rbx, 5, 0), (rax, INVALID, 0)]),
            code::INVALID_REGISTER_VALUE,
        ),
    ];
    for (page, status) in cases {
        assert_eq!(t.set_vp_registers_call(pre(), ME, &page).0, status);
    }
    let regs = &t.directory().regs[&(1, 0)];
    assert_eq!((regs[&rax], regs[&rbx]), (3, 2));
    t.directory().running.insert((1, 0), 3);
    let page = set_registers(1, 0, 1, &[(rax, 4, 0)]);
    assert_eq!(
        t.set_vp_registers_call(pre(), ME, &page).0,
        code::INVALID_VP_STATE
    );
}

#[test]
fn set_vp_registers_names_the_hypercall_pages_registers_only_while_hv_keeps_the_page() {
    let mut t = child_with_vp(true);
    let (hypercall, guest_os_id) = (register_name::HYPERCALL.0, register_name::GUEST_OS_ID.0);
    let page = set_registers(
        1,
        0,
        2,
        &[
            (guest_os_id, 0x8100_0000_0000_0000, 0),
            (hypercall, 0x1000, 0),
        ],
    );
    assert_eq!(
        t.set_vp_registers_call(pre(), ME, &page).0,
        code::UNKNOWN_REGISTER_NAME
    );
    t.directory()
        .msr_policies
        .insert(1, [(0x4000_0000, 0x4000_0001)].into());
    assert_eq!(t.set_vp_registers_call(pre(), ME, &page).0, code::SUCCESS);
    assert_eq!(t.directory().page_msrs[&1], (0x8100_0000_0000_0000, 0x1000));
    let page = set_registers(1, 0, 1, &[(hypercall, 0x1004, 0)]);
    assert_eq!(
        t.set_vp_registers_call(pre(), ME, &page).0,
        code::INVALID_REGISTER_VALUE
    );
    assert_eq!(t.directory().page_msrs[&1], (0x8100_0000_0000_0000, 0x1000));
}

#[test]
fn get_and_set_vp_registers_name_the_reference_tsc_msr_only_while_hv_keeps_its_page() {
    let mut t = child_with_vp(true);
    let reference_tsc = register_name::REFERENCE_TSC.0;
    let get = get_registers(1, 0, 1, &[reference_tsc]);
    let set = set_registers(1, 0, 1, &[(reference_tsc, 0x5000, 0)]);
    let mut out = [0xff; PAGE_SIZE];
    // The hypercall page's MSRs don't keep the page, nor does the reference TSC MSR alone.
    for ranges in [[(0x4000_0000, 0x4000_0001)], [(0x4000_0021, 0x4000_0021)]] {
        t.directory().msr_policies.insert(1, ranges.into());
        let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &get, &mut out);
        assert_eq!((st, length), (code::UNKNOWN_REGISTER_NAME, 0));
        let st = t.set_vp_registers_call(pre(), ME, &set).0;
        assert_eq!(st, code::UNKNOWN_REGISTER_NAME);
    }
    let directory = t.directory();
    directory
        .msr_policies
        .insert(1, [(0x4000_0020, 0x4000_0021)].into());
    directory.tsc_page_msrs.insert(1, 0x5001);
    let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &get, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 16));
    assert_eq!(out[..16], 0x5001u128.to_le_bytes());
    assert_eq!(t.set_vp_registers_call(pre(), ME, &set).0, code::SUCCESS);
    assert_eq!(t.directory().tsc_page_msrs[&1], 0x5000);
    // Bits 11:1 are reserved.
    let set = set_registers(1, 0, 1, &[(reference_tsc, 0x5800, 0)]);
    let st = t.set_vp_registers_call(pre(), ME, &set).0;
    assert_eq!(st, code::INVALID_REGISTER_VALUE);
    assert_eq!(t.directory().tsc_page_msrs[&1], 0x5000);
}

#[test]
fn set_vp_registers_writes_the_tsc_offset_in_one_write_with_the_synthetic_msrs() {
    let (tsc, guest_os_id, reference_tsc) = (
        register_name::TSC.0,
        register_name::GUEST_OS_ID.0,
        register_name::REFERENCE_TSC.0,
    );
    let both = set_registers(
        1,
        0,
        3,
        &[
            (tsc, 1500, 0),
            (guest_os_id, 0x8100_0000_0000_0000, 0),
            (reference_tsc, 0x5000, 0),
        ],
    );
    let alone = set_registers(1, 0, 1, &[(tsc, 1700, 0)]);
    for stage_b in [false, true] {
        let mut t = table_with(2, true);
        assert_eq!(create(&mut t, stage_b), Ok(1));
        let vp = create_vp(1, 0, 0, [0x30, 0x31]);
        assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
        let r = PartitionCalls::finalize_partition(&mut t, pre(), 1).0;
        assert_eq!(r, Ok(()));
        let ranges = [(0x4000_0000, 0x4000_0001), (0x4000_0020, 0x4000_0021)];
        t.directory().msr_policies.insert(1, ranges.into());
        t.directory().tsc = 1000;
        t.directory().word_writes.clear();
        assert_eq!(t.set_vp_registers_call(pre(), ME, &both).0, code::SUCCESS);
        assert_eq!(t.set_vp_registers_call(pre(), ME, &alone).0, code::SUCCESS);
        // The dispatches read them without the lock, so the offset goes in the MSRs' write.
        assert_eq!(
            t.directory().word_writes,
            [
                (1, Some(500), Some((0x8100_0000_0000_0000, 0, 0x5000))),
                (1, Some(700), None)
            ]
        );
    }
}

#[test]
fn set_vp_registers_takes_initial_apic_id_for_a_stage_b_child_in_setup_only() {
    let (rax, cr8, id) = (
        register_name::RAX.0,
        register_name::CR8.0,
        register_name::INITIAL_APIC_ID.0,
    );
    let page = set_registers(1, 0, 2, &[(rax, 7, 0), (id, 3, 0)]);
    let mut t = child_with_vp(false);
    assert_eq!(
        t.set_vp_registers_call(pre(), ME, &page).0,
        code::UNKNOWN_REGISTER_NAME
    );
    let mut t = table_with(2, true);
    assert_eq!(create(&mut t, true), Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    assert_eq!(t.set_vp_registers_call(pre(), ME, &page).0, code::SUCCESS);
    // The APIC side refuses a CR8 above 0Fh, and the double a dirty XMM0 of all ones from the
    // register page; a reserved dirty bit fails the call first. Each leaves the VP as it was.
    let cr8_page = set_registers(1, 0, 2, &[(rax, 8, 0), (cr8, 0x10, 0)]);
    assert_eq!(
        t.set_vp_registers_call(pre(), ME, &cr8_page).0,
        code::INVALID_REGISTER_VALUE
    );
    let rax_page = set_registers(1, 0, 1, &[(rax, 9, 0)]);
    let mut registers = [0; PAGE_SIZE];
    put(&mut registers, 4, 1 << 2, 4);
    registers[160..176].copy_from_slice(&INVALID.to_le_bytes());
    t.directory()
        .register_pages
        .get_mut()
        .insert((1, 0), registers);
    assert_eq!(
        t.set_vp_registers_call(pre(), ME, &rax_page).0,
        code::INVALID_REGISTER_VALUE
    );
    put(&mut registers, 4, 1 << 2 | 1 << 5, 4);
    t.directory()
        .register_pages
        .get_mut()
        .insert((1, 0), registers);
    assert_eq!(
        t.set_vp_registers_call(pre(), ME, &rax_page).0,
        code::INVALID_PARAMETER
    );
    t.directory().register_pages.get_mut().clear();
    // Once the child is finalized, the ID fails the call, which writes nothing.
    let r = PartitionCalls::finalize_partition(&mut t, pre(), 1).0;
    assert_eq!(r, Ok(()));
    let late = set_registers(1, 0, 2, &[(rax, 6, 0), (id, 4, 0)]);
    assert_eq!(
        t.set_vp_registers_call(pre(), ME, &late).0,
        code::INVALID_PARTITION_STATE
    );
    let mut out = [0xff; PAGE_SIZE];
    let get = get_registers(1, 0, 2, &[id, rax]);
    let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &get, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 32));
    assert_eq!(out[..16], 3u128.to_le_bytes());
    assert_eq!(out[16..32], 7u128.to_le_bytes());
}

#[test]
fn set_vp_registers_takes_a_stage_b_vps_pic_origin_after_its_pending_interruption() {
    let (pending, origin) = (
        register_name::PENDING_INTERRUPTION.0,
        register_name::PENDING_INTERRUPTION_ORIGIN.0,
    );
    let mut t = table_with(2, true);
    assert_eq!(create(&mut t, true), Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    // A 1 needs an external interrupt pending at its turn: before the pending interruption, on a
    // VP that owes nothing, it fails the call, which writes nothing; after it, the call restores
    // the PIC's delivery that a save read.
    let page = get_registers(1, 0, 2, &[pending, origin]);
    let mut out = [0xff; PAGE_SIZE];
    for (pairs, status, read) in [
        (
            [(origin, 1, 0), (pending, 0x30_0001, 0)],
            code::INVALID_REGISTER_VALUE,
            (0, 0),
        ),
        (
            [(pending, 0x30_0001, 0), (origin, 1, 0)],
            code::SUCCESS,
            (0x30_0001, 1),
        ),
    ] {
        let set = set_registers(1, 0, 2, &pairs);
        assert_eq!(t.set_vp_registers_call(pre(), ME, &set).0, status);
        let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
        assert_eq!((st, length), (code::SUCCESS, 32));
        assert_eq!(out[..16], u128::to_le_bytes(read.0));
        assert_eq!(out[16..32], u128::to_le_bytes(read.1));
    }
}

#[test]
fn the_register_calls_take_the_held_events_of_a_stage_a_childs_vp_only() {
    let (low, high) = (register_name::HELD_EVENTS0.0, register_name::HELD_EVENTS1.0);
    let mut out = [0xff; PAGE_SIZE];
    let mut t = child_with_vp(false);
    for event in [
        interrupt(1, 0, NMI.0, 0, 0),
        interrupt(1, 0, FIXED.0, 0x90, 0),
    ] {
        assert_eq!(t.assert_interrupt_call(pre(), ME, &event).0, code::SUCCESS);
    }
    let get = get_registers(1, 0, 2, &[low, high]);
    let set = set_registers(1, 0, 2, &[(high, 0, 0), (low, 1 << 0x41, 0)]);
    for events in [[1u128 << 2, 1 << 0x10], [1 << 0x41, 0]] {
        let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &get, &mut out);
        assert_eq!((st, length), (code::SUCCESS, 32));
        assert_eq!(out[..16], events[0].to_le_bytes());
        assert_eq!(out[16..32], events[1].to_le_bytes());
        assert_eq!(t.set_vp_registers_call(pre(), ME, &set).0, code::SUCCESS);
    }
    let mut t = table_with(2, true);
    assert_eq!(create(&mut t, true), Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &get, &mut out);
    assert_eq!((st, length), (code::UNKNOWN_REGISTER_NAME, 0));
    let st = t.set_vp_registers_call(pre(), ME, &set).0;
    assert_eq!(st, code::UNKNOWN_REGISTER_NAME);
}

/// The VMCALL registers of a call with code `code`, fast if `fast`, and RDX and R8 `rdx` and `r8`.
fn vmcall(code: u16, fast: bool, rdx: u64, r8: u64) -> VmcallRegs {
    let fast = if fast { 1 << 16 } else { 0 };
    VmcallRegs {
        rcx: u64::from(code) | fast,
        rdx,
        r8,
        ss_attributes: 0,
    }
}

#[test]
fn vp_calls_reach_their_adapters_by_call_code() {
    let mut t = table(2);
    assert_eq!(create(&mut t, false), Ok(1));
    let mut out = [0xff; PAGE_SIZE];
    let mut call = |t: &mut Table, regs: VmcallRegs, input: &Page| {
        let (st, length, ..) = t.vp_call(pre(), ME, regs, input, &mut out);
        (st, length)
    };
    let none = [0; PAGE_SIZE];
    let ok = (code::SUCCESS, 0);
    let page = msr_policy(1, 0, 0, &[]);
    assert_eq!(
        call(&mut t, vmcall(SET_MSR_POLICY.0, false, 0, 0), &page),
        ok
    );
    let page = hypercall_policy(1, 0, 0, &[]);
    assert_eq!(
        call(&mut t, vmcall(SET_HYPERCALL_POLICY.0, false, 0, 0), &page),
        ok
    );
    // SET_MSR_POLICY takes these two ranges, but SET_HYPERCALL_POLICY reads two call codes, and hv
    // has no fast path with hypercalls yet to take them.
    let page = msr_policy(1, 2, 0, &[(0x174, 0x176), (0xc000_0080, 0xc000_0080)]);
    let invalid = (code::INVALID_PARAMETER, 0);
    assert_eq!(
        call(&mut t, vmcall(SET_HYPERCALL_POLICY.0, false, 0, 0), &page),
        invalid
    );
    let page = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(call(&mut t, vmcall(CREATE_VP.0, false, 0, 0), &page), ok);
    let page = vp_cpuid(1, 0, 1, &[(HIDDEN_LEAF, 0, 0, 0, 0)]);
    let refused = (code::CPUID_FEATURE_VALIDATION_ERROR, 0);
    assert_eq!(
        call(&mut t, vmcall(SET_VP_CPUID.0, false, 0, 0), &page),
        refused
    );
    let page = interrupt(1, 0, NMI.0, 0, 0);
    assert_eq!(
        call(&mut t, vmcall(ASSERT_INTERRUPT.0, false, 0, 0), &page),
        ok
    );
    let rip = register_name::RIP.0;
    let page = set_registers(1, 0, 1, &[(rip, 0x1000, 0)]);
    assert_eq!(
        call(&mut t, vmcall(SET_VP_REGISTERS.0, false, 0, 0), &page),
        ok
    );
    let page = get_registers(1, 0, 1, &[rip]);
    let read = (code::SUCCESS, 16);
    assert_eq!(
        call(&mut t, vmcall(GET_VP_REGISTERS.0, false, 0, 0), &page),
        read
    );
    // The state calls. GET_VP_STATE reports the state's size, in 8 bytes, even with no pages to
    // hold the state, and writes the state to its first page.
    let xsave = state_type::XSAVE.0;
    let size = (STATE_SIZE as u64).to_le_bytes();
    let mut sized = [0xff; PAGE_SIZE];
    let page = state(1, 0, xsave, 0, 0, &[]);
    let regs = vmcall(GET_VP_STATE.0, false, 0, 0);
    let (st, length, ..) = t.vp_call(pre(), ME, regs, &page, &mut sized);
    assert_eq!(
        (st, length, sized[..8] == size),
        (code::INSUFFICIENT_BUFFER, 8, true)
    );
    let mut sized = [0xff; PAGE_SIZE];
    let page = state(1, 0, xsave, 1, 0, &[0x40]);
    let regs = vmcall(GET_VP_STATE.0, false, 0, 0);
    let (st, length, ..) = t.vp_call(pre(), ME, regs, &page, &mut sized);
    assert_eq!((st, length, sized[..8] == size), (code::SUCCESS, 8, true));
    // SET_VP_STATE takes the area back from that page, with XMM0 changed, and has no output.
    let mut area = t.directory().root.borrow()[&0x40];
    area[160..176].copy_from_slice(&3u128.to_le_bytes());
    t.directory().root.borrow_mut().insert(0x40, area);
    assert_eq!(call(&mut t, vmcall(SET_VP_STATE.0, false, 0, 0), &page), ok);
    assert_eq!(t.directory().regs[&(1, 0)][&register_name::XMM0.0], 3);
    let page = translate(1, 0, 0, 0, 5);
    assert_eq!(
        call(&mut t, vmcall(TRANSLATE_GVA.0, false, 0, 0), &page),
        read
    );
    let page = supported(1, 0, &[(7, 0)]);
    assert_eq!(
        call(&mut t, vmcall(GET_SUPPORTED_CPUID.0, false, 0, 0), &page),
        read
    );
    assert_eq!(call(&mut t, vmcall(DELETE_VP.0, true, 1, 0), &none), ok);
    let gone = (code::INVALID_VP_INDEX, 0);
    assert_eq!(call(&mut t, vmcall(DELETE_VP.0, true, 1, 0), &none), gone);
}

#[test]
fn refuses_partition_calls_with_the_status_of_their_reason() {
    let mut t = table(2);
    assert_eq!(create(&mut t, false), Ok(1));
    assert_eq!(create(&mut t, false), Err(code::NO_RESOURCES));
    assert_eq!(
        PartitionCalls::delete_partition(&mut t, pre(), 2).0,
        Err(code::INVALID_PARTITION_ID)
    );
    assert_eq!(
        PartitionCalls::get_property(&t, pre(), 1, TSC_OFFSET + 1),
        Err(code::UNKNOWN_PROPERTY)
    );
    assert_eq!(
        PartitionCalls::set_property(&mut t, pre(), 1, APIC_FREQUENCY, 1).0,
        Err(code::FEATURE_UNAVAILABLE)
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
    assert_eq!(create(&mut t, false), Ok(1));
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
    assert_eq!(create(&mut t, false), Ok(1));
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

/// GET_VP_STATE's and SET_VP_STATE's input for VP `index` of child `p`: the state type `kind`, the
/// count `count`, the reserved field `reserved`, and the pages `pages`.
fn state(p: u64, index: u32, kind: u32, count: u32, reserved: u32, pages: &[u64]) -> Page {
    let mut page = [0; PAGE_SIZE];
    put(&mut page, 0, p, 8);
    put(&mut page, 8, index.into(), 4);
    put(&mut page, 12, kind.into(), 4);
    put(&mut page, 16, count.into(), 4);
    put(&mut page, 20, reserved.into(), 4);
    for (k, &frame) in pages.iter().enumerate() {
        put(&mut page, 24 + 8 * k, frame, 8);
    }
    page
}

#[test]
fn get_vp_state_reports_the_size_even_when_the_pages_cannot_hold_the_state() {
    let mut t = child_with_vp(true);
    let (xsave, apic) = (state_type::XSAVE.0, state_type::APIC.0);
    let size = (STATE_SIZE as u64).to_le_bytes();
    let mut out = [0xff; PAGE_SIZE];
    // A VMM asks for the size with no pages.
    let page = state(1, 0, xsave, 0, 0, &[]);
    let (st, length, ..) = t.get_vp_state_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::INSUFFICIENT_BUFFER, 8));
    assert_eq!(out[..8], size);
    let mut out = [0xff; PAGE_SIZE];
    let page = state(1, 0, xsave, 2, 0, &[0x40, 0x41]);
    let (st, length, ..) = t.get_vp_state_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 8));
    assert_eq!(out[..8], size);
    assert_eq!(out[8], 0xff);
    let first = t.directory().root.borrow()[&0x40];
    assert_eq!(first[..STATE_SIZE], reset_state()[..]);
    let cases = [
        (state(1, 0, xsave, 1, 1, &[0x40]), code::INVALID_PARAMETER),
        (state(1, 0, 3, 1, 0, &[0x40]), code::INVALID_PARAMETER),
        (state(1, 0, xsave, 510, 0, &[]), code::INVALID_PARAMETER),
        (state(1, 0, apic, 1, 0, &[0x40]), code::FEATURE_UNAVAILABLE),
        (
            state(1, 0, xsave, 2, 0, &[0x40, 0x150]),
            code::ACCESS_DENIED,
        ),
        (state(2, 0, xsave, 0, 0, &[]), code::INVALID_PARTITION_ID),
        (state(1, 1, xsave, 0, 0, &[]), code::INVALID_VP_INDEX),
    ];
    for (page, status) in cases {
        let (st, length, ..) = t.get_vp_state_call(pre(), ME, &page, &mut out);
        assert_eq!((st, length), (status, 0));
    }
    // A VP that runs fails as the call's validity says, whatever the pages.
    t.directory().running.insert((1, 0), 3);
    let page = state(1, 0, xsave, 0, 0, &[]);
    let (st, length, ..) = t.get_vp_state_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::INVALID_VP_STATE, 0));
}

#[test]
fn set_vp_state_takes_an_area_that_the_vp_can_take_from_the_first_page() {
    let mut t = child_with_vp(true);
    let xsave = state_type::XSAVE.0;
    let mut area = [0; PAGE_SIZE];
    area[..STATE_SIZE].copy_from_slice(&reset_state());
    area[160..176].copy_from_slice(&3u128.to_le_bytes());
    t.directory().root.borrow_mut().insert(0x40, area);
    let page = state(1, 0, xsave, 1, 0, &[0x40]);
    assert_eq!(t.set_vp_state_call(pre(), ME, &page).0, code::SUCCESS);
    assert_eq!(t.directory().regs[&(1, 0)][&register_name::XMM0.0], 3);
    // A copy that the VP can't take, pages that can't hold the state, and the header's checks.
    area[520] = 0;
    t.directory().root.borrow_mut().insert(0x41, area);
    let cases = [
        (state(1, 0, xsave, 1, 0, &[0x41]), code::INVALID_PARAMETER),
        (state(1, 0, xsave, 0, 0, &[]), code::INSUFFICIENT_BUFFER),
        (state(1, 0, xsave, 1, 0, &[0x150]), code::ACCESS_DENIED),
        (
            state(2, 0, xsave, 1, 0, &[0x40]),
            code::INVALID_PARTITION_ID,
        ),
    ];
    for (page, status) in cases {
        assert_eq!(t.set_vp_state_call(pre(), ME, &page).0, status);
    }
    t.directory().running.insert((1, 0), 3);
    let page = state(1, 0, xsave, 0, 0, &[]);
    assert_eq!(
        t.set_vp_state_call(pre(), ME, &page).0,
        code::INVALID_VP_STATE
    );
}

#[test]
fn a_stage_b_vps_xsave_state_goes_both_ways_as_a_stage_a_vps() {
    let mut t = table_with(2, true);
    assert_eq!(create(&mut t, true), Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    let r = PartitionCalls::finalize_partition(&mut t, pre(), 1).0;
    assert_eq!(r, Ok(()));
    // CR8 goes to the VP's APIC side.
    let cr8 = register_name::CR8.0;
    let page = set_registers(1, 0, 1, &[(cr8, 3, 0)]);
    assert_eq!(t.set_vp_registers_call(pre(), ME, &page).0, code::SUCCESS);
    let xsave = state_type::XSAVE.0;
    let mut area = [0; PAGE_SIZE];
    area[..STATE_SIZE].copy_from_slice(&reset_state());
    area[160..176].copy_from_slice(&5u128.to_le_bytes());
    t.directory().root.borrow_mut().insert(0x40, area);
    let page = state(1, 0, xsave, 1, 0, &[0x40]);
    assert_eq!(t.set_vp_state_call(pre(), ME, &page).0, code::SUCCESS);
    assert_eq!(t.directory().regs[&(1, 0)][&register_name::XMM0.0], 5);
    let mut out = [0xff; PAGE_SIZE];
    let page = state(1, 0, xsave, 1, 0, &[0x41]);
    let (st, length, ..) = t.get_vp_state_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 8));
    assert_eq!(
        t.directory().root.borrow()[&0x41][160..176],
        5u128.to_le_bytes()
    );
    // The write leaves the registers that the VP's APIC side holds.
    let page = get_registers(1, 0, 2, &[register_name::APIC_BASE.0, cr8]);
    let (st, length, ..) = t.get_vp_registers_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 32));
    assert_eq!(out[..16], 0xfee0_0900u128.to_le_bytes());
    assert_eq!(out[16..32], 3u128.to_le_bytes());
}

#[test]
fn a_stage_b_vps_apic_state_goes_both_ways_in_setup_and_after_finalization() {
    let mut t = table_with(2, true);
    assert_eq!(create(&mut t, true), Ok(1));
    let vp = create_vp(1, 0, 0, [0x30, 0x31]);
    assert_eq!(t.create_vp_call(pre(), &vp).0, code::SUCCESS);
    let apic = state_type::APIC.0;
    let mut out = [0xff; PAGE_SIZE];
    // A setup read writes the state and reports the same size as a finalized read.
    let page = state(1, 0, apic, 1, 0, &[0x40]);
    let (st, length, ..) = t.get_vp_state_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 8));
    assert_eq!(out[..8], 176u64.to_le_bytes());
    // Restore a pending NMI in setup. Finalize must publish that same state.
    t.directory().root.borrow_mut().get_mut(&0x40).unwrap()[84] = 4;
    assert_eq!(t.set_vp_state_call(pre(), ME, &page).0, code::SUCCESS);
    let r = PartitionCalls::finalize_partition(&mut t, pre(), 1).0;
    assert_eq!(r, Ok(()));
    // The state's size, 176 bytes, with no pages, then the state at the start of the first page:
    // the BSP's ID, 0, in xAPIC mode, and the vLAPIC's version.
    let size = 176u64.to_le_bytes();
    let page = state(1, 0, apic, 0, 0, &[]);
    let (st, length, ..) = t.get_vp_state_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::INSUFFICIENT_BUFFER, 8));
    assert_eq!(out[..8], size);
    let page = state(1, 0, apic, 1, 0, &[0x40]);
    let (st, length, ..) = t.get_vp_state_call(pre(), ME, &page, &mut out);
    assert_eq!((st, length), (code::SUCCESS, 8));
    assert_eq!(out[..8], size);
    let mut first = t.directory().root.borrow()[&0x40];
    assert_eq!(first[..8], [0, 0, 0, 0, 0x14, 0, 5, 0]);
    assert_eq!(first[84], 4);
    // The VMM restores the state with vector 40h pending, its IRR's word 2's bit 0; a state with
    // another ID fails, and so do pages outside the root's RAM.
    (first[84], first[92]) = (0, 1);
    t.directory().root.borrow_mut().insert(0x41, first);
    let page = state(1, 0, apic, 1, 0, &[0x41]);
    assert_eq!(t.set_vp_state_call(pre(), ME, &page).0, code::SUCCESS);
    assert!(t.directory().events[&(1, 0)].iter().eq(&[0x40]));
    first[3] = 1;
    t.directory().root.borrow_mut().insert(0x42, first);
    let cases = [
        (state(1, 0, apic, 1, 0, &[0x42]), code::INVALID_PARAMETER),
        (state(1, 0, apic, 1, 0, &[0x150]), code::ACCESS_DENIED),
        (state(1, 1, apic, 1, 0, &[0x41]), code::INVALID_VP_INDEX),
    ];
    for (page, status) in cases {
        assert_eq!(t.set_vp_state_call(pre(), ME, &page).0, status);
    }
    assert!(t.directory().events[&(1, 0)].iter().eq(&[0x40]));
}

#[test]
fn reports_the_counters_or_why_there_are_none() {
    let mut t = table(3);
    assert_eq!(create(&mut t, false), Ok(1));
    MemoryCalls::begin_reps(&mut t, pre());
    assert_eq!(
        MemoryCalls::map_gpa(&mut t, pre(), 1, 0, 0x10, READ_WRITE, false).0,
        Ok(())
    );
    MemoryCalls::end_reps(&mut t, pre());
    // Stats reports the table's own counters: one mapped page, and the pool frames that hold the
    // child's tables.
    t.directory().empty_destinations.insert(1, 7);
    let counts = t.partition_counts(1).unwrap();
    assert_eq!(counts.mapped_pages, 1);
    assert!(counts.pool_frames > 0);
    let stats = PartitionStats {
        vps: counts.vps as u64,
        mapped_pages: counts.mapped_pages,
        pool_frames: counts.pool_frames,
        empty_destinations: 7,
    };
    assert_eq!(t.partition_stats(pre(), 1), Ok(stats));
    assert_eq!(t.partition_stats(pre(), 2), Err(code::INVALID_PARTITION_ID));
    assert_eq!(t.vp_stats(pre(), 2, 0), Err(code::INVALID_PARTITION_ID));
    assert_eq!(t.vp_stats(pre(), 1, 0), Err(code::INVALID_VP_INDEX));
}
