// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's diagnostics: reading its log, and the counters of hv, a partition, and a VP.

use std::sync::Arc;

use libhv::hv_abi::diag::{HvStats, PartitionStats, VpStats};
use libhv::hv_abi::message::{AccessType, ExecutionState, InterceptHeader, MessageType};
use libhv::hv_abi::register::SegmentRegister;
use libhv::hv_abi::vp::VpIndex;
use libhv::{Hv, MapFlags};
use libhv_fake::{FakeHv, message};

#[test]
fn reads_the_log_in_chunks() {
    let fake = FakeHv::new();
    let hv = Hv::with_device(fake.clone());
    let text: String = (0..5000)
        .map(|i| char::from(b'a' + (i % 26) as u8))
        .collect();
    fake.log(&text);
    let first = hv.read_log(0).unwrap();
    assert_eq!((first.bytes.len(), first.next, first.lost), (4072, 4072, 0));
    assert_eq!(first.bytes, text.as_bytes()[..4072]);
    let second = hv.read_log(first.next).unwrap();
    assert_eq!(second.bytes, text.as_bytes()[4072..]);
    let end = hv.read_log(second.next).unwrap();
    assert_eq!((end.bytes.len(), end.next), (0, 5000));
    fake.overwrite_log(100);
    let lost = hv.read_log(40).unwrap();
    assert_eq!((lost.lost, lost.bytes[0]), (60, text.as_bytes()[100]));
    // The ring overwrites at most what the log holds.
    fake.overwrite_log(u64::MAX);
    let gone = hv.read_log(0).unwrap();
    assert_eq!((gone.lost, gone.bytes.len(), gone.next), (5000, 0, 5000));
}

#[test]
fn reads_the_counters() {
    #[repr(C, align(4096))]
    struct Pages([u8; 2 * 4096]);
    let mut memory = Box::new(Pages([0; 2 * 4096]));
    let fake = FakeHv::new();
    let hv = Hv::with_device(fake.clone());
    fake.log("hv: started\n");
    let partition = hv.create_partition().unwrap();
    let vp = Arc::new(partition.create_vp(0).unwrap());
    let flags = MapFlags::default();
    // SAFETY: The fake doesn't access the memory, which outlives the partition.
    unsafe { partition.map_gpa_range(memory.0.as_mut_ptr(), 2 * 4096, 0, flags) }.unwrap();
    partition.finalize().unwrap();
    let header = InterceptHeader {
        vp: VpIndex(0),
        instruction_length_and_cr8: 0,
        access_type: AccessType::READ,
        execution_state: ExecutionState::default(),
        cs: SegmentRegister::default(),
        rip: 0,
        rflags: 2,
    };
    let halt = message(MessageType::X64_HALT, header);
    let running = vp.clone();
    fake.on_run(partition.id().0, 0, move |run| {
        // The dispatch entered the VP, and hasn't exited yet.
        let stats = running.stats().unwrap();
        assert_eq!((stats.dispatches, stats.vmm_exits), (1, 0));
        *run.message = halt;
    });
    vp.dispatch().unwrap();
    let hv_stats = HvStats {
        partitions: 1,
        log_bytes: 12,
        ..Default::default()
    };
    assert_eq!(hv.stats().unwrap(), hv_stats);
    let partition_stats = PartitionStats {
        vps: 1,
        mapped_pages: 2,
        pool_frames: 0,
        empty_destinations: 0,
    };
    assert_eq!(partition.stats().unwrap(), partition_stats);
    let vp_stats = VpStats {
        dispatches: 1,
        vmm_exits: 1,
        ..Default::default()
    };
    assert_eq!(vp.stats().unwrap(), vp_stats);
}
