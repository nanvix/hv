// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Partitions: creating, finalizing, and deleting them, mapping their memory, and the statuses of
//! hv's failures.

use std::io;

use libhv::hv_abi::discovery::Features;
use libhv::hv_abi::hypercall::Status;
use libhv::hv_abi::memory::Access;
use libhv::hv_abi::partition::CreatePartitionInput;
use libhv::hv_abi::vp::InterruptControllerState;
use libhv::{Device, Hv, Ioctl, MapFlags, uapi};
use libhv_fake::{FakeHv, Mapping};

/// Page-aligned memory for a guest.
#[repr(C, align(4096))]
struct Pages([u8; 4 * 4096]);

#[test]
fn creates_finalizes_and_deletes_a_partition() {
    let fake = FakeHv::new();
    let hv = Hv::with_device(fake.clone());
    let partition = hv.create_partition().unwrap();
    let id = partition.id().0;
    assert_eq!(fake.partitions(), [id]);
    assert!(!fake.is_finalized(id));
    partition.finalize().unwrap();
    assert!(fake.is_finalized(id));
    drop(partition);
    assert!(fake.partitions().is_empty());
}

#[test]
fn maps_and_unmaps_memory() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let id = partition.id().0;
    let mut memory = Box::new(Pages([0; 4 * 4096]));
    let low = memory.0.as_mut_ptr();
    let high = low.wrapping_add(0x2000);
    let rw = MapFlags {
        writable: true,
        executable: false,
    };
    let rx = MapFlags {
        writable: false,
        executable: true,
    };
    // SAFETY: The fake doesn't access the memory, which outlives the partition.
    unsafe {
        partition.map_gpa_range(low, 0x2000, 0x10_0000, rw).unwrap();
        partition
            .map_gpa_range(high, 0x2000, 0x20_0000, rx)
            .unwrap();
    }
    let read = Access::READ.0 as u32;
    let expected = [
        Mapping {
            gpa: 0x10_0000,
            size: 0x2000,
            user_address: low as u64,
            access: read | Access::WRITE.0 as u32,
        },
        Mapping {
            gpa: 0x20_0000,
            size: 0x2000,
            user_address: high as u64,
            access: read | Access::EXECUTE.0 as u32,
        },
    ];
    assert_eq!(fake.mappings(id), expected);
    partition.unmap_gpa_range(0, 0x20_0000).unwrap();
    assert_eq!(fake.mappings(id), expected[1..]);
}

#[test]
fn reports_hvdrvs_errno_without_a_status() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    let mut memory = Box::new(Pages([0; 4 * 4096]));
    let flags = MapFlags::default();
    let pointer = memory.0.as_mut_ptr();
    // SAFETY: The fake doesn't access the memory, which outlives the partition.
    unsafe { partition.map_gpa_range(pointer, 0x2000, 0, flags).unwrap() };
    // SAFETY: As above.
    let error = unsafe { partition.map_gpa_range(pointer, 0x2000, 0x1000, flags) }.unwrap_err();
    assert_eq!(error.request(), "MAP_GPA");
    assert_eq!(error.kind(), io::ErrorKind::AlreadyExists);
    assert_eq!(error.status(), None);
}

#[test]
fn refuses_what_hv_refuses_to_map() {
    let hv = Hv::with_device(FakeHv::new());
    let first = hv.create_partition().unwrap();
    let second = hv.create_partition().unwrap();
    let mut memory = Box::new(Pages([0; 4 * 4096]));
    let flags = MapFlags::default();
    let pointer = memory.0.as_mut_ptr();
    // The fake's guest addresses have 48 bits.
    let last = (1 << 48) - 0x1000;
    // SAFETY: The fake doesn't access the memory, which outlives the partitions.
    let error = unsafe { first.map_gpa_range(pointer, 0x2000, last, flags) }.unwrap_err();
    let invalid = (io::ErrorKind::InvalidInput, Some(Status::INVALID_PARAMETER));
    assert_eq!((error.kind(), error.status()), invalid);
    // SAFETY: As above.
    unsafe { first.map_gpa_range(pointer, 0x1000, last, flags).unwrap() };
    // A root frame maps into one child at most once.
    let in_use = (io::ErrorKind::AlreadyExists, Some(Status::OBJECT_IN_USE));
    // SAFETY: As above.
    let error = unsafe { first.map_gpa_range(pointer, 0x2000, 0, flags) }.unwrap_err();
    assert_eq!((error.kind(), error.status()), in_use);
    // SAFETY: As above.
    let error = unsafe { second.map_gpa_range(pointer, 0x1000, 0, flags) }.unwrap_err();
    assert_eq!((error.kind(), error.status()), in_use);
    first.unmap_gpa_range(last, 0x1000).unwrap();
    // SAFETY: As above.
    unsafe { second.map_gpa_range(pointer, 0x2000, 0, flags).unwrap() };
}

#[test]
fn zeroes_the_status_unless_a_call_failed() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let mut memory = Box::new(Pages([0; 4 * 4096]));
    let mut arg = uapi::MapGpa {
        partition: partition.id().0,
        user_address: memory.0.as_mut_ptr() as u64,
        size: 0x1000,
        access: Access::READ.0 as u32,
        status: Status::OBJECT_IN_USE.0,
        ..Default::default()
    };
    // SAFETY: The fake doesn't access the memory, which outlives the partition.
    unsafe { fake.ioctl(Ioctl::MapGpa(&mut arg)) }.unwrap();
    assert_eq!(arg.status, 0);
    // hvdrv refuses an overlapping guest range itself, before any call.
    arg.status = Status::OBJECT_IN_USE.0;
    // SAFETY: As above.
    let error = unsafe { fake.ioctl(Ioctl::MapGpa(&mut arg)) }.unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::AlreadyExists);
    assert_eq!(arg.status, 0);
}

#[test]
fn reports_the_status_of_a_failed_call() {
    let partition = Hv::with_device(FakeHv::new()).create_partition().unwrap();
    partition.finalize().unwrap();
    let error = partition.finalize().unwrap_err();
    assert_eq!(error.request(), "FINALIZE_PARTITION");
    assert_eq!(error.status(), Some(Status::INVALID_PARTITION_STATE));
    assert_eq!(error.kind(), io::ErrorKind::ResourceBusy);
    assert_eq!(
        error.to_string(),
        "FINALIZE_PARTITION failed: hv returned INVALID_PARTITION_STATE (0x0007)"
    );
}

#[test]
fn reports_a_status_that_v0_does_not_define() {
    let fake = FakeHv::new();
    let hv = Hv::with_device(fake.clone());
    fake.fail_next(io::ErrorKind::Other, Status(0x1234));
    let error = hv.create_partition().err().unwrap();
    assert_eq!(error.status(), Some(Status(0x1234)));
    assert_eq!(
        error.to_string(),
        "CREATE_PARTITION failed: hv returned status 0x1234"
    );
}

#[test]
#[should_panic(expected = "no mapping covers the range")]
fn reads_guest_memory_only_through_a_mapping() {
    let fake = FakeHv::new();
    let partition = Hv::with_device(fake.clone()).create_partition().unwrap();
    let mut memory = Box::new(Pages([0; 4 * 4096]));
    let pointer = memory.0.as_mut_ptr();
    // SAFETY: The fake reads the memory only while it's mapped, and it outlives the partition.
    unsafe { partition.map_gpa_range(pointer, 0x1000, 0, MapFlags::default()) }.unwrap();
    // The range's end wraps to 0, inside the mapping at GPA 0.
    fake.read_guest(partition.id().0, u64::MAX, &mut [0]);
}

#[test]
fn reports_the_partition_limit() {
    let fake = FakeHv::new();
    // hv holds the root and one child.
    fake.set_info(uapi::Info {
        max_partitions: 2,
        ..Default::default()
    });
    let hv = Hv::with_device(fake.clone());
    let _child = hv.create_partition().unwrap();
    let error = hv.create_partition().err().unwrap();
    assert_eq!(error.status(), Some(Status::NO_RESOURCES));
    assert_eq!(
        error.to_string(),
        "CREATE_PARTITION failed: partition limit reached (hv returned NO_RESOURCES, 0x001d)"
    );
}

#[test]
fn creates_a_stage_b_partition_only_through_an_hv_that_offers_it() {
    let fake = FakeHv::new();
    let hv = Hv::with_device(fake.clone());
    // hvdrv refuses stage B's flag from an hv without stage B, and a reserved flag, before hv
    // sees either.
    for flags in [CreatePartitionInput::FLAG_APIC, 1 << 1] {
        let error = hv.create_partition_with(flags).err().unwrap();
        assert_eq!(
            (error.kind(), error.status()),
            (io::ErrorKind::InvalidInput, None)
        );
    }
    assert!(fake.partitions().is_empty());
    fake.set_info(uapi::Info {
        features: Features::APIC.0,
        max_vps: 256,
        ..Default::default()
    });
    let stage_a = hv.create_partition().unwrap();
    let stage_b = hv
        .create_partition_with(CreatePartitionInput::FLAG_APIC)
        .unwrap();
    // Only the stage B partition's VPs have hv's APIC state.
    let state = InterruptControllerState {
        apic_id: 1,
        apic_spurious: 0x1ff,
        ..Default::default()
    };
    let vp = stage_b.create_vp(0).unwrap();
    vp.set_apic_state(&state).unwrap();
    assert_eq!(vp.apic_state().unwrap(), state);
    let error = stage_a.create_vp(0).unwrap().apic_state().unwrap_err();
    assert_eq!(error.status(), Some(Status::FEATURE_UNAVAILABLE));
}
