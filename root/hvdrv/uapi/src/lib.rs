// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hvdrv's user-space interface: the ioctls of `/dev/hv` and the VPs' run pages (docs/hvdrv.md,
//! "The /dev/hv interface"). `libhv` builds its API on it.
//!
//! This crate is plain Rust with no dependencies, because hvdrv includes it with `#[path]` and
//! builds it with the kernel's rustc and edition 2021, so the code stays `no_std`, edition-neutral,
//! and within `rust-version`. Its fields that carry hv's values use hv-abi's encodings: partition
//! IDs, VP indexes, access rights, state types, call codes, and statuses.
//!
//! - `/dev/hv` exists only under hv, and only root opens it. Each open file manages only the
//!   partitions that it created, and closing it tears them down.
//! - Every argument is a `repr(C)` struct whose size the ioctl number encodes. An input's reserved
//!   fields must be zero, or the ioctl fails with `EINVAL`, and they're zero on output. An argument
//!   that's only output, as [`GET_INFO`]'s and [`GET_INFO_EX`]'s are, isn't read.
//! - An ioctl that makes hypercalls writes the HV_STATUS of the one that failed to its `status`
//!   field, or zero, and the errno says what failed. [`DELETE_PARTITION`]'s teardown can finish
//!   after the ioctl returns, so it has no status.

#![no_std]
#![forbid(unsafe_code)]

/// The device node.
pub const DEVICE: &str = "/dev/hv";

/// This interface's version, which [`GET_INFO`] reports. A later version adds ioctls, and doesn't
/// change what this version's mean. Version 1 adds [`GET_INFO_EX`].
pub const VERSION: u32 = 1;

/// The ioctl type of `/dev/hv`, which Linux's ioctl registry leaves unused, next to `/dev/mshv`'s
/// `0xB8`.
pub const IOCTL_TYPE: u32 = 0xb9;

/// [`Info`]: the interface's version, and what hv's discovery leaves report.
pub const GET_INFO: u32 = ioc(READ, 0x00, size_of::<Info>());
/// [`CreatePartition`]: creates a child partition, in setup. While any of the root's cores has two
/// threads online, it fails with `EPERM` unless the calling thread has a core-scheduling cookie
/// that no other partition has, which becomes the partition's, and the kernel pairs each core's
/// threads (docs/hvdrv.md, "SMT siblings").
pub const CREATE_PARTITION: u32 = ioc(READ | WRITE, 0x01, size_of::<CreatePartition>());
/// A partition ID (`u64`): deletes one of the file's partitions, as closing the file does. hvdrv
/// unmaps its memory, deletes its VPs and the partition, and withdraws the pages that it deposited
/// for it. The partition is out of the file's reach when the ioctl returns, but its teardown runs
/// when the last of the file's calls that use it returns, so it has no status: a teardown fails
/// only if hv breaks its ABI, and hvdrv then logs the failure and keeps whatever hv might still use.
pub const DELETE_PARTITION: u32 = ioc(WRITE, 0x02, size_of::<u64>());
/// [`Partition`]: ends a partition's setup, so that its VPs can run.
pub const FINALIZE_PARTITION: u32 = ioc(READ | WRITE, 0x03, size_of::<Partition>());
/// [`MapGpa`]: pins memory of the caller's and maps it into a partition.
pub const MAP_GPA: u32 = ioc(READ | WRITE, 0x04, size_of::<MapGpa>());
/// [`UnmapGpa`]: unmaps every mapping inside a guest-physical range, and unpins its memory.
pub const UNMAP_GPA: u32 = ioc(READ | WRITE, 0x05, size_of::<UnmapGpa>());
/// [`CreateVp`]: creates a VP and its run page.
pub const CREATE_VP: u32 = ioc(READ | WRITE, 0x06, size_of::<CreateVp>());
/// [`Vp`]: deletes a VP that isn't running.
pub const DELETE_VP: u32 = ioc(READ | WRITE, 0x07, size_of::<Vp>());
/// [`Vp`]: runs a VP on the calling thread until it exits to the VMM, with the exit's message in
/// its run page, or until `immediate_exit` or a signal ends the run with `EINTR`. While any of the
/// root's cores has two threads online, a run ends with `EPERM`, or doesn't start, on a thread
/// without the partition's cookie, and on any thread while the kernel doesn't pair a core's.
pub const RUN_VP: u32 = ioc(READ | WRITE, 0x08, size_of::<Vp>());
/// [`VpState`]: reads a VP's state, such as its XSAVE state.
pub const GET_VP_STATE: u32 = ioc(READ | WRITE, 0x09, size_of::<VpState>());
/// [`VpState`]: writes a VP's state.
pub const SET_VP_STATE: u32 = ioc(READ | WRITE, 0x0a, size_of::<VpState>());
/// [`Hvcall`]: makes one of the hypercalls in [`HVCALLS`], with the caller's input and output.
pub const HVCALL: u32 = ioc(READ | WRITE, 0x0b, size_of::<Hvcall>());
/// [`InfoEx`]: what hv's discovery leaves report beyond [`Info`]. From version 1 on.
pub const GET_INFO_EX: u32 = ioc(READ, 0x0c, size_of::<InfoEx>());

/// The page size.
pub const PAGE_SIZE: usize = 4096;
/// The size of a VP's run page, which `mmap` maps, shared, at the offset that [`CREATE_VP`]
/// returns: hv-abi's control page, then its register page. The mapping can't be executable.
pub const RUN_PAGE_SIZE: usize = 2 * PAGE_SIZE;

/// The hypercalls that [`HVCALL`] makes: hv-abi's simple calls whose inputs hold no root frames.
/// An input that names a partition names it first, and it must be one of the file's; the reads of
/// hv's counters and of the root's properties may name the root (partition 0).
pub const HVCALLS: [u16; 13] = [
    0x0003, // GET_PARTITION_PROPERTY
    0x0004, // SET_PARTITION_PROPERTY
    0x0204, // GET_VP_REGISTERS
    0x0205, // SET_VP_REGISTERS
    0x0301, // TRANSLATE_GVA
    0x0302, // ASSERT_INTERRUPT
    0x0303, // ASSERT_VIRTUAL_INTERRUPT
    0x0401, // GET_SUPPORTED_CPUID
    0x0402, // SET_VP_CPUID
    0x0403, // SET_MSR_POLICY
    0x0404, // SET_HYPERCALL_POLICY
    0x0501, // LOG_READ
    0x0502, // STATS
];

/// [`GET_INFO`]'s output.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Info {
    /// [`VERSION`].
    pub version: u32,
    /// hv's ABI version.
    pub abi_version: u32,
    /// hv's features that hvdrv serves too, as hv-abi's `Features`: `APIC`, stage B,
    /// `HELD_EVENTS`, `APIC_FREQUENCY`, and `LATCHED_INIT_SIPI`, at most.
    pub features: u32,
    /// The most VPs that a partition can have.
    pub max_vps: u32,
    /// The width of a child's guest-physical addresses, in bits.
    pub gpa_width: u32,
    /// The most partitions that hv holds at once, the root's included, so at most one fewer
    /// children across all VMMs; or 0 from an hv that doesn't report it.
    pub max_partitions: u32,
    /// The TSC's frequency, in Hz.
    pub tsc_frequency: u64,
}

/// [`GET_INFO_EX`]'s output: what hv's discovery leaves report beyond [`Info`]. A later version
/// fills reserved fields instead of resizing it.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InfoEx {
    /// The Hyper-V enlightenment fast paths that hv has, as hv-abi's `FastPaths`: the leaf's
    /// value, or 0 from an hv whose discovery leaves end before it.
    pub fast_paths: u32,
    pub reserved: [u32; 7],
}

/// [`CREATE_PARTITION`]'s argument.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CreatePartition {
    /// In: zero, or hv-abi's `CreatePartitionInput::FLAG_APIC` for a stage B partition when
    /// [`Info`]'s features have `APIC`.
    pub flags: u64,
    /// Out: the new partition's ID.
    pub partition: u64,
    /// Out: the failed hypercall's status, or zero.
    pub status: u16,
    pub reserved: [u16; 3],
}

/// [`FINALIZE_PARTITION`]'s argument.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Partition {
    /// In: one of the file's partitions.
    pub partition: u64,
    /// Out: the failed hypercall's status, or zero.
    pub status: u16,
    pub reserved: [u16; 3],
}

/// [`MAP_GPA`]'s argument. hvdrv pins the memory for the long term, and for writing if the rights
/// include write: memory for a writable mapping must be anonymous, memfd, or hugetlbfs memory that
/// the caller may write, since a shared mapping of a regular file can't be pinned for writing for
/// the long term. Memory for a mapping without write rights is pinned for reading alone, and must
/// be memory that the caller could make writable itself: private anonymous memory, or shmem that
/// the caller maps shared (memfds included) through a mapping that may still become writable, so
/// not after a write seal or `mseal`; other memory fails with `EFAULT`. The memory stays pinned
/// until it's unmapped. A guest range of 2 MiB, at a 2 MiB-aligned address, that physically
/// contiguous and 2 MiB-aligned memory backs, gets one large page; aligning the memory and the
/// guest range to 2 MiB, and backing them with huge pages, makes that so. A call that fails leaves
/// nothing of its range mapped or pinned.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MapGpa {
    /// In: one of the file's partitions.
    pub partition: u64,
    /// In: the guest-physical address, page aligned. The range mustn't overlap a mapping.
    pub guest_address: u64,
    /// In: the address of the caller's memory, page aligned.
    pub user_address: u64,
    /// In: the size in bytes, a nonzero multiple of the page size.
    pub size: u64,
    /// In: the access rights, as hv-abi's: read, and optionally write, execute, or both.
    pub access: u32,
    /// Out: the failed hypercall's status, or zero.
    pub status: u16,
    pub reserved: u16,
}

/// [`UNMAP_GPA`]'s argument. The range covers whole mappings and may cover holes: a mapping that
/// sticks out of it fails the call with `EINVAL`, and changes nothing.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UnmapGpa {
    /// In: one of the file's partitions.
    pub partition: u64,
    /// In: the guest-physical address, page aligned.
    pub guest_address: u64,
    /// In: the size in bytes, a nonzero multiple of the page size.
    pub size: u64,
    /// Out: the failed hypercall's status, or zero.
    pub status: u16,
    pub reserved: [u16; 3],
}

/// [`CREATE_VP`]'s argument.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CreateVp {
    /// In: one of the file's partitions, in setup.
    pub partition: u64,
    /// Out: the offset at which `mmap` maps the VP's run page.
    pub run_page_offset: u64,
    /// In: the VP's index.
    pub vp: u32,
    /// Out: the failed hypercall's status, or zero.
    pub status: u16,
    pub reserved: u16,
}

/// The argument of [`DELETE_VP`] and [`RUN_VP`].
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Vp {
    /// In: one of the file's partitions.
    pub partition: u64,
    /// In: one of its VPs.
    pub vp: u32,
    /// Out: the failed hypercall's status, or zero.
    pub status: u16,
    pub reserved: u16,
}

/// The argument of [`GET_VP_STATE`] and [`SET_VP_STATE`].
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VpState {
    /// In: one of the file's partitions.
    pub partition: u64,
    /// In: the caller's buffer.
    pub buffer: u64,
    /// In: the buffer's size, at most 509 pages. Out, for [`GET_VP_STATE`]: the state's size.
    pub size: u64,
    /// In: one of its VPs.
    pub vp: u32,
    /// In: hv-abi's state type.
    pub state: u32,
    /// Out: the failed hypercall's status, or zero.
    pub status: u16,
    pub reserved: [u16; 3],
}

/// [`HVCALL`]'s argument.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Hvcall {
    /// In: the call code, one of [`HVCALLS`].
    pub code: u16,
    /// Out: the call's status.
    pub status: u16,
    /// In: the input's size, at most a page: hvdrv zeroes the rest of the input page.
    pub input_size: u32,
    /// In: the caller's input buffer.
    pub input: u64,
    /// In: the caller's output buffer, which gets the start of the output page.
    pub output: u64,
    /// In: the output buffer's size, at most a page.
    pub output_size: u32,
    pub reserved: u32,
}

const WRITE: u32 = 1;
const READ: u32 = 2;

/// Linux's `_IOC` encoding of an ioctl number.
const fn ioc(direction: u32, number: u32, size: usize) -> u32 {
    direction << 30 | (size as u32) << 16 | IOCTL_TYPE << 8 | number
}

const _: () = {
    assert!(size_of::<Info>() == 32);
    assert!(size_of::<InfoEx>() == 32);
    assert!(size_of::<CreatePartition>() == 24);
    assert!(size_of::<Partition>() == 16);
    assert!(size_of::<MapGpa>() == 40);
    assert!(size_of::<UnmapGpa>() == 32);
    assert!(size_of::<CreateVp>() == 24);
    assert!(size_of::<Vp>() == 16);
    assert!(size_of::<VpState>() == 40);
    assert!(size_of::<Hvcall>() == 32);
};
