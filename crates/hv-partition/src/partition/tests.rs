// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_mm::region::{Region, RegionKind};
use hv_mm::table::build::LOW_FRAMES;
use hv_mm::table::{FrameTable, Owner};

use super::*;
use crate::doubles::ports::{Cpus, Domain, Flush, Reach, RootMap, Space, ram};
use crate::doubles::vps::Directory;
use crate::ports::Rights;

pub(super) type Table = Partitions<Space, Cpus, RootMap, Domain, Directory>;

/// A table whose identity domain's reveals drain, as AMD-Vi's do.
pub(super) type DrainingTable = Partitions<Space, Cpus, RootMap, Domain<true>, Directory>;

/// The TSC's frequency on the tests' platform, at which hv has every fast path that it can have.
const TSC_HZ: u64 = 2_000_000_000;

/// A table with `capacity` slots, over RAM at frames 0..0x100 and 0x400..0x800 and hv's memory at
/// 0x100..0x200, the rest reserved, whose pool holds the root's deposits of frames 0x80.. up to
/// `pool` of them, which the root's identity maps hid. The root's EPT root table is hv's frame
/// 0x100. Its platform runs no stage B partitions, unlike hv's: `stage_b` builds one that does.
pub(super) fn table(capacity: usize, pool: u64) -> Table {
    build(capacity, pool, 0x100 << 12).unwrap()
}

/// The table that `table` builds, on a platform that runs stage B partitions.
pub(super) fn stage_b(capacity: usize, pool: u64) -> Table {
    build_with(capacity, pool, 0x100 << 12, None, None, &[], true).unwrap()
}

/// The table that `table` builds, with an identity domain whose reveals drain.
pub(super) fn draining(capacity: usize, pool: u64) -> DrainingTable {
    build_with(capacity, pool, 0x100 << 12, None, None, &[], false).unwrap()
}

/// The table that `table` builds, with the root's EPT root table at address `root`, if `new` takes
/// it.
fn build(capacity: usize, pool: u64, root: u64) -> Option<Table> {
    build_with(capacity, pool, root, None, None, &[], false)
}

/// The table that `build` builds, on a platform whose frame of all ones is `ones`, whose ECAM frame
/// is `ecam`, whose root's port policy hides the functions `hidden`, and that runs stage B
/// partitions if `apic`, if `new` takes them. Its identity domain's reveals drain if `R` is true.
fn build_with<const R: bool>(
    capacity: usize,
    pool: u64,
    root: u64,
    ones: Option<u64>,
    ecam: Option<u64>,
    hidden: &[u16],
    apic: bool,
) -> Option<Partitions<Space, Cpus, RootMap, Domain<R>, Directory>> {
    let region = |start, pages, kind| Region { start, pages, kind };
    let regions = [
        region(0, 0x100, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
        region(0x400, 0x400, RegionKind::Ram),
    ];
    let mut frames = Frames::new(FrameTable::new(&regions, 1 << 24), 16, ram());
    let deposits = 0x80..0x80 + pool;
    for frame in deposits.clone() {
        assert_eq!(frames.deposit(frame), Ok(()));
    }
    // The root's space and identity domain on that platform: the identity maps of all frames but
    // hv's and the frame of all ones, below the frame table's limit, and in the space, each hidden
    // function's ECAM page onto the frame of all ones.
    let reach = move |frame: u64| {
        frame < 1 << 24 && !(0x100..0x200).contains(&frame) && Some(frame) != ones
    };
    let aliases = match (ones, ecam) {
        (Some(ones), Some(ecam)) => hidden
            .iter()
            .map(|&d| (ecam.saturating_add(u64::from(d)), ones))
            .collect(),
        _ => Vec::new(),
    };
    let ept = RootMap {
        reach: Reach::new(reach),
        hidden: deposits.clone().collect(),
        aliases,
        root,
        ..RootMap::default()
    };
    let iommu = Domain {
        map: RootMap {
            reach: Reach::new(reach),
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
        ones,
        ecam,
        hidden,
        TSC_HZ,
        apic,
    )
}

fn create(t: &mut Table) -> Result<u64, Error> {
    t.create_partition(false, Ghost::assume_new()).0
}

/// CreatePartition with the stage B flag.
pub(super) fn create_b(t: &mut Table) -> Result<u64, Error> {
    t.create_partition(true, Ghost::assume_new()).0
}

#[test]
fn the_table_takes_only_a_root_ept_whose_root_table_is_hvs() {
    // CPUs tag what they cache with the EPT root, so no child's EPT may share the root's: a root
    // table in the root's RAM, or beyond the frame table, could be deposited or isn't known.
    assert!(build(4, 4, 0x100 << 12).is_some());
    assert!(build(4, 4, 0x10 << 12).is_none());
    assert!(build(4, 4, 0x80 << 12).is_none());
    assert!(build(4, 4, (1 << 24) << 12).is_none());
}

#[test]
fn the_table_takes_only_a_reserved_frame_of_all_ones_and_hidden_pages_that_are_hvs() {
    // hv-spec's initial states have the frame of all ones reserved, so that no deposit takes it,
    // and the hidden functions' ECAM pages hv's, so that the root reaches only the frame of all
    // ones there. A platform that hides a function has an ECAM window, and the frame of all ones.
    let takes = |ones, ecam, hidden: &[u16]| {
        build_with::<false>(4, 4, 0x100 << 12, ones, ecam, hidden, false)
    };
    assert!(takes(Some(0x200), None, &[]).is_some());
    assert!(takes(Some(0x10), None, &[]).is_none());
    assert!(takes(Some(0x100), None, &[]).is_none());
    assert!(takes(Some(1 << 24), None, &[]).is_none());
    assert!(takes(Some(0x200), None, &[0x18]).is_none());
    assert!(takes(None, Some(0x100), &[0x18]).is_none());
    assert!(takes(None, Some(0x100), &[]).is_some());
    // The root reads the frame of all ones at the hidden functions' ECAM pages, readable only, and
    // nothing at the frame itself.
    let t = takes(Some(0x200), Some(0x100), &[0x10, 0x18]).unwrap();
    let read = Rights {
        read: true,
        write: false,
        execute: false,
    };
    assert_eq!(t.query_gpa(0, 0x110), Ok(Some((0x200, read))));
    assert_eq!(t.query_gpa(0, 0x118), Ok(Some((0x200, read))));
    assert_eq!(t.query_gpa(0, 0x200), Ok(None));
    assert_eq!(t.query_gpa(0, 0x120), Ok(None));
    assert!(takes(Some(0x200), Some(0x100), &[0x10, 0x100]).is_none());
    assert!(takes(Some(0x200), Some(u64::MAX), &[1]).is_none());
}

/// A table over RAM at frames 0..0x100 and hv's memory at 0x100..0x200 and at the frame table's
/// last 0x10 frames, whose pool holds the root's deposit of frame 0x80, whose root EPT has its
/// root table at frame `root` and `more` frames after it in its reserve, and whose root domain's
/// reserve holds frames `domain.0` up to `domain.1`, if `new` takes them.
fn reserving(root: u64, more: u64, domain: (u64, u64)) -> Option<Table> {
    let region = |start, pages, kind| Region { start, pages, kind };
    let regions = [
        region(0, 0x100, RegionKind::Ram),
        region(0x100, 0x100, RegionKind::Hv),
        region(LOW_FRAMES - 0x10, 0x10, RegionKind::Hv),
    ];
    let mut frames = Frames::new(FrameTable::new(&regions, LOW_FRAMES), 16, ram());
    assert_eq!(frames.deposit(0x80), Ok(()));
    let ept = RootMap {
        root: root << 12,
        reserve: more,
        ..RootMap::default()
    };
    let iommu = Domain {
        reserve: domain,
        ..Domain::default()
    };
    Partitions::new(
        frames,
        4,
        Cpus::default(),
        ept,
        iommu,
        Directory::default(),
        None,
        None,
        &[],
        TSC_HZ,
        false,
    )
}

#[test]
fn the_table_takes_only_a_root_ept_whose_reserve_is_hvs() {
    // The EPT's tables come from its reserve: a guest or a device that could write one of its
    // frames could write a table that CPUs walk. A reserve that runs past hv's memory, or past the
    // frame table, holds such a frame or one that isn't known.
    assert!(reserving(0x100, 0xff, (0, 0)).is_some());
    assert!(reserving(0x1ff, 1, (0, 0)).is_none());
    assert!(reserving(LOW_FRAMES - 0x10, 0xf, (0, 0)).is_some());
    assert!(reserving(LOW_FRAMES - 1, 1, (0, 0)).is_none());
}

#[test]
fn the_table_takes_only_a_root_domain_whose_reserve_is_hvs() {
    // IOMMUs walk the domain's tables, which come from its reserve, as CPUs walk the EPT's. The
    // EPT's reserve is hv's in each case, so only the domain's can make `new` refuse the table.
    assert!(reserving(0x100, 0, (0x101, 0x200)).is_some());
    assert!(reserving(0x100, 0, (LOW_FRAMES - 0x10, LOW_FRAMES)).is_some());
    // A frame of the root's RAM, the root's deposit in the pool, a reserved frame, and a frame
    // past the frame table.
    assert!(reserving(0x100, 0, (0xff, 0x101)).is_none());
    assert!(reserving(0x100, 0, (0x80, 0x81)).is_none());
    assert!(reserving(0x100, 0, (0x1ff, 0x201)).is_none());
    assert!(reserving(0x100, 0, (LOW_FRAMES - 1, LOW_FRAMES + 1)).is_none());
}

fn finalize(t: &mut Table, p: u64) -> Result<(), Error> {
    t.finalize_partition(p, Ghost::assume_new()).0
}

fn set(t: &mut Table, p: u64, prop: u32, value: u64) -> Result<(), Error> {
    t.set_property(p, prop, value, Ghost::assume_new()).0
}

fn delete(t: &mut Table, p: u64) -> Result<(), Error> {
    t.delete_partition(p, Ghost::assume_new()).0
}

#[test]
fn children_get_the_free_slots_in_order_until_the_table_is_full() {
    let mut t = table(4, 4);
    assert_eq!(t.ept(1), None);
    assert_eq!(create(&mut t), Ok(1));
    assert_eq!(create(&mut t), Ok(2));
    assert_eq!(create(&mut t), Ok(3));
    // The table holds its cap of partitions, the root's included: a deposit wouldn't help.
    assert_eq!(create(&mut t), Err(Error::Invalid(Reason::NoResources)));
    assert_eq!(t.cpus.last, 3);
    assert_eq!(delete(&mut t, 2), Ok(()));
    assert_eq!(create(&mut t), Ok(2));
}

#[test]
fn a_child_starts_in_setup_with_the_next_generation_and_a_root_table_from_the_pool() {
    let mut t = table(4, 1);
    assert_eq!(create(&mut t), Ok(1));
    let root = t.child_at(1).space.root;
    assert_eq!(t.ept(1), Some(root << 12));
    assert_eq!(t.cpus.generations[&1], 1);
    assert_eq!(t.child_at(1).phase, Phase::Setup);
    assert_eq!(t.frames.table().owner(root), Owner::Pool { user: Some(1) });
    assert_eq!(create(&mut t), Err(Error::InsufficientMemory));
    assert!(t.children[2].is_none());
    assert_eq!(t.cpus.last, 1);
}

#[test]
fn the_stage_b_flag_fails_first_and_changes_nothing_on_a_platform_without_stage_b() {
    // It fails before the cap and before the pool: with no free slot, and with no pool frame.
    let mut full = table(1, 4);
    assert_eq!(create_b(&mut full), Err(Error::Invalid(Reason::Parameter)));
    assert_eq!(create(&mut full), Err(Error::Invalid(Reason::NoResources)));
    let mut empty = table(2, 0);
    assert_eq!(create_b(&mut empty), Err(Error::Invalid(Reason::Parameter)));
    assert_eq!(create(&mut empty), Err(Error::InsufficientMemory));
    // The next child takes the first slot, the first generation and the pool's frame.
    let mut t = table(4, 1);
    assert_eq!(create_b(&mut t), Err(Error::Invalid(Reason::Parameter)));
    assert!(t.children[1].is_none());
    assert_eq!(t.cpus.last, 0);
    assert_eq!(t.frames.table().owner(0x80), Owner::Pool { user: None });
    assert_eq!(create(&mut t), Ok(1));
    assert!(!t.child_at(1).apic);
}

#[test]
fn the_stage_b_flag_makes_a_stage_b_child_on_a_platform_with_stage_b() {
    let mut t = stage_b(4, 2);
    assert_eq!(create_b(&mut t), Ok(1));
    assert!(t.child_at(1).apic);
    assert_eq!(create(&mut t), Ok(2));
    assert!(!t.child_at(2).apic);
}

#[test]
fn finalize_ends_setup_once() {
    let mut t = table(4, 1);
    assert_eq!(create(&mut t), Ok(1));
    assert_eq!(finalize(&mut t, 1), Ok(()));
    assert_eq!(t.child_at(1).phase, Phase::Finalized);
    assert_eq!(finalize(&mut t, 1), Err(Error::Invalid(Reason::State)));
}

#[test]
fn a_child_tsc_offset_is_0_until_set_and_fixed_once_finalized() {
    let mut t = table(4, 1);
    assert_eq!(create(&mut t), Ok(1));
    assert_eq!(t.get_property(0, TSC_OFFSET), Ok(0));
    assert_eq!(t.get_property(1, TSC_OFFSET), Ok(0));
    assert_eq!(t.vps.tsc_offsets[&1], 0);
    assert_eq!(set(&mut t, 1, TSC_OFFSET, u64::MAX), Ok(()));
    assert_eq!(t.get_property(1, TSC_OFFSET), Ok(u64::MAX));
    assert_eq!(set(&mut t, 1, TSC_OFFSET, 5), Ok(()));
    // The VP directory has the offset for the dispatches of the child's VPs.
    assert_eq!(t.vps.tsc_offsets[&1], 5);
    assert_eq!(finalize(&mut t, 1), Ok(()));
    assert_eq!(
        set(&mut t, 1, TSC_OFFSET, 6),
        Err(Error::Invalid(Reason::State))
    );
    assert_eq!(t.get_property(1, TSC_OFFSET), Ok(5));
    assert_eq!(t.vps.tsc_offsets[&1], 5);
    assert_eq!(t.get_property(0, TSC_OFFSET), Ok(0));
}

#[test]
fn the_apic_frequency_is_a_stage_b_childs_until_its_first_vp() {
    let mut t = stage_b(4, 16);
    t.tsc_hz = 2_500_000_000;
    assert_eq!((create(&mut t), create_b(&mut t)), (Ok(1), Ok(2)));
    for p in 0..3 {
        assert_eq!(t.get_property(p, APIC_FREQUENCY), Ok(0));
    }
    // It has to be below the TSC's, and a refused value changes nothing.
    assert_eq!(set(&mut t, 2, APIC_FREQUENCY, 2_499_999_999), Ok(()));
    for value in [2_500_000_000, u64::MAX] {
        assert_eq!(
            set(&mut t, 2, APIC_FREQUENCY, value),
            Err(Error::Invalid(Reason::Value))
        );
    }
    assert_eq!(t.get_property(2, APIC_FREQUENCY), Ok(2_499_999_999));
    assert_eq!(
        set(&mut t, 1, APIC_FREQUENCY, 200_000_000),
        Err(Error::Invalid(Reason::Feature))
    );
    assert_eq!(set(&mut t, 2, APIC_FREQUENCY, 200_000_000), Ok(()));
    let vp = t.create_vp(2, 0, [0x30, 0x31], Ghost::assume_new());
    assert_eq!(vp.0, Ok(()));
    // The VP's timer counts at it: 0.08 ticks for each of the TSC's, in 64 bits after the point.
    assert_eq!(t.vps.clock_rates[&(2, 0)], 0x147a_e147_ae14_7ae1);
    assert_eq!(
        set(&mut t, 2, APIC_FREQUENCY, 0),
        Err(Error::Invalid(Reason::InUse))
    );
    // Neither property touches the other.
    assert_eq!(set(&mut t, 2, TSC_OFFSET, 5), Ok(()));
    assert_eq!(finalize(&mut t, 2), Ok(()));
    assert_eq!(t.get_property(2, APIC_FREQUENCY), Ok(200_000_000));
    assert_eq!(t.get_property(2, TSC_OFFSET), Ok(5));
    // A child without a frequency has none for its VPs' timers.
    assert_eq!(create_b(&mut t), Ok(3));
    let vp = t.create_vp(3, 0, [0x32, 0x33], Ghost::assume_new());
    assert_eq!((vp.0, t.vps.clock_rates[&(3, 0)]), (Ok(()), 0));
}

#[test]
fn partitions_have_no_other_property() {
    let mut t = table(4, 1);
    assert_eq!(create(&mut t), Ok(1));
    for p in [0, 1] {
        for prop in [0, 2, u32::MAX] {
            assert_eq!(
                t.get_property(p, prop),
                Err(Error::Invalid(Reason::Property))
            );
        }
    }
    assert_eq!(set(&mut t, 1, 2, 0), Err(Error::Invalid(Reason::Property)));
    assert_eq!(t.get_property(1, TSC_OFFSET), Ok(0));
}

#[test]
fn calls_on_the_root_or_on_missing_children_fail() {
    let mut t = table(4, 1);
    assert_eq!(create(&mut t), Ok(1));
    for p in [0, 2, 4, u64::MAX] {
        assert_eq!(t.ept(p), None);
        assert_eq!(
            set(&mut t, p, TSC_OFFSET, 1),
            Err(Error::Invalid(Reason::Partition))
        );
        assert_eq!(finalize(&mut t, p), Err(Error::Invalid(Reason::Partition)));
        assert_eq!(delete(&mut t, p), Err(Error::Invalid(Reason::Partition)));
    }
    for p in [2, 4, u64::MAX] {
        assert_eq!(
            t.get_property(p, TSC_OFFSET),
            Err(Error::Invalid(Reason::Partition))
        );
    }
}

#[test]
fn delete_retires_the_child_on_every_cpu_and_returns_its_tables_to_the_pool() {
    let mut t = table(4, 2);
    assert_eq!(create(&mut t), Ok(1));
    assert_eq!(create(&mut t), Ok(2));
    let root = t.child_at(1).space.root;
    assert_eq!(delete(&mut t, 1), Ok(()));
    assert_eq!(
        t.cpus.flushes,
        [Flush::Retire {
            partition: 1,
            generation: 2
        }]
    );
    assert_eq!(t.frames.table().owner(root), Owner::Pool { user: None });
    assert_eq!(t.ept(1), None);
    assert!(!t.cpus.generations.contains_key(&1));
    assert_eq!(delete(&mut t, 1), Err(Error::Invalid(Reason::Partition)));
    assert_eq!(create(&mut t), Ok(1));
    assert_eq!(t.cpus.generations[&1], 3);
}

#[test]
fn the_vp_directory_follows_the_children_phases() {
    let mut t = table(4, 2);
    assert_eq!(create(&mut t), Ok(1));
    assert_eq!(create(&mut t), Ok(2));
    assert_eq!(t.vps.phases[&1], Phase::Setup);
    assert_eq!(finalize(&mut t, 2), Ok(()));
    assert_eq!(t.vps.phases[&2], Phase::Finalized);
    assert_eq!(delete(&mut t, 1), Ok(()));
    assert!(!t.vps.phases.contains_key(&1));
    assert_eq!(t.vps.phases.len(), 1);
}

#[test]
fn delete_refuses_a_child_that_still_has_vps() {
    let mut t = table(4, 1);
    assert_eq!(create(&mut t), Ok(1));
    // A VP straight into the directory, as CreateVp makes one.
    t.vps.run_pages.insert((1, 0), [0x30, 0x31]);
    assert_eq!(delete(&mut t, 1), Err(Error::Invalid(Reason::InUse)));
    assert!(t.cpus.flushes.is_empty());
    assert!(t.ept(1).is_some());
    assert_eq!(t.vps.phases[&1], Phase::Setup);
}

#[test]
fn delete_refuses_a_child_that_still_maps_memory() {
    let mut t = table(4, 2);
    assert_eq!(create(&mut t), Ok(1));
    let rights = Rights {
        read: true,
        write: true,
        execute: false,
    };
    // A mapping straight into the address space, as MapGpaPages makes one.
    let Some(child) = t.children[1].as_mut() else {
        unreachable!()
    };
    assert_eq!(
        child.space.map(&mut t.frames, 1, 0x10, 0x20, rights),
        Ok(())
    );
    assert_eq!(delete(&mut t, 1), Err(Error::Invalid(Reason::InUse)));
    assert!(t.cpus.flushes.is_empty());
    assert!(t.ept(1).is_some());
}
