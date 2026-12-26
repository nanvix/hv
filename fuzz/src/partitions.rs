// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The `hypercalls` target: hv-partition's partition, memory, and pool calls, which hv's dispatch
//! runs for the root's VMCALLs, on arguments that the root chooses, over the port doubles.
//!
//! A run builds a partition table as hv does at boot, with a pool that holds some of the root's
//! RAM frames, and then makes calls as VMCALL executions do: a partition call on its own, or one
//! execution of a rep call, whose reps, of one memory or pool call with one header, run in order
//! until one fails, and `end_reps` ends. hv-spec gives the calls' outcomes as specification
//! functions, which have no executable form, so a run checks that no call panics, that no port is
//! called outside its specification (the doubles assert it), and a few outcomes that the calls'
//! documentation states: a successful map, unmap, or protect, of a 4 KiB page or a large one, is
//! what a query sees next; a new child's TSC offset is 0; and a frame where the dispatcher may
//! read or write a call's pages is RAM that the root's identity maps reach, which hide exactly the
//! root's RAM that it doesn't reach. The root also writes its MTRRs, which retype its EPT. A drain
//! that times out ends the run, as it stops hv.
//!
//! The table's platform runs stage B partitions or doesn't, as the input picks, whichever hv's own
//! does. A run checks that one without stage B fails CreatePartition's stage B flag with
//! INVALID_PARAMETER before the cap and the pool, as hv-spec's decoding refuses the flag there.

use std::ops::Range;

use arbitrary::Arbitrary;
use hv_mm::frames::Frames;
use hv_mm::region::{Region, RegionKind};
use hv_mm::table::FrameTable;
use hv_partition::partition::{Error, Partitions, Reason, TSC_OFFSET};
use hv_partition::ports::{LARGE_PAGE, MAX_GFN, Rights};
use vstd::prelude::Ghost;

use crate::ports::{Cpus, Directory, Domain, Hidden, Ram, Reach, RootMap, Space, Switch};

mod seeds;
#[cfg(test)]
mod tests;

pub use seeds::seeds;

pub(crate) type Table = Partitions<Space, Cpus, RootMap, Domain, Directory>;

/// What a run turns on and off, and reads, of the doubles that the partition table owns: the
/// failures of the hides and splits in the root's EPT, of the hides in its IOMMU domain, and of the
/// IOTLB drain; whether new MTRR values cut a large page; and the frames that each of those identity
/// maps hid.
#[derive(Default)]
pub(crate) struct Handles {
    pub(crate) ept_full: Switch,
    pub(crate) iommu_full: Switch,
    pub(crate) stuck: Switch,
    splits: Switch,
    ept_hidden: Hidden,
    iommu_hidden: Hidden,
}

/// The root's RAM, as in hv-partition's tests: frames 0..0x100, and 0x400..0x800, which holds two
/// large pages.
const LOW_RAM: Range<u64> = 0..0x100;
pub(crate) const HIGH_RAM: Range<u64> = 0x400..0x800;

/// hv's frames, right above the root's low RAM.
const HV: Range<u64> = 0x100..0x200;

/// The first of the root's RAM frames that hv may keep in its pool at boot.
const POOL_BASE: u64 = 0x80;

/// The limit on the frame table's frames, as in hv-partition's tests.
const FRAME_LIMIT: u64 = 1 << 24;

/// A run: the boot-time setup, and the calls.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
pub struct Input {
    /// The table's slots, the root's included, less 1, modulo 16.
    slots: u8,
    /// The pool's capacity, less 1, modulo 64.
    capacity: u8,
    /// How many RAM frames, from `POOL_BASE` on, hv keeps in its pool at boot, up to its capacity.
    boot_pool: u8,
    /// Whether the platform runs stage B partitions (hv-spec's `Platform::apic`): only then does
    /// CreatePartition take its stage B flag.
    stage_b: bool,
    calls: Vec<Call>,
}

/// A VMCALL execution.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
enum Call {
    /// CreatePartition, with its stage B flag (`FLAG_APIC`) if `apic`.
    CreatePartition {
        apic: bool,
    },
    GetPartitionProperty {
        p: Partition,
        property: Property,
    },
    SetPartitionProperty {
        p: Partition,
        property: Property,
        value: u64,
    },
    FinalizePartition {
        p: Partition,
    },
    DeletePartition {
        p: Partition,
    },
    QueryGpaPages {
        p: Partition,
        gfn: Gfn,
    },
    /// One execution of a rep call of the memory and pool calls: hv runs its reps in order until one
    /// fails, then ends them; and whether the IOTLB drain that ends them times out.
    Reps {
        call: RepCall,
        drain_times_out: bool,
    },
    /// From now on, the root's EPT fails its hides and splits, its IOMMU domain its hides, or both,
    /// as when a split finds no table, or they succeed again.
    RootMapsFull {
        ept: bool,
        iommu: bool,
    },
    /// Whether frame `frame` is RAM that the root reaches, as the dispatcher checks for the frame
    /// of a call's input or output page.
    RootRam {
        frame: Frame,
    },
    /// The root writes its MTRRs: values `mtrrs`, whose memory types cut a large page if `splits`.
    RetypeRoot {
        mtrrs: u8,
        splits: bool,
    },
}

/// A rep call of the memory and pool calls, as the root's VMCALL gives it: one call, with its
/// header and its elements (docs/abi.md, "Forms"). Rep `i` of a map, unmap, or protect works on
/// guest frame `first + i`, or with `large` on the large page from guest frame `first + 512 * i`
/// on; each rep of a map or a deposit takes its root frame from the elements.
#[derive(Arbitrary, Debug, Clone, PartialEq)]
enum RepCall {
    MapGpaPages {
        p: Partition,
        first: Gfn,
        rights: u8,
        large: bool,
        frames: Vec<Frame>,
    },
    UnmapGpaPages {
        p: Partition,
        first: Gfn,
        large: bool,
        count: u8,
    },
    ProtectGpaPages {
        p: Partition,
        first: Gfn,
        rights: u8,
        large: bool,
        count: u8,
    },
    DepositMemory {
        frames: Vec<Frame>,
    },
    WithdrawMemory {
        count: u8,
    },
}

/// A partition identifier.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Partition {
    /// One of the first 16: the root's, the children's, and slots past the table's end.
    Slot(u8),
    Any(u64),
}

impl Partition {
    fn id(self) -> u64 {
        match self {
            Partition::Slot(slot) => u64::from(slot % 16),
            Partition::Any(id) => id,
        }
    }
}

/// A partition property.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Property {
    TscOffset,
    Any(u32),
}

impl Property {
    fn code(self) -> u32 {
        match self {
            Property::TscOffset => TSC_OFFSET,
            Property::Any(code) => code,
        }
    }
}

/// A guest frame.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
enum Gfn {
    /// One of the first 2048, four runs of 512.
    Low(u16),
    /// The first of a run of 512.
    Run(u8),
    /// Near the end of the address width, below or past it.
    Top(i8),
    Any(u64),
}

impl Gfn {
    fn value(self) -> u64 {
        match self {
            Gfn::Low(gfn) => u64::from(gfn % 0x800),
            Gfn::Run(run) => u64::from(run) * LARGE_PAGE,
            Gfn::Top(offset) => MAX_GFN.wrapping_add_signed(i64::from(offset)),
            Gfn::Any(gfn) => gfn,
        }
    }
}

/// A host frame.
#[derive(Arbitrary, Debug, Clone, Copy, PartialEq)]
pub(crate) enum Frame {
    /// One of the root's RAM frames: the low ones, then the high ones.
    Ram(u16),
    /// One of hv's frames.
    Hv(u8),
    /// The first frame of one of the large pages below the end of the root's RAM: its low RAM and
    /// hv's frames, no RAM, or its high RAM.
    Large(u8),
    Any(u64),
}

impl Frame {
    pub(crate) fn value(self) -> u64 {
        match self {
            Frame::Ram(frame) => {
                let low = LOW_RAM.end - LOW_RAM.start;
                let frame = u64::from(frame) % (low + HIGH_RAM.end - HIGH_RAM.start);
                match frame.checked_sub(low) {
                    None => LOW_RAM.start + frame,
                    Some(high) => HIGH_RAM.start + high,
                }
            }
            Frame::Hv(frame) => HV.start + u64::from(frame) % (HV.end - HV.start),
            Frame::Large(page) => u64::from(page) % (HIGH_RAM.end / LARGE_PAGE) * LARGE_PAGE,
            Frame::Any(frame) => frame,
        }
    }
}

/// Whether `frame` is the root's RAM.
fn ram(frame: u64) -> bool {
    LOW_RAM.contains(&frame) || HIGH_RAM.contains(&frame)
}

/// The rights of bits 0 to 2 of `bits`: read, write, and execute.
fn rights(bits: u8) -> Rights {
    Rights {
        read: bits & 1 != 0,
        write: bits & 2 != 0,
        execute: bits & 4 != 0,
    }
}

/// The offsets of the guest frames that a map, unmap, or protect rep works on, from its `gfn` on.
fn pages(large: bool) -> Range<u64> {
    if large { 0..LARGE_PAGE } else { 0..1 }
}

/// The partition table at boot over `ram`, as hv builds it: the root's RAM and hv's frames, the
/// root's EPT with its root table in hv's first frame, and a pool that holds `boot_pool` of the
/// root's RAM frames, which the root's identity maps hide; and the handles on its doubles. The
/// table has `slots % 16 + 1` slots, the root's included, and the pool a capacity of
/// `capacity % 64 + 1` frames, on a platform that runs stage B partitions if `stage_b`.
pub(crate) fn boot(
    ram: &Ram,
    slots: u8,
    capacity: u8,
    boot_pool: u8,
    stage_b: bool,
) -> (Table, Handles) {
    let region = |range: Range<u64>, kind| Region {
        start: range.start,
        pages: range.end - range.start,
        kind,
    };
    let regions = [
        region(LOW_RAM, RegionKind::Ram),
        region(HV, RegionKind::Hv),
        region(HIGH_RAM, RegionKind::Ram),
    ];
    let capacity = usize::from(capacity % 64) + 1;
    // SAFETY: the pool adopts only the RAM frames that the root deposits, which `ram` holds, and
    // the table is dropped before `ram`.
    let memory = unsafe { ram.memory() };
    let mut frames = Frames::new(FrameTable::new(&regions, FRAME_LIMIT), capacity, memory);
    let kept = u64::from(boot_pool)
        .min(capacity as u64)
        .min(LOW_RAM.end - POOL_BASE);
    let pool = POOL_BASE..POOL_BASE + kept;
    for frame in pool.clone() {
        assert_eq!(frames.deposit(frame), Ok(()));
    }
    let handles = Handles {
        ept_hidden: pool.clone().collect(),
        iommu_hidden: pool.collect(),
        ..Handles::default()
    };
    // The root's EPT maps every frame that it hasn't hidden: the harness checks the RAM's alone.
    let ept = RootMap {
        reach: Reach::default(),
        hidden: handles.ept_hidden.clone(),
        aliases: Vec::new(),
        root: HV.start << 12,
        reserve: 0,
        mtrrs: 0,
        full: handles.ept_full.clone(),
        splits: handles.splits.clone(),
    };
    let iommu = Domain {
        map: RootMap {
            hidden: handles.iommu_hidden.clone(),
            full: handles.iommu_full.clone(),
            ..RootMap::default()
        },
        stuck: handles.stuck.clone(),
        ..Domain::default()
    };
    let slots = usize::from(slots % 16) + 1;
    let vps = Directory::default();
    let table = Partitions::new(
        frames,
        slots,
        Cpus::default(),
        ept,
        iommu,
        vps,
        None,
        None,
        &[],
        2_000_000_000,
        stage_b,
    )
    .expect("the root EPT's root table is one of hv's frames");
    (table, handles)
}

/// Runs `input`'s calls on a partition table at boot.
pub fn run(input: Input) {
    let ram = Ram::new(HIGH_RAM.end);
    let (mut table, handles) = boot(
        &ram,
        input.slots,
        input.capacity,
        input.boot_pool,
        input.stage_b,
    );
    for call in input.calls {
        if !execute(&mut table, &handles, input.stage_b, call) {
            break;
        }
    }
    // The table goes before the memory that its pool zeroes frames through.
    drop(table);
}

/// Executes `call` on a platform that runs stage B partitions if `stage_b`, and returns whether hv
/// goes on.
fn execute(table: &mut Table, handles: &Handles, stage_b: bool, call: Call) -> bool {
    match call {
        Call::CreatePartition { apic } => {
            let created = table.create_partition(apic, Ghost::assume_new()).0;
            if apic && !stage_b {
                assert_eq!(created, Err(Error::Invalid(Reason::Parameter)));
            } else if let Ok(p) = created {
                assert_eq!(table.get_property(p, TSC_OFFSET), Ok(0));
            }
        }
        Call::GetPartitionProperty { p, property } => {
            let _ = table.get_property(p.id(), property.code());
        }
        Call::SetPartitionProperty { p, property, value } => {
            let set = table.set_property(p.id(), property.code(), value, Ghost::assume_new());
            if set.0.is_ok() && property.code() == TSC_OFFSET {
                assert_eq!(table.get_property(p.id(), TSC_OFFSET), Ok(value));
            }
        }
        Call::FinalizePartition { p } => {
            let _ = table.finalize_partition(p.id(), Ghost::assume_new());
        }
        Call::DeletePartition { p } => {
            let _ = table.delete_partition(p.id(), Ghost::assume_new());
        }
        Call::QueryGpaPages { p, gfn } => {
            let _ = table.query_gpa(p.id(), gfn.value());
        }
        Call::Reps {
            call,
            drain_times_out,
        } => {
            if !execute_reps(table, call) {
                return true;
            }
            handles.stuck.set(drain_times_out);
            // A drain that times out stops hv: DMA to the deposited frames may not have ended.
            return table.end_reps().is_ok();
        }
        Call::RootMapsFull { ept, iommu } => {
            handles.ept_full.set(ept);
            handles.iommu_full.set(iommu);
        }
        Call::RootRam { frame } => {
            let frame = frame.value();
            let reached = table.root_ram(frame);
            if reached {
                assert!(ram(frame));
                assert!(matches!(table.query_gpa(0, frame), Ok(Some((to, _))) if to == frame));
            }
            // The root's identity maps hide exactly the RAM that it doesn't reach: the pool's.
            let hidden = ram(frame) && !reached;
            assert_eq!(handles.ept_hidden.contains(&frame), hidden);
            assert_eq!(handles.iommu_hidden.contains(&frame), hidden);
        }
        Call::RetypeRoot { mtrrs, splits } => {
            let (old, new) = (*table.root_mtrrs(), u64::from(mtrrs));
            handles.splits.set(splits);
            match table.retype_root(&new, Ghost::assume_new()).0 {
                // The memory types follow the one MTRR value.
                Ok(changed) => {
                    assert_eq!(*table.root_mtrrs(), new);
                    assert_eq!(changed, old != new);
                }
                Err(_) => assert_eq!(*table.root_mtrrs(), old),
            }
        }
    }
    true
}

/// The guest frames that hv-hypercall accepts in a rep call's header: `first + span` may not pass
/// 2^52.
const GFN_RANGE: u64 = 1 << 52;

/// The guest frames of the `count` reps of a map, unmap, or protect from guest frame `first` on, a
/// large page each with `large`, or `None` if there are none or they pass `GFN_RANGE`, which
/// hv-hypercall refuses before the first rep.
fn gfns(first: u64, count: usize, large: bool) -> Option<impl Iterator<Item = u64>> {
    let step = if large { LARGE_PAGE } else { 1 };
    let span = step.checked_mul(count as u64)?;
    let fits = count > 0 && first <= GFN_RANGE.checked_sub(span)?;
    fits.then(|| (0..count as u64).map(move |i| first + i * step))
}

/// Runs the reps of `call`, one execution of a rep call, in order until one fails, as hv's
/// dispatch does, and returns whether it ran any: hv-hypercall refuses a call with no reps or whose
/// guest frames pass `GFN_RANGE` before the first. After each successful map, unmap, or protect,
/// a query sees what it did.
fn execute_reps(table: &mut Table, call: RepCall) -> bool {
    match call {
        RepCall::MapGpaPages {
            p,
            first,
            rights: bits,
            large,
            frames,
        } => {
            let (p, rights) = (p.id(), rights(bits));
            let Some(gfns) = gfns(first.value(), frames.len(), large) else {
                return false;
            };
            for (gfn, frame) in gfns.zip(frames) {
                let frame = frame.value();
                let mapped = table.map_gpa(p, gfn, frame, rights, large, Ghost::assume_new());
                if mapped.0.is_err() {
                    break;
                }
                for i in pages(large) {
                    let mapping = Ok(Some((frame + i, rights)));
                    assert_eq!(table.query_gpa(p, gfn + i), mapping);
                }
            }
        }
        RepCall::UnmapGpaPages {
            p,
            first,
            large,
            count,
        } => {
            let p = p.id();
            let Some(gfns) = gfns(first.value(), usize::from(count), large) else {
                return false;
            };
            for gfn in gfns {
                if table
                    .unmap_gpa(p, gfn, large, Ghost::assume_new())
                    .0
                    .is_err()
                {
                    break;
                }
                for i in pages(large) {
                    assert_eq!(table.query_gpa(p, gfn + i), Ok(None));
                }
            }
        }
        RepCall::ProtectGpaPages {
            p,
            first,
            rights: bits,
            large,
            count,
        } => {
            let (p, rights) = (p.id(), rights(bits));
            let Some(gfns) = gfns(first.value(), usize::from(count), large) else {
                return false;
            };
            for gfn in gfns {
                let protected = table.protect_gpa(p, gfn, rights, large, Ghost::assume_new());
                if protected.0.is_err() {
                    break;
                }
                for i in pages(large) {
                    let mapping = table.query_gpa(p, gfn + i);
                    assert!(matches!(mapping, Ok(Some((_, now))) if now == rights));
                }
            }
        }
        RepCall::DepositMemory { frames } => {
            if frames.is_empty() {
                return false;
            }
            for frame in frames {
                if table
                    .deposit_memory(frame.value(), Ghost::assume_new())
                    .0
                    .is_err()
                {
                    break;
                }
            }
        }
        RepCall::WithdrawMemory { count } => {
            if count == 0 {
                return false;
            }
            for _ in 0..count {
                if table.withdraw_memory(Ghost::assume_new()).0.is_err() {
                    break;
                }
            }
        }
    }
    true
}
