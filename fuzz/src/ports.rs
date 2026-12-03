// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Doubles of hv-partition's ports. The address space, the CPUs, and the VP directory are
//! hv-partition's own, which its host tests use: fuzz/ compiles their files
//! (crates/hv-partition/src/ports/mock.rs and vps/mock.rs) as they are, so a change to a port that
//! updates them keeps the targets building, with one double per port. The root's identity maps,
//! in its EPT and in its IOMMU domain, have doubles of their own here, since a run turns their
//! failures on and off and reads what they hid while the partition table owns them: [`Switch`]es
//! make hides, splits, and drains fail, as a page-table split that finds no table and an IOTLB
//! drain that times out do, and new MTRR values cut large pages, and their [`Hidden`] sets hold
//! what they hid. Every double asserts the preconditions that its port's specification gives the
//! verified code, so a call outside them stops the run as a crash.

use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::rc::Rc;

// What hv-partition's doubles take from its `ports` and `ports::vps` modules, through
// `use super::*`. A glob import from another crate brings only public items, so the names that
// those modules import for themselves, and that the doubles use or may use, are imported here as
// well, vstd's prelude among them.
#[allow(unused_imports)]
use hv_abi_verus::diag::VpStats;
#[allow(unused_imports)]
use hv_hypercall::page::Page;
#[allow(unused_imports)]
use hv_mm::frames::Frames;
use hv_paging::mem::DirectMem;
#[allow(unused_imports)]
use hv_partition::ports::vps::*;
#[allow(unused_imports)]
use hv_partition::ports::*;
#[allow(unused_imports)]
use vstd::prelude::*;

pub use mock::{Cpus, Space};
pub use vps_mock::Directory;

/// hv-partition's doubles of the address space and the CPUs, and of the identity maps, which the
/// targets don't use.
#[path = "../../crates/hv-partition/src/ports/mock.rs"]
pub mod mock;

/// hv-partition's double of the VP directory. Both doubles' paths start from this file's
/// directory, since a path through an inline module's would cross a directory that doesn't exist.
#[path = "../../crates/hv-partition/src/ports/vps/mock.rs"]
pub mod vps_mock;
/// Memory that a pool zeroes the frames that it frees or hands back through: a buffer that holds
/// the frames below an end, at their address plus its base. It's freed when dropped, after the
/// partition table that uses it.
pub struct Ram {
    base: *mut u8,
    layout: Layout,
}

impl Ram {
    /// A zeroed buffer for the frames below `end`, which isn't 0.
    pub fn new(end: u64) -> Self {
        let bytes = end.checked_mul(0x1000);
        let size = bytes.and_then(|bytes| usize::try_from(bytes).ok());
        let size = size.expect("the frames fit in the address space");
        let layout = Layout::from_size_align(size, 0x1000).expect("the layout is valid");
        assert!(size != 0);
        // SAFETY: the layout has a nonzero size.
        let base = unsafe { alloc_zeroed(layout) };
        assert!(!base.is_null());
        Ram { base, layout }
    }

    /// The memory through which a pool reaches the frames.
    ///
    /// # Safety
    ///
    /// The pool adopts only frames below the end that [`Ram::new`] was given, and `self` outlives
    /// it.
    pub unsafe fn memory(&self) -> DirectMem {
        // SAFETY: the buffer holds the frames at their address plus its base, as the caller
        // guarantees that the pool needs, and nothing else uses them.
        unsafe { DirectMem::new(self.base as u64) }
    }
}

impl Drop for Ram {
    fn drop(&mut self) {
        // SAFETY: `new` allocated the buffer with this layout.
        unsafe { dealloc(self.base, self.layout) };
    }
}

/// A failure that the harness turns on and off while the partition table owns the double that
/// fails: each clone is the same switch.
#[derive(Clone, Default)]
pub struct Switch(Rc<Cell<bool>>);

impl Switch {
    pub fn set(&self, on: bool) {
        self.0.set(on);
    }

    fn on(&self) -> bool {
        self.0.get()
    }
}

/// The frames that one of the root's identity maps hid, which the harness reads while the
/// partition table owns the map: each clone is the same set.
#[derive(Clone, Default)]
pub struct Hidden(Rc<RefCell<BTreeSet<u64>>>);

impl Hidden {
    /// A set that holds `frames`.
    pub fn new(frames: impl IntoIterator<Item = u64>) -> Self {
        Hidden(Rc::new(RefCell::new(frames.into_iter().collect())))
    }

    pub fn contains(&self, frame: u64) -> bool {
        self.0.borrow().contains(&frame)
    }
}

/// The root's identity map, in its EPT or its device domain: the frames that it hid. While `full`
/// is on, hides fail, as when a split finds no table.
pub struct RootMap {
    pub hidden: Hidden,
    pub full: Switch,
}

impl RootMap {
    fn hide_frame(&mut self, frame: u64) -> Result<(), NoMemory> {
        if self.full.on() {
            return Err(NoMemory);
        }
        assert!(self.hidden.0.borrow_mut().insert(frame));
        Ok(())
    }

    fn reveal_frame(&mut self, frame: u64) {
        assert!(self.hidden.0.borrow_mut().remove(&frame));
    }
}

/// The root's EPT: its identity map, the address of its root table, which `Partitions::new` takes
/// only in a frame that the frame table marks as hv's, and the MTRR values that its memory types
/// follow, one value for all of them. While the map's `full` is on, splits fail too; while
/// `splits` is on, new MTRR values cut a large page.
pub struct Ept {
    pub map: RootMap,
    pub root: u64,
    pub mtrrs: u64,
    pub splits: Switch,
}

impl RootEpt for Ept {
    type Mtrrs = u64;

    fn hide(&mut self, frame: u64) -> Result<(), NoMemory> {
        self.map.hide_frame(frame)
    }

    fn reveal(&mut self, frame: u64) {
        self.map.reveal_frame(frame)
    }

    fn current_mtrrs(&self) -> &u64 {
        &self.mtrrs
    }

    fn root(&self) -> u64 {
        self.root
    }

    /// The root table's frame: the double's tables come from nowhere else.
    fn reserve_span(&self) -> (u64, u64) {
        (self.root / 4096, self.root / 4096 + 1)
    }

    fn split_mtrrs(&mut self, new: &u64) -> Result<bool, NoMemory> {
        if self.map.full.on() {
            return Err(NoMemory);
        }
        Ok(self.splits.on() && self.mtrrs != *new)
    }

    fn retype_mtrrs(&mut self, new: &u64) -> bool {
        let changed = self.mtrrs != *new;
        self.mtrrs = *new;
        changed
    }
}

/// The root's identity domain, which records no faults. While `stuck` is on, drains time out.
pub struct Domain {
    pub map: RootMap,
    pub stuck: Switch,
}

impl Iommu for Domain {
    type Fault = u64;

    /// None: the double's domain holds no tables in memory.
    fn reserve_span(&self) -> (u64, u64) {
        (0, 0)
    }

    fn hide(&mut self, frame: u64) -> Result<(), NoMemory> {
        self.map.hide_frame(frame)
    }

    fn reveal(&mut self, frame: u64) {
        self.map.reveal_frame(frame)
    }

    fn drain(&mut self) -> Result<(), Timeout> {
        if self.stuck.on() {
            return Err(Timeout);
        }
        Ok(())
    }

    fn next_fault(&mut self) -> Option<u64> {
        None
    }
}
