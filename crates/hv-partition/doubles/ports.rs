// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Doubles of the ports for host tests: an address space whose translations are a map, with a
//! pool frame for its root and one for each run of 512 guest frames that it maps, the root's
//! identity maps as the frames that they hid, and CPUs and IOMMUs that record the invalidations
//! they're asked for; memory for the pool to zero frames in; and host RAM whose words are a map.
//! The identity maps' failures are [`Switch`]es and their hidden frames a [`Hidden`] set, which a
//! test keeps clones of, so that it can turn the failures on and off and read the sets while the
//! partition table owns the maps.

extern crate std;

use hv_mm::frames::Frames;
use hv_paging::mem::DirectMem;
use hv_partition::ports::*;
use hv_spec::prim::{Gfn, Mapping};
use std::alloc::{Layout, alloc_zeroed};
use std::cell::{Cell, RefCell};
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::vec::Vec;
use vstd::prelude::{Ghost, Map};

/// Memory that a pool zeroes the frames it frees or hands back through: a buffer that holds RAM
/// frames 0..0x100, the only ones that the tests deposit, at their address plus its base. The
/// tests never free it.
pub fn ram() -> DirectMem {
    let layout = Layout::from_size_align(0x10_0000, 0x1000).unwrap();
    // SAFETY: the layout has a nonzero size.
    let base = unsafe { alloc_zeroed(layout) };
    assert!(!base.is_null());
    // SAFETY: a pool adopts only frames that the tests deposited, RAM below 0x100, which the
    // buffer holds at their address plus its base, and nothing else uses them meanwhile.
    unsafe { DirectMem::new(base as u64) }
}

/// Host RAM that holds the 8-byte words of its map, by address, and 0 elsewhere.
#[derive(Default)]
pub struct Words(pub BTreeMap<u64, u64>);

impl HostRam for Words {
    fn load_ram(&self, addr: u64, _: Ghost<Map<Gfn, Mapping>>, _: Ghost<u64>) -> u64 {
        assert!(addr.is_multiple_of(8) && addr < 1 << 52);
        self.0.get(&addr).copied().unwrap_or(0)
    }
}

pub struct Space {
    /// The frame of the root table, which `root` gives the address of.
    pub root: u64,
    pub translations: BTreeMap<u64, (u64, Rights)>,
    /// The table frame of each run of 512 guest frames that has translations.
    pub tables: BTreeMap<u64, u64>,
    /// The first guest frames of the large mappings.
    pub large: BTreeSet<u64>,
}

impl Space {
    fn run(gfn: u64) -> core::ops::Range<u64> {
        gfn..gfn + LARGE_PAGE
    }

    fn assert_small(&self, gfn: u64) {
        assert!(!self.large.contains(&(gfn - gfn % LARGE_PAGE)));
    }
}

impl AddressSpace for Space {
    type F = hv_paging::ept::Ept;

    fn new(frames: &mut Frames, p: u16) -> Result<Self, NoMemory> {
        let root = frames.take(p).map_err(|_| NoMemory)?;
        Ok(Space {
            root,
            translations: BTreeMap::new(),
            tables: BTreeMap::new(),
            large: BTreeSet::new(),
        })
    }

    fn root(&self) -> u64 {
        self.root << 12
    }

    fn is_empty(&self) -> bool {
        self.translations.is_empty()
    }

    fn lookup(&self, gfn: u64) -> Option<(u64, Rights)> {
        self.translations.get(&gfn).copied()
    }

    fn map(
        &mut self,
        frames: &mut Frames,
        p: u16,
        gfn: u64,
        frame: u64,
        rights: Rights,
    ) -> Result<(), NoMemory> {
        assert!(gfn < MAX_GFN && rights.read && !self.translations.contains_key(&gfn));
        if let Entry::Vacant(slot) = self.tables.entry(gfn >> 9) {
            slot.insert(frames.take(p).map_err(|_| NoMemory)?);
        }
        self.translations.insert(gfn, (frame, rights));
        Ok(())
    }

    fn unmap(&mut self, frames: &mut Frames, p: u16, gfn: u64) -> Option<u64> {
        self.assert_small(gfn);
        let (frame, _) = self.translations.remove(&gfn)?;
        if !self.translations.keys().any(|g| g >> 9 == gfn >> 9) {
            let table = self.tables.remove(&(gfn >> 9)).unwrap();
            frames.release(table, p).unwrap();
        }
        Some(frame)
    }

    fn protect(&mut self, gfn: u64, rights: Rights) {
        assert!(rights.read);
        self.assert_small(gfn);
        self.translations.get_mut(&gfn).unwrap().1 = rights;
    }

    fn large_base(&self, gfn: u64) -> Option<u64> {
        let base = gfn - gfn % LARGE_PAGE;
        self.large.contains(&base).then_some(base)
    }

    fn maps_any(&self, gfn: u64) -> bool {
        assert!(gfn.is_multiple_of(LARGE_PAGE));
        // Nothing maps a guest frame from MAX_GFN on, and the run past it may not fit in a u64.
        gfn < MAX_GFN && Self::run(gfn).any(|g| self.translations.contains_key(&g))
    }

    fn map_large(
        &mut self,
        frames: &mut Frames,
        p: u16,
        gfn: u64,
        frame: u64,
        rights: Rights,
    ) -> Result<(), NoMemory> {
        assert!(gfn.is_multiple_of(LARGE_PAGE) && frame.is_multiple_of(LARGE_PAGE));
        assert!(gfn + LARGE_PAGE <= MAX_GFN);
        assert!(rights.read && Self::run(gfn).all(|g| !self.translations.contains_key(&g)));
        let table = frames.take(p).map_err(|_| NoMemory)?;
        assert!(self.tables.insert(gfn >> 9, table).is_none());
        for (i, g) in Self::run(gfn).enumerate() {
            self.translations.insert(g, (frame + i as u64, rights));
        }
        self.large.insert(gfn);
        Ok(())
    }

    fn unmap_large(&mut self, frames: &mut Frames, p: u16, gfn: u64) -> Option<u64> {
        if !self.large.remove(&gfn) {
            return None;
        }
        let (frame, _) = self.translations[&gfn];
        for g in Self::run(gfn) {
            self.translations.remove(&g);
        }
        let table = self.tables.remove(&(gfn >> 9)).unwrap();
        frames.release(table, p).unwrap();
        Some(frame)
    }

    fn protect_large(&mut self, gfn: u64, rights: Rights) {
        assert!(rights.read && self.large.contains(&gfn));
        for g in Self::run(gfn) {
            self.translations.get_mut(&g).unwrap().1 = rights;
        }
    }

    fn destroy(self, frames: &mut Frames, p: u16) {
        assert!(self.translations.is_empty() && self.tables.is_empty());
        frames.release(self.root, p).unwrap();
    }
}

/// A failure that a test turns on and off, while the partition table owns the double that fails:
/// each clone is the same switch.
#[derive(Clone, Default)]
pub struct Switch(Rc<Cell<bool>>);

impl Switch {
    pub fn set(&self, on: bool) {
        self.0.set(on);
    }

    pub fn on(&self) -> bool {
        self.0.get()
    }
}

/// The frames that one of the root's identity maps hid, which a test reads while the partition
/// table owns the map: each clone is the same set.
#[derive(Clone, Default)]
pub struct Hidden(Rc<RefCell<BTreeSet<u64>>>);

impl Hidden {
    pub fn contains(&self, frame: &u64) -> bool {
        self.0.borrow().contains(frame)
    }
}

impl FromIterator<u64> for Hidden {
    fn from_iter<T: IntoIterator<Item = u64>>(frames: T) -> Self {
        Hidden(Rc::new(RefCell::new(frames.into_iter().collect())))
    }
}

/// The frames that the root's identity map maps when it's built, by number: every frame unless a
/// test says which.
#[derive(Clone, Default)]
pub struct Reach(Option<Rc<dyn Fn(u64) -> bool>>);

impl Reach {
    pub fn new(reached: impl Fn(u64) -> bool + 'static) -> Self {
        Reach(Some(Rc::new(reached)))
    }

    fn contains(&self, frame: u64) -> bool {
        self.0.as_ref().is_none_or(|reached| reached(frame))
    }
}

/// The root's identity map, in its EPT or its device domain: the frames that it maps when it's
/// built (`reach`) and the frames that it hid since, and in the EPT, its aliases, each a page onto
/// a target frame, readable only, the address of its root table, how many frames after the root
/// table's its reserve holds, and the MTRR values that its memory types follow. While `full` is
/// on, hides and splits fail, as when a split finds no table. While `splits` is on, new MTRR
/// values cut a large page.
#[derive(Default)]
pub struct RootMap {
    pub reach: Reach,
    pub hidden: Hidden,
    pub aliases: Vec<(u64, u64)>,
    pub root: u64,
    pub reserve: u64,
    pub mtrrs: u64,
    pub full: Switch,
    pub splits: Switch,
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

impl RootEpt for RootMap {
    /// The memory types, one value for all of them.
    type Mtrrs = u64;
    type F = hv_paging::ept::Ept;

    fn hide(&mut self, frame: u64) -> Result<(), NoMemory> {
        self.hide_frame(frame)
    }

    fn reveal(&mut self, frame: u64) {
        self.reveal_frame(frame)
    }

    fn current_mtrrs(&self) -> &u64 {
        &self.mtrrs
    }

    fn root(&self) -> u64 {
        self.root
    }

    /// Each alias's page onto its target, readable only, and each frame that it reaches and hasn't
    /// hidden, onto itself, with every right.
    fn translate(&self, gfn: u64) -> Option<(u64, Rights)> {
        if let Some(&(_, target)) = self.aliases.iter().find(|&&(page, _)| page == gfn) {
            let read = Rights {
                read: true,
                write: false,
                execute: false,
            };
            return Some((target, read));
        }
        let all = Rights {
            read: true,
            write: true,
            execute: true,
        };
        (self.reach.contains(gfn) && !self.hidden.contains(&gfn)).then_some((gfn, all))
    }

    /// The root table's frame and the `reserve` frames after it: a map that never splits takes no
    /// table from them, but `Partitions::new` checks them all.
    fn reserve_span(&self) -> (u64, u64) {
        (self.root / 4096, self.root / 4096 + 1 + self.reserve)
    }

    fn split_mtrrs(&mut self, new: &u64) -> Result<bool, NoMemory> {
        if self.full.on() {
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

/// The IOMMUs' model in the host tests, which don't read the IOMMUs' registers or caches.
pub struct Unmodeled;

impl IommuModel for Unmodeled {
    type Caps = ();
    type Cache = ();
    type Pending = ();
}

/// The root's identity domain, which counts its drains and records no faults, with the frames of
/// its reserve from `reserve.0` up to `reserve.1`, none by default. While `stuck` is on, drains
/// time out. Its reveals drain if `R` is true, as AMD-Vi's do.
#[derive(Default)]
pub struct Domain<const R: bool = false> {
    pub map: RootMap,
    pub reserve: (u64, u64),
    pub drains: usize,
    pub stuck: Switch,
}

impl<const R: bool> Iommu for Domain<R> {
    type Fault = u64;
    type Caps = ();
    type Cache = ();
    type Model = Unmodeled;

    const REVEAL_DRAINS: bool = R;

    /// The double's domain takes no table from its reserve, but `Partitions::new` checks it all.
    fn reserve_span(&self) -> (u64, u64) {
        self.reserve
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
        self.drains += 1;
        Ok(())
    }

    fn next_fault(&mut self) -> Option<u64> {
        None
    }
}

/// An invalidation that the CPUs were asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flush {
    /// A wait for the CPUs that run `partition` to flush it at `generation`, its generation.
    Invalidate { partition: u16, generation: u64 },
    /// The retirement of `partition`, when the last generation issued was `generation`.
    Retire { partition: u16, generation: u64 },
}

/// The generations, as hv-shootdown's protocol keeps them, and the invalidations that the CPUs
/// were asked for. The root starts with generation 0.
pub struct Cpus {
    pub last: u64,
    pub generations: BTreeMap<u16, u64>,
    pub pending: BTreeSet<u16>,
    pub flushes: Vec<Flush>,
}

impl Default for Cpus {
    fn default() -> Self {
        Cpus {
            last: 0,
            generations: BTreeMap::from([(0, 0)]),
            pending: BTreeSet::new(),
            flushes: Vec::new(),
        }
    }
}

impl Shootdown for Cpus {
    fn create(&mut self, p: u16) -> u64 {
        self.last += 1;
        assert!(self.generations.insert(p, self.last).is_none());
        self.last
    }

    fn bump(&mut self, p: u16) -> u64 {
        self.last += 1;
        assert!(self.generations.insert(p, self.last).is_some());
        self.pending.insert(p);
        self.last
    }

    fn wait(&mut self, partition: u16) {
        assert!(self.pending.remove(&partition));
        self.flushes.push(Flush::Invalidate {
            partition,
            generation: self.generations[&partition],
        });
    }

    fn retire(&mut self, partition: u16) {
        assert!(!self.pending.contains(&partition));
        self.generations.remove(&partition).unwrap();
        self.flushes.push(Flush::Retire {
            partition,
            generation: self.last,
        });
    }
}
