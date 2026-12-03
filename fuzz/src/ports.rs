// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Doubles of hv-partition's ports, adapted from its host tests' (crates/hv-partition/src/ports/mock.rs):
//! an address space whose translations are a map, with a pool frame for its root and one for each
//! run of 512 guest frames that it maps; the root's identity maps as the frames that they hid, and
//! its EPT's memory types as one MTRR value; CPUs that keep the generations as hv-shootdown's
//! protocol does; an IOMMU that drains; and the VP directory as the children's phases. Each one
//! asserts the preconditions that its port's specification gives the verified code, so a call
//! outside them stops the run as a crash. [`Switch`]es make hides, splits, and drains fail, as a
//! page-table split that finds no table and an IOTLB drain that times out do, and new MTRR values
//! cut large pages; the harness reads what the identity maps hid through their [`Hidden`] sets,
//! while the partition table owns the doubles.

use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::cell::{Cell, RefCell};
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::rc::Rc;

use hv_mm::frames::Frames;
use hv_mm::table::PARTITIONS;
use hv_paging::mem::DirectMem;
use hv_partition::partition::Phase;
use hv_partition::ports::vps::{MAX_VPS, Running, TSC};
use hv_partition::ports::{
    AddressSpace, Iommu, LARGE_PAGE, MAX_GFN, NoMemory, Rights, RootEpt, Shootdown, Timeout, Vps,
};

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

pub struct Space {
    /// The frame of the root table, which `root` gives the address of.
    root: u64,
    translations: BTreeMap<u64, (u64, Rights)>,
    /// The table frame of each run of 512 guest frames that has translations.
    tables: BTreeMap<u64, u64>,
    /// The first guest frames of the large mappings.
    large: BTreeSet<u64>,
}

impl Space {
    fn run(gfn: u64) -> Range<u64> {
        gfn..gfn + LARGE_PAGE
    }

    fn assert_small(&self, gfn: u64) {
        assert!(!self.large.contains(&(gfn - gfn % LARGE_PAGE)));
    }
}

impl AddressSpace for Space {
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

/// The VP directory: the phase of each slot that holds a child, and the VPs, by partition and
/// index, with their run pages, the pool frames of their records, and the registers that they
/// were set to; and the VP that the lock holder holds. No dispatch runs a VP here, so none is ever
/// found running, and the host's TSC stays 0.
#[derive(Default)]
pub struct Directory {
    phases: BTreeMap<u16, Phase>,
    run_pages: BTreeMap<(u16, u32), [u64; 2]>,
    /// The pool frames that hold each VP's control block, registers, and XSAVE area.
    records: BTreeMap<(u16, u32), Vec<u64>>,
    /// The registers that the VPs' records hold, by name; the others read as their reset values.
    regs: BTreeMap<(u16, u32), BTreeMap<u32, u128>>,
    held: Option<(u16, u32)>,
}

/// A value that the double's registers never hold, as in hv-partition's double.
const INVALID: u128 = u128::MAX;

/// What register `name` reads as in the power-up state: hv-spec's `reset_value`, as
/// hv-partition's double gives it (crates/hv-partition/src/ports/vps/mock.rs), with the segments
/// in hv-abi's `SegmentRegister` format and GDTR and IDTR in its `TableRegister` format.
fn reset_value(name: u32) -> u128 {
    const RIP: u32 = 0x0002_0010;
    const RFLAGS: u32 = 0x0002_0011;
    const CR0: u32 = 0x0004_0000;
    const XFEM: u32 = 0x0004_0005;
    const DR6: u32 = 0x0005_0004;
    const DR7: u32 = 0x0005_0005;
    const ES: u32 = 0x0006_0000;
    const CS: u32 = 0x0006_0001;
    const SS: u32 = 0x0006_0002;
    const GS: u32 = 0x0006_0005;
    const LDTR: u32 = 0x0006_0006;
    const TR: u32 = 0x0006_0007;
    const IDTR: u32 = 0x0007_0000;
    const GDTR: u32 = 0x0007_0001;
    const PAT: u32 = 0x0008_0004;
    let segment = |base: u128, limit: u128, selector: u128, attributes: u128| {
        base | limit << 64 | selector << 96 | attributes << 112
    };
    match name {
        RIP => 0xfff0,
        RFLAGS => 2,
        CR0 => 0x6000_0010,
        XFEM => 1,
        DR6 => 0xffff_0ff0,
        DR7 => 0x400,
        PAT => 0x0007_0406_0007_0406,
        CS => segment(0xffff_0000, 0xffff, 0xf000, 0x9b),
        // ES, SS, DS, FS, and GS.
        ES | SS..=GS => segment(0, 0xffff, 0, 0x93),
        LDTR => segment(0, 0xffff, 0, 0x82),
        TR => segment(0, 0xffff, 0, 0x8b),
        IDTR | GDTR => 0xffff << 48,
        _ => 0,
    }
}

impl Vps for Directory {
    fn open(&mut self, p: u16) {
        assert!(0 < p && p < PARTITIONS);
        assert!(self.phases.insert(p, Phase::Setup).is_none());
    }

    fn finalize(&mut self, p: u16) {
        assert_eq!(self.phases.insert(p, Phase::Finalized), Some(Phase::Setup));
    }

    fn close(&mut self, p: u16) {
        assert!(self.is_empty(p));
        assert!(self.phases.remove(&p).is_some());
    }

    fn is_empty(&self, p: u16) -> bool {
        !self.run_pages.keys().any(|&(q, _)| q == p)
    }

    fn exists(&self, p: u16, i: u32) -> bool {
        self.run_pages.contains_key(&(p, i))
    }

    fn in_run_page(&self, frame: u64) -> bool {
        self.run_pages.values().any(|pages| pages.contains(&frame))
    }

    fn create(
        &mut self,
        frames: &mut Frames,
        p: u16,
        i: u32,
        _ept: u64,
        run_page: [u64; 2],
    ) -> Result<(), NoMemory> {
        assert_eq!(self.phases.get(&p), Some(&Phase::Setup));
        assert!(i < MAX_VPS && !self.exists(p, i) && run_page[0] != run_page[1]);
        let mut taken = Vec::new();
        while taken.len() < 3 {
            match frames.take(p) {
                Ok(frame) => taken.push(frame),
                Err(_) => {
                    for frame in taken {
                        frames.release(frame, p).unwrap();
                    }
                    return Err(NoMemory);
                }
            }
        }
        self.run_pages.insert((p, i), run_page);
        self.records.insert((p, i), taken);
        Ok(())
    }

    fn delete(&mut self, frames: &mut Frames, p: u16, i: u32) -> Result<(), Running> {
        assert!(self.run_pages.remove(&(p, i)).is_some());
        self.regs.remove(&(p, i));
        for frame in self.records.remove(&(p, i)).unwrap_or_default() {
            frames.release(frame, p).unwrap();
        }
        Ok(())
    }

    fn hold(&mut self, p: u16, i: u32) -> Result<(), Running> {
        assert_eq!(self.phases.get(&p), Some(&Phase::Finalized));
        assert!(self.exists(p, i) && self.held.is_none());
        self.held = Some((p, i));
        Ok(())
    }

    fn release(&mut self) {
        assert!(self.held.take().is_some());
    }

    fn get(&self, p: u16, i: u32, name: u32) -> u128 {
        assert!(self.exists(p, i) && name != TSC);
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        match self.regs.get(&(p, i)).and_then(|regs| regs.get(&name)) {
            Some(&value) => value,
            None => reset_value(name),
        }
    }

    fn tsc(&self) -> u64 {
        0
    }

    fn set_tsc_offset(&mut self, p: u16, _offset: u64) {
        assert!(self.phases.contains_key(&p));
    }

    fn check(&self, p: u16, i: u32, _name: u32, value: u128) -> bool {
        assert!(self.exists(p, i));
        value != INVALID
    }

    fn set(&mut self, p: u16, i: u32, name: u32, value: u128) {
        assert!(self.exists(p, i) && name != TSC && value != INVALID);
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
        self.regs.entry((p, i)).or_default().insert(name, value);
    }

    fn activate(&mut self, p: u16, i: u32) {
        assert!(self.exists(p, i));
        assert!(self.phases.get(&p) == Some(&Phase::Setup) || self.held == Some((p, i)));
    }
}

/// The generations, as hv-shootdown's protocol keeps them, and the partitions whose invalidation
/// the CPUs still owe. The root starts with generation 0.
pub struct Cpus {
    last: u64,
    generations: BTreeMap<u16, u64>,
    pending: BTreeSet<u16>,
}

impl Default for Cpus {
    fn default() -> Self {
        Cpus {
            last: 0,
            generations: BTreeMap::from([(0, 0)]),
            pending: BTreeSet::new(),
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
    }

    fn retire(&mut self, partition: u16) {
        assert!(!self.pending.contains(&partition));
        self.generations.remove(&partition).unwrap();
    }
}
