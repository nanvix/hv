// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Doubles of the ports for host tests: an address space whose translations are a map, with a
//! pool frame for its root and one for each run of 512 guest frames that it maps, the root's
//! identity maps as the frames that they hid, and CPUs and IOMMUs that record the invalidations
//! they're asked for; and memory for the pool to zero frames in.

extern crate std;

use hv_paging::mem::DirectMem;
use std::alloc::{Layout, alloc_zeroed};
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

use super::*;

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

pub struct Space {
    /// The frame of the root table, which `root` gives the address of.
    pub root: u64,
    pub translations: BTreeMap<u64, (u64, Rights)>,
    /// The table frame of each run of 512 guest frames that has translations.
    pub tables: BTreeMap<u64, u64>,
}

impl AddressSpace for Space {
    fn new(frames: &mut Frames, p: u16) -> Result<Self, NoMemory> {
        let root = frames.take(p).map_err(|_| NoMemory)?;
        Ok(Space {
            root,
            translations: BTreeMap::new(),
            tables: BTreeMap::new(),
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
        let (frame, _) = self.translations.remove(&gfn)?;
        if !self.translations.keys().any(|g| g >> 9 == gfn >> 9) {
            let table = self.tables.remove(&(gfn >> 9)).unwrap();
            frames.release(table, p).unwrap();
        }
        Some(frame)
    }

    fn protect(&mut self, gfn: u64, rights: Rights) {
        assert!(rights.read);
        self.translations.get_mut(&gfn).unwrap().1 = rights;
    }

    fn destroy(self, frames: &mut Frames, p: u16) {
        assert!(self.translations.is_empty());
        for table in self.tables.into_values() {
            frames.release(table, p).unwrap();
        }
        frames.release(self.root, p).unwrap();
    }
}

/// The root's identity map, in its EPT or its device domain: the frames that it hid. While `full`
/// is set, hides fail, as when a split finds no table.
#[derive(Default)]
pub struct RootMap {
    pub hidden: BTreeSet<u64>,
    pub full: bool,
}

impl RootMap {
    fn hide_frame(&mut self, frame: u64) -> Result<(), NoMemory> {
        if self.full {
            return Err(NoMemory);
        }
        assert!(self.hidden.insert(frame));
        Ok(())
    }

    fn reveal_frame(&mut self, frame: u64) {
        assert!(self.hidden.remove(&frame));
    }
}

impl RootEpt for RootMap {
    fn hide(&mut self, frame: u64) -> Result<(), NoMemory> {
        self.hide_frame(frame)
    }

    fn reveal(&mut self, frame: u64) {
        self.reveal_frame(frame)
    }
}

/// The root's identity domain, which counts its drains. While `stuck` is set, drains time out.
#[derive(Default)]
pub struct Domain {
    pub map: RootMap,
    pub drains: usize,
    pub stuck: bool,
}

impl Iommu for Domain {
    fn hide(&mut self, frame: u64) -> Result<(), NoMemory> {
        self.map.hide_frame(frame)
    }

    fn reveal(&mut self, frame: u64) {
        self.map.reveal_frame(frame)
    }

    fn drain(&mut self) -> Result<(), Timeout> {
        if self.stuck {
            return Err(Timeout);
        }
        self.drains += 1;
        Ok(())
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
