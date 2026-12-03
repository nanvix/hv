// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A double of the VP directory for host tests: the phase of each slot that holds a child, and the
//! VPs, by partition and index, with their run pages and the pool frames of their records.

extern crate std;

use std::collections::BTreeMap;
use std::vec::Vec;

use super::*;
use crate::partition::Phase;

/// What CreateVp records of a VP: the pool frames that hold its control block, registers, and
/// XSAVE area, and its child's EPT root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub frames: Vec<u64>,
    pub ept: u64,
}

#[derive(Default)]
pub struct Directory {
    pub phases: BTreeMap<u16, Phase>,
    pub run_pages: BTreeMap<(u16, u32), [u64; 2]>,
    pub records: BTreeMap<(u16, u32), Record>,
    /// The VPs that a dispatch runs, and their CPUs.
    pub running: BTreeMap<(u16, u32), u32>,
}

impl Vps for Directory {
    fn open(&mut self, p: u16) {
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
        ept: u64,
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
        self.records.insert((p, i), Record { frames: taken, ept });
        Ok(())
    }

    fn delete(&mut self, frames: &mut Frames, p: u16, i: u32) -> Result<(), Running> {
        if let Some(&cpu) = self.running.get(&(p, i)) {
            assert_eq!(self.phases.get(&p), Some(&Phase::Finalized));
            return Err(Running { cpu });
        }
        assert!(self.run_pages.remove(&(p, i)).is_some());
        if let Some(record) = self.records.remove(&(p, i)) {
            for frame in record.frames {
                frames.release(frame, p).unwrap();
            }
        }
        Ok(())
    }
}
