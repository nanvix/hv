// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A double of the VP directory for host tests: the phase of each slot that holds a child, and the
//! run pages of the VPs, by partition and index.

extern crate std;

use std::collections::BTreeMap;

use super::*;
use crate::partition::Phase;

#[derive(Default)]
pub struct Directory {
    pub phases: BTreeMap<u16, Phase>,
    pub run_pages: BTreeMap<(u16, u32), [u64; 2]>,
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

    fn in_run_page(&self, frame: u64) -> bool {
        self.run_pages.values().any(|pages| pages.contains(&frame))
    }
}
