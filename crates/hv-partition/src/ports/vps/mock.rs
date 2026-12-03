// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A double of the VP directory for host tests: the phase of each slot that holds a child.

extern crate std;

use std::collections::BTreeMap;

use super::*;
use crate::partition::Phase;

#[derive(Default)]
pub struct Directory {
    pub phases: BTreeMap<u16, Phase>,
}

impl Vps for Directory {
    fn open(&mut self, p: u16) {
        assert!(self.phases.insert(p, Phase::Setup).is_none());
    }

    fn finalize(&mut self, p: u16) {
        assert_eq!(self.phases.insert(p, Phase::Finalized), Some(Phase::Setup));
    }

    fn close(&mut self, p: u16) {
        assert!(self.phases.remove(&p).is_some());
    }
}
