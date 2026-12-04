// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A guest memory for unit tests.

use std::collections::{BTreeMap, BTreeSet};

use crate::memory::GpaReader;

/// Guest memory that holds the 8-byte words written to it and 0 elsewhere, with words that can be
/// made unreadable.
#[derive(Default)]
pub struct TestMemory {
    words: BTreeMap<u64, u64>,
    unreadable: BTreeSet<u64>,
    all_unreadable: bool,
}

impl TestMemory {
    /// Guest memory in which no word can be read.
    pub fn unreadable() -> Self {
        TestMemory {
            all_unreadable: true,
            ..Default::default()
        }
    }

    /// Writes the 8-byte word at the 8-byte-aligned `gpa`.
    pub fn write(&mut self, gpa: u64, value: u64) {
        assert_eq!(gpa & 7, 0);
        self.words.insert(gpa, value);
    }

    /// Makes the 8-byte word at the 8-byte-aligned `gpa` unreadable.
    pub fn hide(&mut self, gpa: u64) {
        assert_eq!(gpa & 7, 0);
        self.unreadable.insert(gpa);
    }
}

impl GpaReader for TestMemory {
    fn read_u64(&self, gpa: u64) -> Option<u64> {
        assert_eq!(gpa & 7, 0);
        if self.all_unreadable || self.unreadable.contains(&gpa) {
            None
        } else {
            Some(self.words.get(&gpa).copied().unwrap_or(0))
        }
    }
}
