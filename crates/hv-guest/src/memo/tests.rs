// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

extern crate std;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

/// Guest memory that another processor rewrites as hv reads it: the first read of a word returns
/// its value, and every later read returns garbage. The words of `unreadable` can't be read.
#[derive(Default)]
struct Racy {
    words: BTreeMap<u64, u64>,
    unreadable: BTreeSet<u64>,
    reads: RefCell<BTreeMap<u64, u32>>,
}

impl Racy {
    /// How many times each word was read.
    fn reads(&self) -> BTreeMap<u64, u32> {
        self.reads.borrow().clone()
    }
}

impl RawReader for Racy {
    fn read(&self, gpa: u64) -> Option<u64> {
        assert_eq!(gpa & 7, 0);
        if self.unreadable.contains(&gpa) {
            return None;
        }
        let mut reads = self.reads.borrow_mut();
        let count = reads.entry(gpa).or_insert(0);
        *count += 1;
        Some(if *count == 1 {
            self.words.get(&gpa).copied().unwrap_or(0)
        } else {
            0xdead_beef_dead_beef
        })
    }
}

/// 4-level paging from guest frame 1, whose tables at guest frames 1 to 4 map linear page 5 to
/// guest frame 0x99.
fn four_level() -> (Racy, Features, Regs) {
    let words = [
        (0x1000, 0x2007),
        (0x2000, 0x3007),
        (0x3000, 0x4007),
        (0x4028, 0x99_007),
    ];
    let raw = Racy {
        words: words.into(),
        ..Default::default()
    };
    let features = Features {
        maxphyaddr: 39,
        page_1g: true,
        pse36: true,
        amd: false,
    };
    let regs = Regs {
        cr0: (1 << 31) | 1,
        cr3: 0x1000,
        cr4: 1 << 5,
        efer: (1 << 10) | (1 << 8),
        pdptes: [0; 4],
        pkru: 0,
        pkrs: 0,
    };
    (raw, features, regs)
}

#[test]
fn a_memo_reads_each_word_once() {
    let raw = Racy {
        words: [(0x10, 7)].into(),
        unreadable: [0x18].into(),
        ..Default::default()
    };
    let mut memo = Memo::new();
    assert!(!memo.holds(0x10));
    assert_eq!(memo.load(&raw, 0x10), Some(7));
    assert_eq!(memo.load(&raw, 0x10), Some(7));
    assert_eq!(memo.read_u64(0x10), Some(7));
    assert_eq!(raw.reads(), [(0x10, 1)].into());
    assert_eq!(memo.load(&raw, 0x18), None);
    assert!(memo.holds(0x18) && memo.read_u64(0x18).is_none());
    assert_eq!(memo.read_u64(0x20), None);
}

#[test]
fn a_full_memo_reads_no_more_words() {
    let raw = Racy::default();
    let mut memo = Memo::new();
    for k in 0..MEMO_WORDS as u64 {
        assert_eq!(memo.load(&raw, k * 8), Some(0));
    }
    let next = MEMO_WORDS as u64 * 8;
    assert_eq!(memo.load(&raw, next), None);
    assert!(!memo.holds(next));
    assert_eq!(raw.reads().len(), MEMO_WORDS);
}

#[test]
fn the_walks_of_a_call_see_one_memory() {
    let (raw, features, regs) = four_level();
    let mut memo = Memo::new();
    for la in [0x5123, 0x5ff8, 0x5000] {
        assert!(matches!(
            walk(&raw, &mut memo, &features, &regs, la),
            Ok(Mapping::Paged(t)) if t.page == 0x99_000
        ));
    }
    // Each entry was read once, although every walk needs all four and a second read of any
    // would have returned garbage.
    assert_eq!(
        raw.reads(),
        [(0x1000, 1), (0x2000, 1), (0x3000, 1), (0x4028, 1)].into()
    );
}

#[test]
fn a_walk_reports_a_word_that_cant_be_read() {
    let (mut raw, features, regs) = four_level();
    raw.unreadable.insert(0x4028);
    let mut memo = Memo::new();
    assert_eq!(
        walk(&raw, &mut memo, &features, &regs, 0x5123),
        Err(Fault::Unreadable(0x4028))
    );
    assert!(memo.holds(0x4028));
    // Linear page 6's PTE was never read, and the walk reads it now.
    assert_eq!(
        walk(&raw, &mut memo, &features, &regs, 0x6000),
        Err(Fault::NotPresent)
    );
    assert_eq!(raw.reads()[&0x4030], 1);
}
