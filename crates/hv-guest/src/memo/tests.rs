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

const INSN: [u8; 15] = [
    0x48, 0x8b, 0x84, 0x24, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0x90, 0xa0, 0xb0,
];

/// [`four_level`] with linear page 6 mapped to guest frame 0x9a too, and [`INSN`] at linear
/// address 0x5ffa, across the two pages.
fn crossing() -> (Racy, Features, Regs) {
    let (mut raw, features, regs) = four_level();
    let mut word = |gpa: u64, bytes: [u8; 8]| raw.words.insert(gpa, u64::from_le_bytes(bytes));
    word(0x4030, 0x9a_007u64.to_le_bytes());
    let i = INSN;
    word(0x99ff8, [0, 0, i[0], i[1], i[2], i[3], i[4], i[5]]);
    word(
        0x9a000,
        [i[6], i[7], i[8], i[9], i[10], i[11], i[12], i[13]],
    );
    word(0x9a008, [i[14], 0, 0, 0, 0, 0, 0, 0]);
    (raw, features, regs)
}

const LONG: CodeSegment = CodeSegment {
    base: 0,
    limit: 0,
    long: true,
    default_big: false,
};

#[test]
fn a_fetch_through_a_memo_reads_each_word_once() {
    let (raw, features, regs) = crossing();
    let mut memo = Memo::new();
    let r = fetch(&raw, &mut memo, &features, &regs, &LONG, 0x5ffa, false);
    assert_eq!(r.len, MAX_INSTRUCTION_LEN);
    assert_eq!(r.bytes, INSN);
    // The fetch walks each page and reads each word again, from the memo; a second read through
    // `raw` would have returned garbage.
    assert_eq!(
        raw.reads(),
        [
            (0x1000, 1),
            (0x2000, 1),
            (0x3000, 1),
            (0x4028, 1),
            (0x4030, 1),
            (0x99ff8, 1),
            (0x9a000, 1),
            (0x9a008, 1),
        ]
        .into()
    );
}

#[test]
fn a_fetch_through_a_memo_ends_at_a_word_that_cant_be_read() {
    let (mut raw, features, regs) = crossing();
    raw.unreadable.insert(0x9a000);
    let mut memo = Memo::new();
    let r = fetch(&raw, &mut memo, &features, &regs, &LONG, 0x5ffa, false);
    assert_eq!(r.len, 6);
    assert_eq!(r.bytes[..6], INSN[..6]);
    assert!(memo.holds(0x9a000) && memo.read_u64(0x9a000).is_none());
    assert!(!raw.reads().contains_key(&0x9a008));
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
