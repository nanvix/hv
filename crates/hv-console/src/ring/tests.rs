// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{CAPACITY, LogRing};

/// The byte at stream position `position`, if the ring still keeps it.
fn at(ring: &LogRing, position: u64) -> u8 {
    assert!(position < ring.written && ring.written - position <= CAPACITY as u64);
    ring.bytes[(position % CAPACITY as u64) as usize]
}

#[test]
fn keeps_every_byte_until_full() {
    let mut ring = LogRing::empty();
    ring.write(b"hv: ");
    ring.write(b"version 0.1.0\n");
    assert_eq!(ring.written, 18);
    assert!((0..18).map(|p| at(&ring, p)).eq(*b"hv: version 0.1.0\n"));
}

#[test]
fn overwrites_the_oldest_bytes() {
    let mut ring = LogRing::empty();
    let pattern = |position: u64| (position % 251) as u8;
    let first: [u8; CAPACITY] = core::array::from_fn(|i| pattern(i as u64));
    ring.write(&first);
    ring.write(b"wrapped");
    let written = CAPACITY as u64 + 7;
    assert_eq!(ring.written, written);
    let expected = |p: u64| match p.checked_sub(CAPACITY as u64) {
        Some(i) => b"wrapped"[i as usize],
        None => pattern(p),
    };
    assert!((7..written).all(|p| at(&ring, p) == expected(p)));
}

#[test]
fn drops_writes_that_would_overflow_the_count() {
    let mut ring = LogRing::empty();
    ring.written = u64::MAX - 1;
    ring.write(b"ab");
    assert_eq!(ring.written, u64::MAX - 1);
    ring.write(b"a");
    assert_eq!(ring.written, u64::MAX);
}
