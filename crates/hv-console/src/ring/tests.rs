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

#[test]
fn reads_from_a_position_as_much_as_fits() {
    let mut ring = LogRing::empty();
    ring.write(b"hv: version 0.1.0\n");
    assert_eq!(ring.written(), 18);
    let mut out = [0xaa; 8];
    assert_eq!(ring.read(4, &mut out, 2), (10, 0, 6));
    assert_eq!(&out, b"\xaa\xaaversio");
    let mut out = [0; 32];
    assert_eq!(ring.read(0, &mut out, 0), (18, 0, 18));
    assert_eq!(&out[..18], b"hv: version 0.1.0\n");
    assert!(out[18..].iter().all(|&b| b == 0));
}

#[test]
fn reads_from_the_oldest_kept_byte_after_an_overwrite() {
    let mut ring = LogRing::empty();
    let pattern = |position: u64| (position % 251) as u8;
    let first: [u8; CAPACITY] = core::array::from_fn(|i| pattern(i as u64));
    ring.write(&first);
    ring.write(b"wrapped");
    let mut out = [0; 4];
    assert_eq!(ring.read(3, &mut out, 0), (11, 4, 4));
    assert_eq!(out, [7, 8, 9, 10].map(pattern));
    let mut out = [0; 16];
    let end = CAPACITY as u64 + 7;
    assert_eq!(ring.read(end - 7, &mut out, 0), (end, 0, 7));
    assert_eq!(&out[..7], b"wrapped");
}

#[test]
fn reads_nothing_at_or_past_the_end() {
    let mut ring = LogRing::empty();
    ring.write(b"hv");
    let mut out = [0x55; 4];
    assert_eq!(ring.read(2, &mut out, 0), (2, 0, 0));
    assert_eq!(ring.read(9, &mut out, 1), (2, 0, 0));
    assert_eq!(ring.read(0, &mut out, 4), (0, 0, 0));
    assert_eq!(out, [0x55; 4]);
}
