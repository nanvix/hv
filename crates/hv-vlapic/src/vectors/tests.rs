// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::VectorSet;

#[test]
fn starts_empty() {
    let s = VectorSet::empty();
    assert!((0..=255u8).all(|v| !s.contains(v)));
    assert_eq!(s.highest(), None);
}

#[test]
fn inserts_and_removes_one_vector() {
    let mut s = VectorSet::empty();
    s.insert(0x41);
    assert!(s.contains(0x41));
    assert!((0..=255u8).filter(|&v| v != 0x41).all(|v| !s.contains(v)));
    s.insert(0x41);
    assert!(s.contains(0x41));
    s.remove(0x41);
    assert!(!s.contains(0x41));
    s.remove(0x41);
    assert_eq!(s.highest(), None);
}

#[test]
fn highest_spans_the_words() {
    let mut s = VectorSet::empty();
    for v in [0, 3, 63, 64, 127, 128, 200, 255] {
        s.insert(v);
    }
    for expected in [255, 200, 128, 127, 64, 63, 3, 0] {
        assert_eq!(s.highest(), Some(expected));
        s.remove(expected);
    }
    assert_eq!(s.highest(), None);
}

#[test]
fn highest_of_each_single_vector() {
    for v in 0..=255u8 {
        let mut s = VectorSet::empty();
        s.insert(v);
        assert_eq!(s.highest(), Some(v));
    }
}

#[test]
fn words_hold_32_vectors_each() {
    let mut s = VectorSet::empty();
    for v in [0x21, 0x5f, 0xff] {
        s.insert(v);
    }
    assert_eq!(s.word(0), 0);
    assert_eq!(s.word(1), 1 << 1);
    assert_eq!(s.word(2), 1 << 31);
    assert_eq!(s.word(7), 1 << 31);
}
