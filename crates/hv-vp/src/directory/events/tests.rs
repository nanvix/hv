// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use super::*;

/// The words that assert external interrupts `vectors`, and an NMI if `nmi`.
fn words(nmi: bool, vectors: &[u8]) -> [u64; WORDS] {
    let mut w = [0; WORDS];
    w[NMI] = nmi as u64;
    for &v in vectors {
        w[vector_word(v)] |= 1 << (v % 64);
    }
    w
}

#[test]
fn the_interrupt_is_the_highest_asserted_vector() {
    assert_eq!(
        interrupt(&words(true, &[])),
        None,
        "an NMI isn't an interrupt"
    );
    assert_eq!(interrupt(&words(false, &[0])), Some(0));
    assert_eq!(interrupt(&words(false, &[0x20, 0xff, 0x41])), Some(0xff));
    assert_eq!(interrupt(&words(false, &[63, 64])), Some(64));
    assert_eq!(interrupt(&words(false, &[0x3f, 0x80])), Some(0x80));
}

#[test]
fn a_snapshot_of_still_words_is_what_was_written() {
    let e = EventWords::new();
    assert_eq!(e.snapshot().0, [0; WORDS], "no event at first");
    e.set(NMI, 1);
    for v in [0x20, 0xff, 0x41, 0x00] {
        e.set(vector_word(v), 1 << (v % 64));
    }
    assert_eq!(e.snapshot().0, words(true, &[0x20, 0xff, 0x41, 0x00]));
    e.unset(vector_word(0xff), 1 << (0xff % 64));
    e.unset(NMI, 1);
    assert_eq!(e.snapshot().0, words(false, &[0x20, 0x41, 0x00]));
    e.clear();
    assert_eq!(e.snapshot().0, [0; WORDS]);
}

/// The words assert the vectors from some vector up: none while a higher one isn't.
fn from_some_vector_up(w: &[u64; WORDS]) -> bool {
    let asserted = |v: usize| (w[1 + v / 64] >> (v % 64)) & 1 == 1;
    (0..255).all(|v| !asserted(v) || asserted(v + 1))
}

#[test]
fn a_snapshot_finds_the_words_as_they_were_at_one_time() {
    let e = EventWords::new();
    std::thread::scope(|scope| {
        let writer = scope.spawn(|| {
            for v in (0..=255u8).rev() {
                e.set(vector_word(v), 1 << (v % 64));
            }
        });
        while !writer.is_finished() {
            let (w, _) = e.snapshot();
            assert!(
                from_some_vector_up(&w),
                "the writer asserts the vectors from the highest down: {w:x?}"
            );
        }
    });
    assert_eq!(e.snapshot().0, [0, u64::MAX, u64::MAX, u64::MAX, u64::MAX]);
}
