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

/// Asserts vector `v` in `e`, as the VP port does.
fn set(e: &EventWords, v: u8) {
    let (i, bits) = locate(v);
    e.set(i, bits, Ghost::assume_new(), Tracked::assume_new());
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
    let (e, ..) = EventWords::new();
    assert_eq!(
        e.snapshot(Tracked::assume_new(), Tracked::assume_new()).0,
        [0; WORDS],
        "no event at first"
    );
    set(&e, 2);
    for v in [0x20, 0xff, 0x41, 0x00] {
        set(&e, v);
    }
    assert_eq!(
        e.snapshot(Tracked::assume_new(), Tracked::assume_new()).0,
        words(true, &[0x20, 0xff, 0x41, 0x00])
    );
    e.unset(
        vector_word(0xff),
        1 << (0xff % 64),
        Ghost::assume_new(),
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    e.unset(
        NMI,
        1,
        Ghost::assume_new(),
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    assert_eq!(
        e.snapshot(Tracked::assume_new(), Tracked::assume_new()).0,
        words(false, &[0x20, 0x41, 0x00])
    );
    e.clear(Tracked::assume_new(), Tracked::assume_new());
    assert_eq!(
        e.snapshot(Tracked::assume_new(), Tracked::assume_new()).0,
        [0; WORDS]
    );
}

#[test]
fn vector_2_is_kept_in_the_nmi_word() {
    assert_eq!(locate(2), (NMI, 1), "hv-spec numbers the NMI as vector 2");
    assert_eq!(locate(0x00), (vector_word(0x00), 1));
    assert_eq!(locate(0x41), (vector_word(0x41), 1 << 1));
    assert_eq!(locate(0xff), (vector_word(0xff), 1 << 63));
    let (e, ..) = EventWords::new();
    set(&e, 2);
    assert_eq!(
        e.snapshot(Tracked::assume_new(), Tracked::assume_new()).0,
        words(true, &[])
    );
}

#[test]
fn a_second_look_reads_each_word() {
    let (e, ..) = EventWords::new();
    for v in [0x41, 2, 0xff] {
        set(&e, v);
    }
    let (w, _) = e.reread(Tracked::assume_new(), Tracked::assume_new());
    assert_eq!(w, words(true, &[0x41, 0xff]));
}

/// The words assert the vectors up to some vector, where `locate` keeps them: none while a lower
/// one isn't.
fn up_to_some_vector(w: &[u64; WORDS]) -> bool {
    let asserted = |v: u8| {
        let (i, bits) = locate(v);
        w[i] & bits != 0
    };
    (0..255).all(|v| !asserted(v + 1) || asserted(v))
}

/// The writer asserts the vectors from the lowest up, and a read of the words goes from word 0 up,
/// so a single read could find a higher word's new bits but not the lower word's earlier ones,
/// which it read before they were set. The snapshot's second read rules that out.
#[test]
fn a_snapshot_finds_the_words_as_they_were_at_one_time() {
    let (e, ..) = EventWords::new();
    std::thread::scope(|scope| {
        let writer = scope.spawn(|| {
            for v in 0..=255u8 {
                set(&e, v);
            }
        });
        while !writer.is_finished() {
            let (w, _) = e.snapshot(Tracked::assume_new(), Tracked::assume_new());
            assert!(
                up_to_some_vector(&w),
                "the writer asserts the vectors from the lowest up: {w:x?}"
            );
        }
    });
    assert_eq!(
        e.snapshot(Tracked::assume_new(), Tracked::assume_new()).0,
        [1, !(1 << 2), u64::MAX, u64::MAX, u64::MAX],
        "vector 2 is the NMI"
    );
}
