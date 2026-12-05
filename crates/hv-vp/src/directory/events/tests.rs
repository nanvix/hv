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
