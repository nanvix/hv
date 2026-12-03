// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

#[test]
fn cpu_words_round_trip() {
    for (p, g) in [
        (0, 0),
        (0, MAX_GENERATION),
        (MAX_PARTITION, 1),
        (0x3fff, 0x1234_5678),
    ] {
        let w = cpu_word(p, g);
        assert_eq!(partition_of(w), Some(p));
        assert_eq!(flushed_of(w), g);
    }
}

#[test]
fn the_initial_word_shows_no_partition() {
    assert_eq!(partition_of(0), None);
    assert_eq!(flushed_of(0), 0);
}

#[test]
fn an_empty_identifier_field_shows_no_partition_whatever_the_generation() {
    assert_eq!(partition_of(MAX_GENERATION), None);
    assert_eq!(flushed_of(MAX_GENERATION), MAX_GENERATION);
}

#[test]
fn generation_words_round_trip() {
    for g in [0, 1, MAX_GENERATION] {
        assert_eq!(read_generation(generation_word(g, false)), (g, false));
        assert_eq!(read_generation(generation_word(g, true)), (g, true));
    }
}
