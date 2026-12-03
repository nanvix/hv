// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// Test entries with 16-bit (`WIDE`) or 8-bit headers, whose first byte must not be 0xff.
struct Test<const WIDE: bool>;

impl<'a, const WIDE: bool> EntryKind<'a> for Test<WIDE> {
    type Item = (u8, usize);

    fn wide() -> bool {
        WIDE
    }

    fn valid(t: &[u8], start: usize, _end: usize) -> bool {
        t[start] != 0xff
    }

    fn decode(t: &'a [u8], start: usize, end: usize) -> (u8, usize) {
        (t[start], end - start)
    }
}

#[test]
fn yields_the_entries_that_cover_the_range() {
    let t = [0xee, 1, 2, 2, 3, 0, 0xee];
    let narrow: Vec<_> = Entries::<Test<false>>::parse(&t, 1, 6).unwrap().collect();
    assert_eq!(narrow, [(1, 2), (2, 3)]);
    let t = [7, 0, 6, 0, 0, 0, 8, 0, 4, 0];
    let wide: Vec<_> = Entries::<Test<true>>::parse(&t, 0, 10).unwrap().collect();
    assert_eq!(wide, [(7, 6), (8, 4)]);
}

#[test]
fn rejects_malformed_entries_and_ranges() {
    let zero_length: &[u8] = &[1, 0];
    let past_end: &[u8] = &[1, 4, 0];
    let partial_header: &[u8] = &[1, 2, 9];
    let invalid: &[u8] = &[0xff, 2];
    for t in [zero_length, past_end, partial_header, invalid] {
        assert!(
            Entries::<Test<false>>::parse(t, 0, t.len()).is_none(),
            "{t:?}"
        );
    }
    assert!(Entries::<Test<true>>::parse(&[1, 0, 3, 0], 0, 4).is_none());
    assert!(Entries::<Test<false>>::parse(&[1, 2], 1, 0).is_none());
    assert!(Entries::<Test<false>>::parse(&[1, 2], 0, 3).is_none());
}
