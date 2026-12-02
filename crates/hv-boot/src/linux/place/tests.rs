// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::{Request, Span, place};

const MIB: u64 = 1 << 20;

fn span(start: u64, end: u64) -> Span {
    Span { start, end }
}

fn request(size: u64, align: u64) -> Request {
    Request {
        size,
        align,
        min: 0,
        end: u64::MAX,
    }
}

#[test]
fn takes_the_lowest_aligned_address_of_the_first_span_with_room() {
    let free = [span(0x1000, 0x3000), span(0x10_0000, 0x40_0000)];
    assert_eq!(place(&free, &[], request(0x1000, 0x1000)), Some(0x1000));
    assert_eq!(place(&free, &[], request(0x3000, 0x1000)), Some(0x10_0000));
    assert_eq!(place(&free, &[], request(MIB, 2 * MIB)), Some(2 * MIB));
    assert_eq!(place(&free, &[], request(3 * MIB, 0x1000)), Some(MIB));
    assert_eq!(place(&free, &[], request(3 * MIB + 1, 0x1000)), None);
}

#[test]
fn keeps_within_the_bounds() {
    let free = [span(0, 16 * MIB)];
    let req = Request {
        min: MIB,
        end: 4 * MIB,
        ..request(MIB, 0x1000)
    };
    assert_eq!(place(&free, &[], req), Some(MIB));
    let req = Request {
        min: MIB + 1,
        ..req
    };
    assert_eq!(place(&free, &[], req), Some(MIB + 0x1000));
    let req = Request {
        min: 3 * MIB + 1,
        ..req
    };
    assert_eq!(place(&free, &[], req), None);
}

#[test]
fn steps_over_taken_spans() {
    let free = [span(0, 16 * MIB)];
    let taken = [span(0, MIB), span(MIB, MIB + 1), span(3 * MIB, 5 * MIB)];
    assert_eq!(place(&free, &taken, request(MIB, MIB)), Some(2 * MIB));
    assert_eq!(place(&free, &taken, request(2 * MIB, MIB)), Some(5 * MIB));
    assert_eq!(
        place(&free, &taken, request(MIB, 0x1000)),
        Some(MIB + 0x1000)
    );
    let taken = [span(0, 15 * MIB + 1)];
    assert_eq!(place(&free, &taken, request(MIB, 0x1000)), None);
}

#[test]
fn ignores_empty_and_inverted_spans() {
    let free = [
        span(MIB, MIB),
        span(4 * MIB, 2 * MIB),
        span(8 * MIB, 9 * MIB),
    ];
    assert_eq!(place(&free, &[], request(0x1000, 0x1000)), Some(8 * MIB));
    let taken = [span(8 * MIB, 8 * MIB), span(9 * MIB, 8 * MIB)];
    assert_eq!(place(&free, &taken, request(MIB, 0x1000)), Some(8 * MIB));
}
