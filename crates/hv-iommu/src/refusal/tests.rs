// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::caps::Unsupported;
use crate::unit;

/// The boot pool must lie below 2^HAW, and HAW be at least 12 bits.
#[test]
fn needs_the_units_to_reach_the_boot_pool() {
    // HAW 39: the frames below 2^39.
    assert_eq!(check_pool_reach(38, 1 << 27), Ok(()));
    assert_eq!(
        check_pool_reach(38, (1 << 27) + 1),
        Err(Refusal::PoolBeyondReach)
    );
    assert_eq!(check_pool_reach(10, 0), Err(Refusal::PoolBeyondReach));
    // Past 52 bits, the frames below 2^52.
    assert_eq!(check_pool_reach(63, 1 << 40), Ok(()));
    assert_eq!(
        check_pool_reach(63, (1 << 40) + 1),
        Err(Refusal::PoolBeyondReach)
    );
}

#[test]
fn needs_clflush() {
    assert_eq!(check_clflush(CPUID_CLFLUSH), Ok(()));
    assert_eq!(check_clflush(!CPUID_CLFLUSH), Err(Refusal::NoClflush));
}

/// The last descriptor precedes IQH_REG's, around the end of the queue.
#[test]
fn finds_the_last_descriptor_that_a_unit_fetched() {
    // 128-bit descriptors in one page at 0x1000.
    assert_eq!(last_descriptor(0x1000, 0x40), 0x1030);
    assert_eq!(last_descriptor(0x1000, 0), 0x1ff0);
    // 256-bit descriptors (DW) in 2 pages (QS 1) at 0x8000.
    assert_eq!(last_descriptor(0x8801, 0x40), 0x8020);
    assert_eq!(last_descriptor(0x8801, 0), 0x9fe0);
    assert_eq!(descriptor_kind(0x5), WAIT_DESCRIPTOR);
    assert_eq!(descriptor_kind(0x2 | (1 << 9)), 0x12);
}

/// Each refusal is the line that hv logs, after `hv: error: `.
#[test]
fn says_each_refusal_as_hvs_log_does() {
    let queue = |queue| Refusal::FirmwareQueue { index: 1, queue };
    let unsupported = unit::Error::Unsupported(Unsupported::CachingMode);
    let cases = [
        (
            Refusal::PoolBeyondReach,
            "the boot pool lies beyond VT-d's reach",
        ),
        (
            Refusal::NoClflush,
            "the processor has no CLFLUSH for VT-d's tables",
        ),
        (Refusal::Start(Error::GuestWidth), "VT-d: GuestWidth"),
        (
            Refusal::Start(Error::Unit(0, unsupported)),
            "VT-d: Unit(0, Unsupported(CachingMode))",
        ),
        (
            queue(Queue::Unfetched {
                head: 0x20,
                tail: 0x40,
            }),
            "VT-d unit 1 keeps firmware's invalidation queue on; it hasn't fetched the \
             descriptors from 0x20 up to 0x40",
        ),
        (
            queue(Queue::Unread { at: 0x1030 }),
            "VT-d unit 1 keeps firmware's invalidation queue on; its last descriptor, at \
             0x1030, isn't in RAM that the entry identity map reaches",
        ),
        (
            queue(Queue::Last {
                at: 0x1030,
                kind: 0x5,
            }),
            "VT-d unit 1 keeps firmware's invalidation queue on, although its last descriptor, \
             at 0x1030, is a wait (0x5)",
        ),
        (
            queue(Queue::Last {
                at: 0x1030,
                kind: 0x2,
            }),
            "VT-d unit 1 keeps firmware's invalidation queue on; its last descriptor, at \
             0x1030, has type 0x2, not a wait (0x5)",
        ),
    ];
    for (refusal, line) in cases {
        assert_eq!(refusal.to_string(), format!("hv refuses to start: {line}"));
    }
}
