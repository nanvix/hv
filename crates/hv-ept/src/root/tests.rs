// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

const WB: u8 = 6;
const UC: u8 = 0;

const CAPS: Caps = Caps {
    page_2m: true,
    page_1g: true,
    maxphyaddr: 39,
};

fn run(start: u64, end: u64, memtype: u8) -> Run {
    let pages = (end - start) / 0x1000;
    Run {
        start,
        pages,
        memtype,
    }
}

/// RAM around hv's memory, the local APIC's page, and RAM above 4 GiB.
fn root() -> [Run; 4] {
    [
        run(0, 0x20_0000, WB),
        run(0x40_0000, 0x8000_0000, WB),
        run(0xfee0_0000, 0xfee0_1000, UC),
        run(0x1_0000_0000, 0x2_0000_0000, WB),
    ]
}

#[test]
fn check_accepts_the_roots_runs() {
    assert!(check(&root(), CAPS));
    assert!(check(&[], CAPS));
    for memtype in [0, 1, 4, 5, 6] {
        assert!(check(&[run(0x1000, 0x2000, memtype)], CAPS));
    }
}

#[test]
fn check_wants_aligned_runs_with_frames_and_a_memory_type() {
    for bad in [
        Run {
            start: 0x800,
            ..run(0, 0x1000, WB)
        },
        run(0x1000, 0x1000, WB),
        run(0x1000, 0x2000, 2),
        run(0x1000, 0x2000, 7),
    ] {
        assert!(!check(&[bad], CAPS));
    }
}

#[test]
fn check_wants_sorted_disjoint_runs() {
    let [a, b, c, d] = root();
    assert!(!check(&[a, c, b, d], CAPS));
    assert!(!check(&[a, run(0x1f_f000, 0x30_0000, WB)], CAPS));
    assert!(check(&[a, run(0x20_0000, 0x30_0000, UC)], CAPS));
}

#[test]
fn check_wants_frames_below_maxphyaddr_and_256_tib() {
    let last = run((1 << 39) - 0x1000, 1 << 39, WB);
    assert!(check(&[last], CAPS));
    assert!(!check(&[run(1 << 39, (1 << 39) + 0x1000, WB)], CAPS));
    let wide = Caps {
        maxphyaddr: 52,
        ..CAPS
    };
    assert!(check(&[run(GPA_END - 0x1000, GPA_END, WB)], wide));
    assert!(!check(&[run(GPA_END, GPA_END + 0x1000, WB)], wide));
    for maxphyaddr in [12, 53] {
        assert!(!check(&[], Caps { maxphyaddr, ..CAPS }));
    }
}
