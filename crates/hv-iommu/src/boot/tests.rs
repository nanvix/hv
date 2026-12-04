// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::mem::VtdMem;
use crate::regs::sim::{HostFrames, host_clflush};

/// Memory for tables in host pages, which it reaches at their addresses, and which flushes its
/// writes if the host has `clflush`.
fn host_mem() -> VtdMem {
    // SAFETY: the tests' frames are host pages that only their tables use, and the memory flushes
    // only where CPUID reports `clflush`.
    unsafe { VtdMem::new(0, host_clflush()) }
}

/// An empty domain below 2^48 in host pages, with 1 GiB pages.
fn domain() -> Domain<VtdMem, HostFrames> {
    Domain::new(host_mem(), HostFrames::new(1024), 3, 1 << 48).unwrap()
}

/// The level of the page that maps `addr` to itself in the 4-level tables at `table`, read from
/// memory as a unit reads them (§3.7), or `None` if no page maps `addr`.
fn walk(mut table: u64, addr: u64) -> Option<u64> {
    let address = 0x000f_ffff_ffff_f000;
    for level in (1..=4).rev() {
        let shift = 12 + 9 * (level - 1);
        let slot = (table + ((addr >> shift) & 0x1ff) * 8) as *const u64;
        // SAFETY: the tables are host pages, which the domain under test holds.
        let entry = unsafe { slot.read_volatile() };
        if entry & 3 == 0 {
            return None;
        }
        if level == 1 || entry & 0x80 != 0 {
            assert_eq!(entry & 3, 3, "the page of {addr:#x} isn't read-write");
            let page = !((1u64 << shift) - 1);
            assert_eq!(
                entry & address & page,
                addr & page,
                "{addr:#x} isn't mapped to itself"
            );
            return Some(level);
        }
        table = entry & address;
    }
    unreachable!()
}

#[test]
fn maps_every_frame_but_those_that_it_keeps() {
    let mut d = domain();
    let keep = [
        Frames {
            start: 0x100,
            end: 0x180,
        },
        Frames {
            start: 0x4_0000,
            end: 0x4_0001,
        },
    ];
    assert_eq!(map_identity(&mut d, &keep, 1 << 36), Ok(()));
    let root = d.root();
    assert_eq!(walk(root, 0xf_f000), Some(1));
    assert_eq!(walk(root, 0x10_0000), None);
    assert_eq!(walk(root, 0x17_f000), None);
    assert_eq!(walk(root, 0x18_0000), Some(1));
    assert_eq!(walk(root, 0x20_0000), Some(2));
    assert_eq!(walk(root, 0x3fe0_0000), Some(2));
    assert_eq!(walk(root, 0x4000_0000), None);
    assert_eq!(walk(root, 0x4000_1000), Some(1));
    assert_eq!(walk(root, 0x4020_0000), Some(2));
    assert_eq!(walk(root, 0x8000_0000), Some(3));
    assert_eq!(walk(root, (1 << 48) - 0x1000), Some(3));
}

#[test]
fn maps_nothing_past_the_bound() {
    let mut d = domain();
    assert_eq!(map_identity(&mut d, &[], 0x8_0001), Ok(()));
    let root = d.root();
    assert_eq!(walk(root, 0x4000_0000), Some(3));
    assert_eq!(walk(root, 0x8000_0000), Some(1));
    assert_eq!(walk(root, 0x8000_1000), None);
}

#[test]
fn refuses_ranges_that_it_cannot_map() {
    let range = |start, end| Frames { start, end };
    let cases: [(&[Frames], u64); 5] = [
        (&[range(0x100, 0x200), range(0x180, 0x300)], 1 << 36),
        (&[range(0x200, 0x300), range(0x100, 0x180)], 1 << 36),
        (&[range(0x100, 0x100)], 1 << 36),
        (&[range(0x100, 0x200)], 0x180),
        (&[], (1 << 36) + 1),
    ];
    for (keep, bound) in cases {
        assert_eq!(
            map_identity(&mut domain(), keep, bound),
            Err(Error::Ranges),
            "{keep:x?} below {bound:#x}"
        );
    }
}
