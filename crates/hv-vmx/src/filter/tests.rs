// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::mem::{align_of, offset_of, size_of};
use std::boxed::Box;

use super::*;

/// Intercepts writes to IA32_TIME_STAMP_COUNTER (10h) and to the x2APIC ICR (830h), which every
/// filter must intercept, every access to IA32_EFER (C000_0080h) and to the last MSR of each
/// covered range, and COM1's ports 3F8h to 3FFh.
struct Policy;

impl FilterPolicy for Policy {
    fn msr_exits(&self, msr: u32, write: bool) -> bool {
        matches!(
            (msr, write),
            (0x10 | 0x830, true) | (0xc000_0080 | 0x1fff | 0xc000_1fff, _)
        )
    }

    fn port_exits(&self, port: u16) -> bool {
        (0x3f8..=0x3ff).contains(&port)
    }
}

fn filled() -> (Filter, &'static Bitmaps) {
    let bitmaps = Box::leak(Box::new(Bitmaps {
        io: [u64::MAX; 1024],
        msr: [u64::MAX; 512],
    }));
    bitmaps.fill(&Policy);
    let bitmaps: &'static Bitmaps = bitmaps;
    // SAFETY: the test never hands the filter to a processor.
    (unsafe { Filter::new(bitmaps, 0x10_0000) }, bitmaps)
}

#[test]
fn a_filter_intercepts_what_its_policy_does() {
    let (filter, _) = filled();
    assert!(filter.msr_exits(0x10, true) && !filter.msr_exits(0x10, false));
    assert!(filter.msr_exits(0xc000_0080, false) && filter.msr_exits(0xc000_0080, true));
    assert!(!filter.msr_exits(0xc000_0081, false) && !filter.msr_exits(0x1b, true));
    assert!(filter.msr_exits(0x1fff, false) && filter.msr_exits(0xc000_1fff, true));
    assert!((0x3f8..=0x3ff).all(|port| filter.port_exits(port)));
    assert!(!filter.port_exits(0x3f7) && !filter.port_exits(0x400) && !filter.port_exits(0xffff));
}

#[test]
fn every_access_to_an_uncovered_msr_exits() {
    let (filter, _) = filled();
    for msr in [0x2000, 0x4000_0000, 0xbfff_ffff, 0xc000_2000, 0xc001_0000] {
        assert!(filter.msr_exits(msr, false) && filter.msr_exits(msr, true));
    }
}

#[test]
fn the_bits_sit_where_the_processor_reads_them() {
    // `Filter::new` puts the MSR bitmap 2000h after I/O bitmap A.
    assert_eq!(
        (
            size_of::<Bitmaps>(),
            align_of::<Bitmaps>(),
            offset_of!(Bitmaps, msr)
        ),
        (0x3000, 0x1000, 0x2000)
    );
    let (_, bitmaps) = filled();
    // The write bitmap for low MSRs starts at byte 800h; MSR 10h is bit 0 of its byte 2.
    assert_eq!(bitmaps.msr[0x4010 / 64], 1 << (0x4010 % 64));
    // The x2APIC ICR is bit 0 of its byte 106h, at byte 906h: bit 48 of the word at byte 900h,
    // word 120h, which `Filter::icr_word` names.
    assert_eq!(bitmaps.msr[0x900 / 8], 1 << 48);
    // IA32_EFER is bit 0 of byte 10h of the read bitmap for high MSRs, at byte 400h.
    assert_eq!(bitmaps.msr[0x2080 / 64], 1 << (0x2080 % 64));
    // COM1 is byte 7Fh of I/O bitmap A.
    assert_eq!(bitmaps.io[0x3f8 / 64], 0xff << (0x3f8 % 64));
    assert_eq!(bitmaps.io[0x3f8 / 64 + 1], 0);
}

/// Intercepts every port, and no MSR that a bitmap covers.
struct AllPorts;

impl FilterPolicy for AllPorts {
    fn msr_exits(&self, _msr: u32, _write: bool) -> bool {
        false
    }

    fn port_exits(&self, _port: u16) -> bool {
        true
    }
}

#[test]
fn split_bitmaps_filter_like_whole_ones() {
    // Shared I/O bitmaps where every port exits, and an MSR bitmap of the partition's own.
    let io = Box::leak(Box::new(IoBitmaps { words: [0; 1024] }));
    io.fill(&AllPorts);
    let msr = Box::leak(Box::new(MsrBitmap {
        words: [u64::MAX; 512],
    }));
    msr.fill(&Policy);
    assert!(io.words.iter().all(|&w| w == u64::MAX));
    let (whole, bitmaps) = filled();
    assert_eq!(msr.words, bitmaps.msr);
    // SAFETY: the test never hands the filter to a processor.
    let split = unsafe { Filter::split(io, 0x20_0000, msr, 0x30_5000) };
    assert_eq!((split.io_pa(), split.msr_pa()), (0x20_0000, 0x30_5000));
    assert_eq!((whole.io_pa(), whole.msr_pa()), (0x10_0000, 0x10_2000));
    for msr in [0x10, 0x1b, 0xc000_0080, 0xc000_0081, 0x4000_0000] {
        for write in [false, true] {
            assert_eq!(split.msr_exits(msr, write), whole.msr_exits(msr, write));
        }
    }
    assert!(split.port_exits(0x60) && !whole.port_exits(0x60));
}
