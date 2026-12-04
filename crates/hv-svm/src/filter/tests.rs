// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::mem::{align_of, offset_of, size_of};
use std::boxed::Box;
use std::vec::Vec;

use super::*;

/// Intercepts writes to IA32_TIME_STAMP_COUNTER (10h), every access to IA32_EFER (C000_0080h), to
/// VM_CR (C001_0114h), and to the last MSR of each range, and COM1's ports 3F8h to 3FFh.
struct Policy;

impl FilterPolicy for Policy {
    fn msr_exits(&self, msr: u32, write: bool) -> bool {
        let every = [0xc000_0080, 0xc001_0114, 0x1fff, 0xc000_1fff, 0xc001_1fff];
        (msr == 0x10 && write) || every.contains(&msr)
    }

    fn port_exits(&self, port: u16) -> bool {
        (0x3f8..=0x3ff).contains(&port)
    }
}

/// An IOPM filled with `Policy` over memory whose every word was `old`.
fn filled(old: u64) -> Box<Iopm> {
    let mut iopm = Box::new(Iopm { words: [old; 1536] });
    iopm.fill(&Policy);
    iopm
}

/// An MSRPM filled with `Policy` over memory whose every word was `old`.
fn filled_msr(old: u64) -> Box<Msrpm> {
    let mut msrpm = Box::new(Msrpm { words: [old; 1024] });
    msrpm.fill(&Policy);
    msrpm
}

/// The bytes of a map, as they lie in memory.
fn bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

#[test]
fn the_bits_sit_where_the_processor_reads_them() {
    assert_eq!((size_of::<Iopm>(), align_of::<Iopm>()), (0x3000, 0x1000));
    // Port p is bit p % 8 of byte p / 8: COM1's ports are byte 7Fh.
    let io = bytes(&filled(0).words);
    assert_eq!((io[0x7e], io[0x7f], io[0x80]), (0, 0xff, 0));
}

#[test]
fn a_map_decides_every_port_as_its_policy_does() {
    for old in [0, u64::MAX] {
        let iopm = filled(old);
        for port in 0..=u16::MAX {
            let set = iopm.words[port as usize / 64] >> (port % 64) & 1 == 1;
            assert_eq!(set, Policy.port_exits(port), "port {port:#x}");
        }
    }
}

#[test]
fn the_bits_after_the_ports_are_set() {
    // An access that wraps past port FFFFh reads bits 10000h to 10002h, in the third frame.
    assert!(filled(0).words[1024..].iter().all(|&w| w == u64::MAX));
}

#[test]
fn the_msr_bits_sit_where_the_processor_reads_them() {
    assert_eq!((size_of::<Msrpm>(), align_of::<Msrpm>()), (0x2000, 0x1000));
    let msr = bytes(&filled_msr(0).words);
    // Two bits per MSR, the read bit and then the write bit: MSR 10h's write bit is bit 1 of
    // byte 4.
    assert_eq!(msr[4], 0b10);
    // IA32_EFER's range starts at byte 800h, and VM_CR's at byte 1000h.
    assert_eq!((msr[0x820], msr[0x1045]), (0b11, 0b11));
    // The last MSR of each range takes the top two bits of the range's last byte.
    for last in [0x7ff, 0xfff, 0x17ff] {
        assert_eq!(msr[last], 0b1100_0000);
    }
}

#[test]
fn a_map_decides_every_msr_access_as_its_policy_does() {
    for old in [0, u64::MAX] {
        let msrpm = filled_msr(old);
        for (range, first) in [0u32, 0xc000_0000, 0xc001_0000].into_iter().enumerate() {
            for msr in first..first + 0x2000 {
                for write in [false, true] {
                    let i = 0x4000 * range + 2 * (msr - first) as usize + write as usize;
                    let set = msrpm.words[i / 64] >> (i % 64) & 1 == 1;
                    assert_eq!(set, Policy.msr_exits(msr, write), "MSR {msr:#x}, {write}");
                }
            }
        }
    }
}

#[test]
fn the_reserved_msr_range_is_set() {
    // The fourth range, bytes 1800h to 1FFFh, maps no MSR.
    assert!(filled_msr(0).words[0x300..].iter().all(|&w| w == u64::MAX));
}

/// Maps filled with `Policy`, and their filter at physical address 10_0000h.
fn filter() -> (Filter, &'static Maps) {
    let maps = Box::leak(Box::new(Maps {
        io: [0; 1536],
        msr: [0; 1024],
    }));
    maps.fill(&Policy);
    let maps: &'static Maps = maps;
    // SAFETY: the test never hands the filter to a processor.
    (unsafe { Filter::new(maps, 0x10_0000) }, maps)
}

#[test]
fn a_filter_intercepts_what_its_policy_does() {
    let (filter, _) = filter();
    assert!(filter.msr_exits(0x10, true) && !filter.msr_exits(0x10, false));
    for msr in [0xc000_0080, 0xc001_0114, 0x1fff, 0xc000_1fff, 0xc001_1fff] {
        assert!(filter.msr_exits(msr, false) && filter.msr_exits(msr, true));
    }
    assert!(!filter.msr_exits(0xc000_0081, false) && !filter.msr_exits(0xc001_0115, true));
    assert!(!filter.msr_exits(0, false) && !filter.msr_exits(0x1b, true));
    assert!((0x3f8..=0x3ff).all(|port| filter.port_exits(port)));
    assert!(!filter.port_exits(0x3f7) && !filter.port_exits(0x400) && !filter.port_exits(0xffff));
}

#[test]
fn every_access_to_an_uncovered_msr_exits() {
    let (filter, _) = filter();
    // The MSRs on both sides of each gap between the ranges.
    for msr in [0x2000, 0xbfff_ffff, 0xc000_2000, 0xc000_ffff, 0xc001_2000] {
        assert!(filter.msr_exits(msr, false) && filter.msr_exits(msr, true));
    }
    assert!(filter.msr_exits(0x4000_0000, false) && filter.msr_exits(u32::MAX, true));
}

/// Intercepts every port, and no access to a covered MSR.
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
fn maps_apart_filter_like_maps_together() {
    assert_eq!(
        (size_of::<Maps>(), align_of::<Maps>(), offset_of!(Maps, msr)),
        (0x5000, 0x1000, 0x3000)
    );
    // A shared IOPM where every port exits, and an MSRPM of the partition's own.
    let io = Box::leak(Box::new(Iopm { words: [0; 1536] }));
    io.fill(&AllPorts);
    let msr = Box::leak(Box::new(Msrpm {
        words: [u64::MAX; 1024],
    }));
    msr.fill(&Policy);
    let (whole, maps) = filter();
    assert!(io.words.iter().all(|&w| w == u64::MAX) && msr.words == maps.msr);
    // SAFETY: the test never hands the filter to a processor.
    let split = unsafe { Filter::split(io, 0x20_0000, msr, 0x30_6000) };
    assert_eq!((split.io_pa(), split.msr_pa()), (0x20_0000, 0x30_6000));
    assert_eq!((whole.io_pa(), whole.msr_pa()), (0x10_0000, 0x10_3000));
    for msr in [0x10, 0x1b, 0xc000_0080, 0xc001_0114, 0x4000_0000] {
        for write in [false, true] {
            assert_eq!(split.msr_exits(msr, write), whole.msr_exits(msr, write));
        }
    }
    assert!(split.port_exits(0x60) && !whole.port_exits(0x60));
}
