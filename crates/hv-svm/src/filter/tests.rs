// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::mem::{align_of, offset_of, size_of};
use std::boxed::Box;
use std::vec::Vec;

use super::*;

/// Intercepts writes to IA32_TIME_STAMP_COUNTER (10h), every access to the last MSR of each of the
/// first two ranges, and COM1's ports 3F8h to 3FFh.
struct Policy;

impl FilterPolicy for Policy {
    fn msr_exits(&self, msr: u32, write: bool) -> bool {
        (msr == 0x10 && write) || msr == 0x1fff || msr == 0xc000_1fff
    }

    fn port_exits(&self, port: u16) -> bool {
        (0x3f8..=0x3ff).contains(&port)
    }
}

/// Lets every MSR access and every port run natively.
struct Native;

impl FilterPolicy for Native {
    fn msr_exits(&self, _msr: u32, _write: bool) -> bool {
        false
    }

    fn port_exits(&self, _port: u16) -> bool {
        false
    }
}

/// Intercepts every port and the writes to IA32_EFER and IA32_DEBUGCTL, and lets the other MSR
/// accesses run natively.
struct KeptWrites;

impl FilterPolicy for KeptWrites {
    fn msr_exits(&self, msr: u32, write: bool) -> bool {
        (msr == EFER || msr == DEBUGCTL) && write
    }

    fn port_exits(&self, _port: u16) -> bool {
        true
    }
}

/// `P`'s decisions, but for the x2APIC ICR's writes, which exit, as every filter's must
/// (`Filter::new`).
struct Icr<'a, P>(&'a P);

impl<P: FilterPolicy> FilterPolicy for Icr<'_, P> {
    fn msr_exits(&self, msr: u32, write: bool) -> bool {
        (msr == ICR && write) || self.0.msr_exits(msr, write)
    }

    fn port_exits(&self, port: u16) -> bool {
        self.0.port_exits(port)
    }
}

/// An IOPM filled with `Policy` over memory whose every word was `old`.
fn filled(old: u64) -> Box<Iopm> {
    let mut iopm = Box::new(Iopm { words: [old; 1536] });
    iopm.fill(&Policy);
    iopm
}

/// An MSRPM filled with `policy` over memory whose every word was `old`.
fn filled_msr(policy: &impl FilterPolicy, old: u64) -> Box<Msrpm> {
    let mut msrpm = Box::new(Msrpm { words: [old; 1024] });
    msrpm.fill(policy);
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
    let msr = bytes(&filled_msr(&Policy, 0).words);
    // Two bits per MSR, the read bit and then the write bit: MSR 10h's write bit is bit 1 of
    // byte 4.
    assert_eq!(msr[4], 0b10);
    // The last MSR of each of the first two ranges takes the top two bits of its last byte.
    assert_eq!((msr[0x7ff], msr[0xfff]), (0b1100_0000, 0b1100_0000));
    // IA32_EFER's bits are bits 0 and 1 of byte 820h, in the range that starts at byte 800h.
    assert_eq!(msr[0x820], 0b11);
    // IA32_DEBUGCTL's write bit is bit 3 of byte 76h, its read bit clear under `Policy`.
    assert_eq!(msr[0x76], 0b1000);
}

#[test]
fn a_map_decides_every_covered_msr_access_as_its_policy_does() {
    for old in [0, u64::MAX] {
        let msrpm = filled_msr(&Policy, old);
        for (range, first) in [0u32, 0xc000_0000].into_iter().enumerate() {
            for msr in first..first + 0x2000 {
                for write in [false, true] {
                    let i = 0x4000 * range + 2 * (msr - first) as usize + write as usize;
                    let set = msrpm.words[i / 64] >> (i % 64) & 1 == 1;
                    let kept = msr == EFER || (msr == DEBUGCTL && write);
                    let exits = kept || Policy.msr_exits(msr, write);
                    assert_eq!(set, exits, "MSR {msr:#x}, {write}");
                }
            }
        }
    }
}

#[test]
fn a_map_intercepts_the_kept_accesses_and_the_third_range_whatever_its_policy() {
    for old in [0, u64::MAX] {
        let msrpm = filled_msr(&Native, old);
        // In the first two ranges, only IA32_EFER's bits, in the range that starts at bit 4000h,
        // and IA32_DEBUGCTL's write bit.
        let (efer, debugctl_write) = (0x4000 + 2 * 0x80, 2 * 0x1d9 + 1);
        for i in 0..0x8000 {
            let set = msrpm.words[i / 64] >> (i % 64) & 1 == 1;
            let kept = i == efer || i == efer + 1 || i == debugctl_write;
            assert_eq!(set, kept, "bit {i:#x}");
        }
        // The third range, C001_0000h to C001_1FFFh, and the reserved fourth: bytes 1000h on.
        assert!(msrpm.words[0x200..].iter().all(|&w| w == u64::MAX));
    }
}

/// Maps filled with `policy`, but for the x2APIC ICR's writes, which exit (`Icr`), and their filter
/// at physical address 10_0000h.
fn filter(policy: &impl FilterPolicy) -> (Filter, &'static Maps) {
    let maps = Box::leak(Box::new(Maps {
        io: [0; 1536],
        msr: [0; 1024],
    }));
    let kept = maps.fill(&Icr(policy));
    let maps: &'static Maps = maps;
    // SAFETY: the test never hands the filter to a processor.
    (unsafe { Filter::new(maps, 0x10_0000, kept) }, maps)
}

#[test]
fn a_filter_intercepts_what_its_policy_does() {
    let (filter, _) = filter(&Policy);
    assert!(filter.msr_exits(0x10, true) && !filter.msr_exits(0x10, false));
    for msr in [0x1fff, 0xc000_1fff] {
        assert!(filter.msr_exits(msr, false) && filter.msr_exits(msr, true));
    }
    assert!(!filter.msr_exits(0, false) && !filter.msr_exits(0x1b, true));
    assert!(!filter.msr_exits(0xc000_0081, false) && !filter.msr_exits(0xc000_0100, true));
    assert!((0x3f8..=0x3ff).all(|port| filter.port_exits(port)));
    assert!(!filter.port_exits(0x3f7) && !filter.port_exits(0x400) && !filter.port_exits(0xffff));
}

#[test]
fn the_icrs_write_bit_sits_where_the_machine_reads_it() {
    // The x2APIC ICR's write bit is bit 33 of word 41h, which hv-intrinsics' `vmrun_guest` reads
    // (`svm_interrupts_ready`), and its read bit, bit 32, stays clear.
    let (native, maps) = filter(&Native);
    assert!(native.msr_exits(ICR, true) && !native.msr_exits(ICR, false));
    assert_eq!(maps.msr[0x41] >> 32 & 0b11, 0b10);
}

#[test]
fn a_filter_keeps_its_policys_efer_decisions() {
    // IA32_EFER's two bits, which every filled MSRPM sets: bits 4100h and 4101h, the low two bits
    // of word 104h.
    let bits = |maps: &Maps| maps.msr[0x104] & 0b11;
    let (native, maps) = filter(&Policy);
    assert!(!native.msr_exits(EFER, false) && !native.msr_exits(EFER, true));
    assert_eq!(bits(maps), 0b11);
    let (writes, maps) = filter(&KeptWrites);
    assert!(!writes.msr_exits(EFER, false) && writes.msr_exits(EFER, true));
    assert_eq!(bits(maps), 0b11);
}

#[test]
fn a_filter_keeps_its_policys_debugctl_write_decision() {
    // IA32_DEBUGCTL's write bit, which every filled MSRPM sets: bit 3B3h, bit 51 of word Eh.
    let bit = |maps: &Maps| maps.msr[0xe] >> 51 & 1;
    let (native, maps) = filter(&Native);
    assert!(!native.msr_exits(DEBUGCTL, false) && !native.msr_exits(DEBUGCTL, true));
    assert_eq!(bit(maps), 1);
    let (writes, maps) = filter(&KeptWrites);
    assert!(!writes.msr_exits(DEBUGCTL, false) && writes.msr_exits(DEBUGCTL, true));
    assert_eq!(bit(maps), 1);
}

#[test]
fn every_access_to_an_uncovered_msr_exits() {
    let (filter, _) = filter(&Native);
    // The MSRs on both sides of each gap between the ranges, and the last MSR.
    for msr in [0x2000, 0xbfff_ffff, 0xc000_2000, 0xc001_2000, u32::MAX] {
        assert!(filter.msr_exits(msr, false) && filter.msr_exits(msr, true));
    }
    // The MSRPM's third range: its ends, VM_CR, and VM_HSAVE_PA.
    for msr in [0xc001_0000, 0xc001_0114, 0xc001_0117, 0xc001_1fff] {
        assert!(filter.msr_exits(msr, false) && filter.msr_exits(msr, true));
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
    io.fill(&KeptWrites);
    let msr = Box::leak(Box::new(Msrpm {
        words: [u64::MAX; 1024],
    }));
    let kept = msr.fill(&Icr(&Policy));
    let (whole, maps) = filter(&Policy);
    assert!(io.words.iter().all(|&w| w == u64::MAX) && msr.words == maps.msr);
    // SAFETY: the test never hands the filter to a processor.
    let split = unsafe { Filter::split(io, 0x20_0000, msr, 0x30_6000, kept) };
    assert_eq!((split.io_pa(), split.msr_pa()), (0x20_0000, 0x30_6000));
    assert_eq!((whole.io_pa(), whole.msr_pa()), (0x10_0000, 0x10_3000));
    for msr in [0x10, 0x1b, EFER, 0xc000_0081, 0xc001_0114, 0x4000_0000] {
        for write in [false, true] {
            assert_eq!(split.msr_exits(msr, write), whole.msr_exits(msr, write));
        }
    }
    assert!(split.port_exits(0x60) && !whole.port_exits(0x60));
}
