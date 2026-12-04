// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::mem::{align_of, size_of};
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
                    let exits = msr == EFER || Policy.msr_exits(msr, write);
                    assert_eq!(set, exits, "MSR {msr:#x}, {write}");
                }
            }
        }
    }
}

#[test]
fn a_map_intercepts_efer_and_the_third_range_whatever_its_policy() {
    for old in [0, u64::MAX] {
        let msrpm = filled_msr(&Native, old);
        // In the first two ranges, only IA32_EFER's bits: its range starts at bit 4000h.
        let efer = 0x4000 + 2 * 0x80;
        for i in 0..0x8000 {
            let set = msrpm.words[i / 64] >> (i % 64) & 1 == 1;
            assert_eq!(set, i == efer || i == efer + 1, "bit {i:#x}");
        }
        // The third range, C001_0000h to C001_1FFFh, and the reserved fourth: bytes 1000h on.
        assert!(msrpm.words[0x200..].iter().all(|&w| w == u64::MAX));
    }
}
