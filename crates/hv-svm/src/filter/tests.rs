// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

extern crate std;

use core::mem::{align_of, size_of};
use std::boxed::Box;
use std::vec::Vec;

use super::*;

/// Intercepts COM1's ports 3F8h to 3FFh, and no MSR access.
struct Policy;

impl FilterPolicy for Policy {
    fn msr_exits(&self, _msr: u32, _write: bool) -> bool {
        false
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
