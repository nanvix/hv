// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::mcfg::{Mcfg, McfgAllocation};
use crate::sdt;
use crate::testing::table;

fn firmware(revision: u8, segments: &[u16], tail: usize) -> Vec<u8> {
    let mut body = vec![0; 8];
    for (i, &segment) in segments.iter().enumerate() {
        body.extend_from_slice(&(0xe000_0000u64 + ((i as u64) << 28)).to_le_bytes());
        body.extend_from_slice(&segment.to_le_bytes());
        body.extend_from_slice(&[0, 0xff, 0, 0, 0, 0]);
    }
    body.extend_from_slice(&vec![0xaa; tail]);
    table(b"MCFG", revision, &body)
}

#[test]
fn the_segment_is_the_highest_one_the_firmware_does_not_list() {
    assert_eq!(segment(&FRESH), Some(0xffff));
    assert_eq!(segment(&firmware(1, &[0, 1], 0)), Some(0xffff));
    assert_eq!(segment(&firmware(1, &[0xffff, 0, 0xfffe], 0)), Some(0xfffd));
    assert_eq!(segment(&firmware(1, &[0xfffe], 0)), Some(0xffff));
}

#[test]
fn the_copy_adds_the_segment_and_drops_a_partial_allocation() {
    for (revision, expected) in [(0, 1), (1, 1), (2, 2)] {
        let t = firmware(revision, &[0, 1], 5);
        let mut out = [0xcc; 128];
        let n = copy_mcfg(&t, 0xfffe, 0x7f80_0000, &mut out, 3).unwrap();
        assert_eq!(n, 44 + 3 * 16);
        assert!(out[..3].iter().chain(&out[3 + n..]).all(|&b| b == 0xcc));
        let c = &out[3..3 + n];
        assert_eq!(sdt::validate(c, *b"MCFG", 44), Ok(c));
        assert_eq!(c[8], expected);
        assert_eq!(&c[10..44], &t[10..44]);
        let m = Mcfg::parse(c).unwrap();
        let listed = m.allocations().collect::<Vec<_>>();
        assert_eq!(
            listed[..2],
            Mcfg::parse(&t).unwrap().allocations().collect::<Vec<_>>()[..]
        );
        assert_eq!(
            listed[2],
            McfgAllocation {
                base_address: 0x7f80_0000,
                segment: 0xfffe,
                start_bus: 0,
                end_bus: 0
            }
        );
    }
}

#[test]
fn a_firmware_without_an_mcfg_gets_a_fresh_one() {
    let mut out = [0; 60];
    assert_eq!(copy_mcfg(&FRESH, 0xffff, 0x7fe0_0000, &mut out, 0), Ok(60));
    assert_eq!(sdt::validate(&out, *b"MCFG", 44), Ok(&out[..]));
    assert_eq!((out[8], &out[10..16]), (1, &b"NANVIX"[..]));
    assert_eq!(
        Mcfg::parse(&out).unwrap().allocations().collect::<Vec<_>>(),
        [McfgAllocation {
            base_address: 0x7fe0_0000,
            segment: 0xffff,
            start_bus: 0,
            end_bus: 0
        }]
    );
}

#[test]
fn the_copy_needs_room_for_the_added_allocation() {
    let t = firmware(1, &[0], 0);
    let mut out = [0xcc; 75];
    assert_eq!(copy_mcfg(&t, 0xffff, 0, &mut out, 0), Err(Error::Space));
    assert_eq!(copy_mcfg(&t, 0xffff, 0, &mut out, 76), Err(Error::Space));
    assert!(out.iter().all(|&b| b == 0xcc));
}
