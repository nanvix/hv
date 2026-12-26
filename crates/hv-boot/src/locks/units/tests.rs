// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::vec;
use alloc::vec::Vec;

use super::{Refusal, Registers, Unit, check};

/// Where firmware puts the window and the units on these processors.
const WINDOW: u64 = 0xfedc_0000;
const DEFAULT: u64 = 0xfed9_1000;
const GRAPHICS: u64 = 0xfed9_0000;
const IMAGING: u64 = 0xfed9_2000;
const THUNDERBOLT: [u64; 2] = [0xfed8_4000, 0xfed8_5000];

/// The units that a complete DMAR lists, in some order.
const LISTED: [u64; 5] = [THUNDERBOLT[0], THUNDERBOLT[1], GRAPHICS, IMAGING, DEFAULT];

/// The functions that are there, each with its IDs, what the registers read, and the end of the
/// memory that hv reads.
struct Machine {
    functions: Vec<(u8, u32)>,
    pciexbar: u32,
    mchbar: u64,
    gfxvtbar: u64,
    vtdpvc0bar: u64,
    ipuvtdbar: u64,
    ports: [u64; 4],
    end: u64,
}

impl Registers for Machine {
    fn end(&self) -> u64 {
        self.end
    }

    fn config(&self, function: u8, offset: u8) -> u32 {
        let Some((_, ids)) = self.functions.iter().find(|(there, _)| *there == function) else {
            return u32::MAX;
        };
        match (function, offset) {
            (_, 0) => *ids,
            (0x00, 0x48) => self.mchbar as u32,
            (0x00, 0x4c) => (self.mchbar >> 32) as u32,
            (0x00, 0x60) => self.pciexbar,
            (0x28, 0xf0) => self.ipuvtdbar as u32,
            (0x28, 0xf4) => (self.ipuvtdbar >> 32) as u32,
            _ => panic!("read {offset:#x} of {function:#x}"),
        }
    }

    fn memory(&self, address: u64) -> u64 {
        match address.checked_sub(self.mchbar & !1) {
            Some(0x5400) => self.gfxvtbar,
            Some(0x5410) => self.vtdpvc0bar,
            Some(at @ (0x7888 | 0x7890 | 0x7898 | 0x78a0)) => {
                self.ports[(at as usize - 0x7888) / 8]
            }
            _ => panic!("read {address:#x}"),
        }
    }
}

/// The IDs of a host bridge of the 11th generation, and of its first two Thunderbolt ports.
const ELEVENTH: u32 = 0x9a14_8086;
const PORTS: [u32; 2] = [0x9a23_8086, 0x9a25_8086];

/// A laptop of the 11th generation, with its graphics, the imaging unit, two Thunderbolt ports, and
/// all their units on.
fn laptop() -> Machine {
    Machine {
        functions: vec![
            (0x00, ELEVENTH),
            (0x10, 0x9a49_8086),
            (0x28, 0x9a19_8086),
            (0x38, PORTS[0]),
            (0x39, PORTS[1]),
        ],
        pciexbar: 0xc000_0001,
        mchbar: WINDOW | 1,
        gfxvtbar: GRAPHICS | 1,
        vtdpvc0bar: DEFAULT | 1,
        ipuvtdbar: IMAGING | 1,
        ports: [THUNDERBOLT[0] | 1, THUNDERBOLT[1] | 1, 0, 0],
        end: 1 << 32,
    }
}

/// [`laptop`], changed by `change`.
fn but(change: impl FnOnce(&mut Machine)) -> Machine {
    let mut machine = laptop();
    change(&mut machine);
    machine
}

/// [`LISTED`] without `base`.
fn without(base: u64) -> Vec<u64> {
    LISTED.into_iter().filter(|other| *other != base).collect()
}

#[test]
fn takes_a_dmar_that_lists_the_unit_of_every_device() {
    assert_eq!(check(&laptop(), &LISTED, Some(IMAGING)), Ok(None));
    // Where none of the devices is there, their units don't matter, not even those that are on.
    let bare = but(|m| m.functions = vec![(0x00, ELEVENTH)]);
    assert_eq!(check(&bare, &[DEFAULT], None), Ok(None));
}

#[test]
fn refuses_a_dmar_that_leaves_a_unit_out() {
    for (unit, at) in [
        (Unit::Default, DEFAULT),
        (Unit::Graphics, GRAPHICS),
        (Unit::Imaging, IMAGING),
        (Unit::Thunderbolt(1), THUNDERBOLT[1]),
    ] {
        let refusal = Refusal::UnitLeftOut { unit, at };
        assert_eq!(check(&laptop(), &without(at), None), Err(refusal));
    }
    // The base is all of bits 41:12, so a unit elsewhere doesn't pass for the listed one.
    let (unit, at) = (Unit::Graphics, 1 << 41 | GRAPHICS);
    let moved = but(|m| m.gfxvtbar = at | 1);
    let refusal = Refusal::UnitLeftOut { unit, at };
    assert_eq!(check(&moved, &LISTED, None), Err(refusal));
}

#[test]
fn refuses_a_unit_that_is_off_though_its_device_is_there() {
    let off = |unit, bar| Err(Refusal::UnitOff { unit, bar });
    let graphics = but(|m| m.gfxvtbar = GRAPHICS);
    let default = but(|m| m.vtdpvc0bar = 0);
    let port = but(|m| m.ports[1] = 0);
    for (machine, refusal) in [
        (graphics, off(Unit::Graphics, GRAPHICS)),
        (default, off(Unit::Default, 0)),
        (port, off(Unit::Thunderbolt(1), 0)),
    ] {
        assert_eq!(check(&machine, &LISTED, None), refusal);
    }
}

#[test]
fn takes_the_dmars_word_where_ipuvtdbar_is_off() {
    let off = but(|m| m.ipuvtdbar = 0);
    assert_eq!(check(&off, &LISTED, Some(IMAGING)), Ok(Some(0)));
    let (unit, bar) = (Unit::Imaging, 0);
    let refusal = Refusal::UnitOff { unit, bar };
    assert_eq!(check(&off, &LISTED, None), Err(refusal));
    // The DMAR has the imaging unit on another device's unit, which can't be its own.
    let refusal = Refusal::UnitsShareBase { unit, at: DEFAULT };
    assert_eq!(check(&off, &LISTED, Some(DEFAULT)), Err(refusal));
}

#[test]
fn finds_a_thunderbolt_ports_unit_by_the_ports_id() {
    // Firmware turned the first port off, and gave its number to the second.
    let second = but(|m| m.functions = vec![(0x00, ELEVENTH), (0x38, PORTS[1])]);
    assert_eq!(check(&second, &without(THUNDERBOLT[0]), None), Ok(None));
    let first = but(|m| {
        m.functions = vec![(0x00, ELEVENTH), (0x38, PORTS[0])];
        m.ports[0] = 0;
    });
    let (unit, bar) = (Unit::Thunderbolt(0), 0);
    let refusal = Refusal::UnitOff { unit, bar };
    assert_eq!(check(&first, &LISTED, None), Err(refusal));
    // The first port of the 11th generation's H line, whose host bridges hv doesn't know.
    let other = but(|m| m.functions[4].1 = 0x9a2b_8086);
    let refusal = Refusal::UnknownPort {
        function: 1,
        vendor: 0x8086,
        device: 0x9a2b,
    };
    assert_eq!(check(&other, &LISTED, None), Err(refusal));
}

#[test]
fn refuses_thunderbolt_ports_that_may_be_in_another_segment() {
    // From 512 MB on, the configuration window has a second segment.
    for (length, taken) in [(0, true), (1, true), (2, true), (3, false), (7, false)] {
        let pciexbar = 0xc000_0001 | length << 1;
        let machine = but(|m| m.pciexbar = pciexbar);
        let refusal = Refusal::SecondSegment { pciexbar };
        let expected = if taken { Ok(None) } else { Err(refusal) };
        assert_eq!(check(&machine, &LISTED, None), expected);
    }
}

#[test]
fn compares_no_thunderbolt_unit_on_later_generations() {
    let twelfth = but(|m| {
        m.functions[0].1 = 0x4641_8086;
        m.functions[3].1 = 0x466e_8086;
        m.pciexbar = 0xc000_0007;
        m.ports = [0; 4];
    });
    assert_eq!(check(&twelfth, &LISTED, None), Ok(None));
}

#[test]
fn refuses_two_units_at_one_base() {
    let refusal = |unit, at| Err(Refusal::UnitsShareBase { unit, at });
    let shared = but(|m| m.gfxvtbar = DEFAULT | 1);
    assert_eq!(
        check(&shared, &LISTED, None),
        refusal(Unit::Graphics, DEFAULT)
    );
    // Two ports with one ID, too, would share a unit.
    let shared = but(|m| m.functions[4].1 = PORTS[0]);
    let twice = refusal(Unit::Thunderbolt(0), THUNDERBOLT[0]);
    assert_eq!(check(&shared, &LISTED, None), twice);
}

#[test]
fn refuses_a_window_that_hv_cant_read() {
    let refusal = |mchbar| Err(Refusal::Mchbar { mchbar });
    let off = but(|m| m.mchbar = WINDOW);
    assert_eq!(check(&off, &LISTED, None), refusal(WINDOW));
    // hv must reach all of the window's 128 KiB.
    let reach = |end| but(|m| m.end = end);
    let end = WINDOW + 0x2_0000;
    assert_eq!(check(&reach(end), &LISTED, None), Ok(None));
    assert_eq!(check(&reach(end - 1), &LISTED, None), refusal(WINDOW | 1));
    assert_eq!(
        check(&reach(WINDOW - 1), &LISTED, None),
        refusal(WINDOW | 1)
    );
}
