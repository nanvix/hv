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

/// The host bridge's IDs, the functions that are there, what the registers read, and the end of the
/// memory that hv reads.
struct Machine {
    ids: u32,
    functions: Vec<u8>,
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
        if !self.functions.contains(&function) {
            return u32::MAX;
        }
        match (function, offset) {
            (_, 0) => self.ids,
            (0x00, 0x48) => self.mchbar as u32,
            (0x00, 0x4c) => (self.mchbar >> 32) as u32,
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

/// A laptop of the 11th generation, with its graphics, the imaging unit, two Thunderbolt ports, and
/// all their units on.
fn laptop() -> Machine {
    Machine {
        ids: 0x9a14_8086,
        functions: vec![0x00, 0x10, 0x28, 0x38, 0x39],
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
    assert_eq!(check(&laptop(), &LISTED, true), Ok(None));
    // Where none of the devices is there, their units don't matter, not even those that are on.
    let bare = but(|m| m.functions = vec![0x00]);
    assert_eq!(check(&bare, &[DEFAULT], false), Ok(None));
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
        assert_eq!(check(&laptop(), &without(at), true), Err(refusal));
    }
    // The base is all of bits 41:12, so a unit elsewhere doesn't pass for the listed one.
    let (unit, at) = (Unit::Graphics, 1 << 41 | GRAPHICS);
    let moved = but(|m| m.gfxvtbar = at | 1);
    let refusal = Refusal::UnitLeftOut { unit, at };
    assert_eq!(check(&moved, &LISTED, true), Err(refusal));
}

#[test]
fn refuses_a_unit_that_is_off_though_its_device_is_there() {
    let refusal = |unit, bar| Err(Refusal::UnitOff { unit, bar });
    let off = but(|m| m.gfxvtbar = GRAPHICS);
    assert_eq!(
        check(&off, &LISTED, true),
        refusal(Unit::Graphics, GRAPHICS)
    );
    let off = but(|m| m.vtdpvc0bar = 0);
    assert_eq!(check(&off, &LISTED, true), refusal(Unit::Default, 0));
}

#[test]
fn takes_the_dmars_word_where_ipuvtdbar_is_off() {
    let off = but(|m| m.ipuvtdbar = 0);
    assert_eq!(check(&off, &LISTED, true), Ok(Some(0)));
    let (unit, bar) = (Unit::Imaging, 0);
    let refusal = Refusal::UnitOff { unit, bar };
    assert_eq!(check(&off, &LISTED, false), Err(refusal));
}

#[test]
fn counts_the_units_of_the_thunderbolt_ports() {
    // Firmware turned the first port off, and gave its number to the second.
    let renumbered = but(|m| {
        m.functions = vec![0x00, 0x38];
        m.ports[0] = 0;
    });
    assert_eq!(check(&renumbered, &LISTED, false), Ok(None));
    let one = but(|m| m.ports[0] = 0);
    let refusal = Refusal::PortWithoutUnit { ports: 2, on: 1 };
    assert_eq!(check(&one, &LISTED, true), Err(refusal));
    // The 12th generation's ports have no unit of their own, so hv doesn't even read the registers.
    let twelfth = but(|m| {
        m.ids = 0x4641_8086;
        m.ports = [0; 4];
    });
    assert_eq!(check(&twelfth, &LISTED, true), Ok(None));
}

#[test]
fn refuses_two_units_at_one_base() {
    let refusal = |unit, at| Err(Refusal::UnitsShareBase { unit, at });
    let shared = but(|m| m.gfxvtbar = DEFAULT | 1);
    assert_eq!(
        check(&shared, &LISTED, true),
        refusal(Unit::Graphics, DEFAULT)
    );
    let shared = but(|m| m.ports[1] = THUNDERBOLT[0] | 1);
    let second = Unit::Thunderbolt(1);
    assert_eq!(
        check(&shared, &LISTED, true),
        refusal(second, THUNDERBOLT[0])
    );
}

#[test]
fn refuses_a_window_that_hv_cant_read() {
    let refusal = |mchbar| Err(Refusal::Mchbar { mchbar });
    let off = but(|m| m.mchbar = WINDOW);
    assert_eq!(check(&off, &LISTED, true), refusal(WINDOW));
    // hv must reach all of the window's 128 KiB.
    let reach = |end| but(|m| m.end = end);
    let end = WINDOW + 0x2_0000;
    assert_eq!(check(&reach(end), &LISTED, true), Ok(None));
    assert_eq!(check(&reach(end - 1), &LISTED, true), refusal(WINDOW | 1));
    assert_eq!(
        check(&reach(WINDOW - 1), &LISTED, true),
        refusal(WINDOW | 1)
    );
}
