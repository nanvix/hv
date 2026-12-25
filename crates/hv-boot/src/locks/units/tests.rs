// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use alloc::vec;
use alloc::vec::Vec;

use super::{Found, Refusal, Registers, Unit, check};

/// Where firmware puts the window and the units on these processors.
const WINDOW: u64 = 0xfedc_0000;
const DEFAULT: u64 = 0xfed9_1000;
const GRAPHICS: u64 = 0xfed9_0000;
const IMAGING: u64 = 0xfed9_2000;
const THUNDERBOLT: [u64; 4] = [0xfed8_4000, 0xfed8_5000, 0xfed8_6000, 0xfed8_7000];

/// The units that a complete DMAR lists, in some order.
const LISTED: [u64; 7] = [
    THUNDERBOLT[0],
    THUNDERBOLT[1],
    THUNDERBOLT[2],
    THUNDERBOLT[3],
    GRAPHICS,
    IMAGING,
    DEFAULT,
];

/// The functions with an ID, the registers with a value, and the end of the memory that hv reads.
#[derive(Clone)]
struct Machine {
    functions: Vec<u8>,
    mchbar: u64,
    ipuvtdbar: u64,
    memory: Vec<(u64, u64)>,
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
            (_, 0) => 0x9a14_8086,
            (0x00, 0x48) => self.mchbar as u32,
            (0x00, 0x4c) => (self.mchbar >> 32) as u32,
            (0x28, 0xf0) => self.ipuvtdbar as u32,
            (0x28, 0xf4) => (self.ipuvtdbar >> 32) as u32,
            _ => panic!("read {offset:#x} of {function:#x}"),
        }
    }

    fn memory(&self, address: u64) -> u64 {
        let register = self.memory.iter().find(|(at, _)| *at == address);
        register.unwrap_or_else(|| panic!("read {address:#x}")).1
    }
}

impl Machine {
    /// This machine without `function`.
    fn without(&self, function: u8) -> Self {
        let mut machine = self.clone();
        machine.functions.retain(|other| *other != function);
        machine
    }

    /// This machine with `value` in the register at `offset` of the window.
    fn with(&self, offset: u64, value: u64) -> Self {
        let mut machine = self.clone();
        machine.memory.retain(|(at, _)| *at != WINDOW + offset);
        machine.memory.push((WINDOW + offset, value));
        machine
    }
}

/// A laptop with the graphics, the imaging unit, four Thunderbolt ports, and all their units on.
fn laptop() -> Machine {
    let mut memory = vec![
        (WINDOW + 0x5400, GRAPHICS | 1),
        (WINDOW + 0x5410, DEFAULT | 1),
    ];
    for (port, base) in (0..).zip(THUNDERBOLT) {
        memory.push((WINDOW + 0x7888 + 8 * port, base | 1));
    }
    Machine {
        functions: vec![0x00, 0x10, 0x28, 0x38, 0x39, 0x3a, 0x3b],
        mchbar: WINDOW | 1,
        ipuvtdbar: IMAGING | 1,
        memory,
        end: 1 << 32,
    }
}

/// [`LISTED`] without the unit at `base`.
fn without(base: u64) -> Vec<u64> {
    LISTED.into_iter().filter(|unit| *unit != base).collect()
}

#[test]
fn takes_a_dmar_that_lists_every_unit() {
    let found = Found {
        default: DEFAULT,
        graphics: Some(GRAPHICS),
        imaging: Some(IMAGING),
        thunderbolt: vec![],
    };
    assert_eq!(check(&laptop(), &LISTED), Ok(found));
}

#[test]
fn needs_the_unit_only_of_a_device_that_is_there() {
    let desktop = laptop().without(0x10).without(0x28);
    let found = check(&desktop, &[DEFAULT]).unwrap();
    assert_eq!((found.graphics, found.imaging), (None, None));
    // Not even a unit that's off matters then.
    assert!(check(&desktop.with(0x5400, 0), &[DEFAULT]).is_ok());
}

#[test]
fn refuses_a_dmar_that_leaves_a_unit_out() {
    for (unit, base) in [
        (Unit::Default, DEFAULT),
        (Unit::Graphics, GRAPHICS),
        (Unit::Imaging, IMAGING),
    ] {
        let refusal = Refusal::UnitLeftOut { unit, base };
        assert_eq!(check(&laptop(), &without(base)), Err(refusal));
    }
    // The base is all of bits 41:12, so a unit elsewhere doesn't pass for the listed one.
    let moved = laptop().with(0x5400, 1 << 41 | GRAPHICS | 1);
    let refusal = Refusal::UnitLeftOut {
        unit: Unit::Graphics,
        base: 1 << 41 | GRAPHICS,
    };
    assert_eq!(check(&moved, &LISTED), Err(refusal));
}

#[test]
fn refuses_a_unit_that_is_off_though_its_device_is_there() {
    let off = |unit, bar| Err(Refusal::UnitOff { unit, bar });
    assert_eq!(
        check(&laptop().with(0x5410, DEFAULT), &LISTED),
        off(Unit::Default, DEFAULT)
    );
    assert_eq!(
        check(&laptop().with(0x5400, GRAPHICS), &LISTED),
        off(Unit::Graphics, GRAPHICS)
    );
    let imaging = Machine {
        ipuvtdbar: IMAGING,
        ..laptop()
    };
    assert_eq!(check(&imaging, &LISTED), off(Unit::Imaging, IMAGING));
}

#[test]
fn refuses_a_window_that_hv_cant_read() {
    let mchbar = WINDOW;
    let off = Machine { mchbar, ..laptop() };
    assert_eq!(check(&off, &LISTED), Err(Refusal::Mchbar { mchbar }));
    // hv reaches all of the window's 128 KiB, or none of it.
    let end = WINDOW + 0x2_0000;
    assert!(check(&Machine { end, ..laptop() }, &LISTED).is_ok());
    let mchbar = WINDOW | 1;
    for end in [end - 1, WINDOW - 1] {
        let short = Machine { end, ..laptop() };
        assert_eq!(check(&short, &LISTED), Err(Refusal::Mchbar { mchbar }));
    }
}

#[test]
fn names_the_thunderbolt_units_that_the_dmar_leaves_out() {
    let machine = laptop().without(0x39).with(0x7898, THUNDERBOLT[2]);
    let found = check(&machine, &[DEFAULT, GRAPHICS, IMAGING, THUNDERBOLT[0]]).unwrap();
    // 00:07.0's is listed, there's no 00:07.1, and 00:07.2's is off.
    assert_eq!(found.thunderbolt, [(0x3b, THUNDERBOLT[3])]);
}
