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

/// The units that a complete DMAR lists, in some order.
const LISTED: [u64; 3] = [GRAPHICS, IMAGING, DEFAULT];

/// The functions that are there, what the registers read, and the end of the memory that hv reads.
struct Machine {
    functions: Vec<u8>,
    mchbar: u64,
    gfxvtbar: u64,
    vtdpvc0bar: u64,
    ipuvtdbar: u64,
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
        match address.checked_sub(self.mchbar & !1) {
            Some(0x5400) => self.gfxvtbar,
            Some(0x5410) => self.vtdpvc0bar,
            _ => panic!("read {address:#x}"),
        }
    }
}

/// A laptop with the graphics and the imaging unit, and every unit on.
fn laptop() -> Machine {
    Machine {
        functions: vec![0x00, 0x10, 0x28],
        mchbar: WINDOW | 1,
        gfxvtbar: GRAPHICS | 1,
        vtdpvc0bar: DEFAULT | 1,
        ipuvtdbar: IMAGING | 1,
        end: 1 << 32,
    }
}

#[test]
fn takes_a_dmar_that_lists_the_unit_of_each_device_that_is_there() {
    assert_eq!(check(&laptop(), &LISTED), Ok(()));
    // Neither device is there, so neither needs its unit, not even one that's on.
    let desktop = Machine {
        functions: vec![0x00],
        ..laptop()
    };
    assert_eq!(check(&desktop, &[DEFAULT]), Ok(()));
}

#[test]
fn refuses_a_dmar_that_leaves_a_unit_out() {
    for (unit, base) in [
        (Unit::Default, DEFAULT),
        (Unit::Graphics, GRAPHICS),
        (Unit::Imaging, IMAGING),
    ] {
        let units: Vec<u64> = LISTED.into_iter().filter(|other| *other != base).collect();
        let refusal = Refusal::UnitLeftOut { unit, at: base };
        assert_eq!(check(&laptop(), &units), Err(refusal));
    }
    // The base is all of bits 41:12, so a unit elsewhere doesn't pass for the listed one.
    let (unit, base) = (Unit::Graphics, 1 << 41 | GRAPHICS);
    let moved = Machine {
        gfxvtbar: base | 1,
        ..laptop()
    };
    let refusal = Refusal::UnitLeftOut { unit, at: base };
    assert_eq!(check(&moved, &LISTED), Err(refusal));
}

#[test]
fn refuses_a_unit_that_is_off_though_its_device_is_there() {
    for unit in [Unit::Default, Unit::Graphics, Unit::Imaging] {
        let mut machine = laptop();
        let bar = match unit {
            Unit::Default => &mut machine.vtdpvc0bar,
            Unit::Graphics => &mut machine.gfxvtbar,
            Unit::Imaging => &mut machine.ipuvtdbar,
        };
        *bar &= !1;
        let bar = *bar;
        assert_eq!(
            check(&machine, &LISTED),
            Err(Refusal::UnitOff { unit, bar })
        );
    }
}

#[test]
fn refuses_a_window_that_hv_cant_read() {
    let refusal = |mchbar| Err(Refusal::Mchbar { mchbar });
    let off = Machine {
        mchbar: WINDOW,
        ..laptop()
    };
    assert_eq!(check(&off, &LISTED), refusal(WINDOW));
    // hv must reach all of the window's 128 KiB.
    let machine = |end| Machine { end, ..laptop() };
    let end = WINDOW + 0x2_0000;
    assert_eq!(check(&machine(end), &LISTED), Ok(()));
    assert_eq!(check(&machine(end - 1), &LISTED), refusal(WINDOW | 1));
    assert_eq!(check(&machine(WINDOW - 1), &LISTED), refusal(WINDOW | 1));
}
