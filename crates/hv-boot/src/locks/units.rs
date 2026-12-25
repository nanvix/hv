// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VT-d units of the host bridges that hv knows ([`super::table::HOST_BRIDGES`]): where
//! firmware put each one's registers, and whose DMA it translates. It's hv's hardware model of them
//! (docs/TRUSTED.md, "Hardware models").
//!
//! hv brings up the units that the firmware's DMAR lists (docs/architecture/boot.md, "VT-d first").
//! If the DMAR left one out, the DMA of the device behind it would reach all of memory, and the
//! table alone can't show that. Nor does its catch-all unit help with the graphics. The datasheets'
//! volume 1 has "two Intel VT-d DMA remap engines": the graphics', and a default one, which "covers
//! all devices except iGFX" (631121, page 30; 655258, 34; 743844, 37). The imaging unit has its
//! own, too, and so has each of the 11th generation's Thunderbolt ports. Intel's firmware headers
//! have a switch for each of these four kinds, "Vtd Programming for Igd", "for Ipu", "for Iop", and
//! "for ITbt", and call the last one "DEPRECATED" from the 12th generation on (`FspmUpd.h` in
//! github.com/intel/FSP, at commit 34c82aefe). So [`check`] compares the DMAR with the registers
//! that place these units. Only the ME's accesses to its own stolen memory go through no unit ("VCm
//! transactions will not go through VTd remap tables": 631122, page 55; 655259, 36; 710723, 59;
//! 743846, 52).
//!
//! Volume 2 gives the registers, among them the "Graphics Intel VT remap engine registers
//! (GFXVTBAR)" and the "PEG/DMI VC0 Intel VT remap engine registers (VTDPVC0BAR)": 631122, page 45,
//! for the 11th generation's UP3, UP4, and H35 lines; 655259, 26, and 710723, 50, for the 12th's S
//! and H lines; and 743846, 42, for the 13th and 14th's S lines. Intel's own firmware code says the
//! same of these two, "HW UNIT1 for IGD" and "HW UNIT3 for all other - PEG, USB, SATA etc" (Slim
//! Bootloader's `Silicon/AlderlakePkg/Include/Register/VtdRegs.h`, at commit 18dfcfcee).
//!
//! Once firmware is done, software only reads the registers that the datasheets have ("BIOS RW, SMM
//! R, OS R"), and so it is with those that turn the devices on (DEVEN, and TCSS_DEVEN for the
//! Thunderbolt ports). That no software moves the ports' units, either, is the firmware's word, in
//! the WSMT (docs/architecture/boot.md). So the root can't change what hv found.

use alloc::vec::Vec;

use vstd::prelude::*;

use super::Refusal;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The functions whose registers hv reads, on bus 0, each by its device in bits 7:3 and its
/// function in bits 2:0: the host bridge, 00:00.0, and the graphics, 00:02.0, which is "disabled
/// and hidden" if firmware turned it off (DEVEN's D2EN: 631122, pages 73 and 75; 655259, 47 and 49;
/// 710723, 76 and 78; 743846, 63 and 65).
pub const HOST_BRIDGE: u8 = 0x00;

pub const GRAPHICS: u8 = 0x10;

/// The imaging unit, 00:05.0, "disabled and not visible" if firmware turned it off (DEVEN's D5EN:
/// 631122, page 74; 655259, 48; 710723, 77; 743846, 64).
pub const IMAGING: u8 = 0x28;

/// The first of the processor's Thunderbolt ports, 00:07.0 to 00:07.3, and how many there can be.
/// Firmware turns each one on or off (TCSS_DEVEN: 631122, pages 211 and 212).
pub const THUNDERBOLT: u8 = 0x38;

pub const PORTS: u8 = 4;

/// The vendor ID that hv reads where there's no function.
pub const ABSENT: u16 = 0xffff;

/// MCHBAR, in the host bridge's configuration space: the base of a window with its registers (bits
/// 41:17, of which the 11th generation has 38:17), and whether the window is on (bit 0). (631122,
/// page 72; 655259, 46; 710723, 75; 743846, 62.)
pub const MCHBAR: u8 = 0x48;

pub const WINDOW_BASE: u64 = 0x3ff_fffe_0000;

/// The window's size, 128 KiB.
pub const WINDOW: u64 = 0x2_0000;

/// GFXVTBAR, in the window: the base of the registers of the graphics' unit. (631122, page 206;
/// 655259, 87; 710723, 116; 743846, 103 and 104.)
pub const GFXVTBAR: u64 = 0x5400;

/// VTDPVC0BAR, in the window: that of the default unit. (631122, page 208; 655259, 88; 710723, 117;
/// 743846, 104.)
pub const VTDPVC0BAR: u64 = 0x5410;

/// IPUVTDBAR, in the imaging unit's configuration space, its upper half in the next doubleword:
/// that of the imaging unit's. (631122, pages 485 and 486; 710723, 738 and 739.) The S lines have
/// the imaging unit, too (655258, page 53; 743844, pages 56 and 223), but their volume 2 gives none
/// of its registers. hv takes them to be the H line's.
pub const IPUVTDBAR: u8 = 0xf0;

/// The first of four registers in the window that place the units of the 11th generation's
/// Thunderbolt ports, a quadword each. No datasheet has them, but Intel's own firmware code does:
/// "HW UNIT4 for iTBT PCIE0" to "HW UNIT7 for iTBT PCIE3" (Slim Bootloader's
/// `Silicon/TigerlakePkg/Include/Register/VtdRegs.h`, at commit 18dfcfcee). A port's function
/// number doesn't tell which one is its unit's: where the first port is off, firmware gives its
/// number to another, since PCI wants a function 0.
pub const TBTBAR: u64 = 0x7888;

/// The upper byte of the device IDs of the 11th generation's host bridges.
pub const ELEVENTH: u32 = 0x9a;

/// What each of these gives: the base (bits 41:12, of which the 11th generation has 38:12), and
/// whether the unit's registers are there at all (bit 0).
pub const UNIT_BASE: u64 = 0x3ff_ffff_f000;

pub const ENABLE: u64 = 1 << 0;

/// hv's reads of these registers at boot, on the bootstrap processor, before the others start. hv's
/// glue makes them on hardware (`hv/src/vtd.rs`), and the host tests on a model. Nothing writes the
/// registers meanwhile, so each has one value.
pub trait Registers {
    /// The end of the memory that `memory` reaches: the entry identity map's.
    spec fn spec_end(&self) -> u64;

    spec fn spec_config(&self, function: u8, offset: u8) -> u32;

    spec fn spec_memory(&self, address: u64) -> u64;

    fn end(&self) -> (end: u64)
        ensures
            end == self.spec_end(),
    ;

    /// The doubleword at `offset` of the configuration space of `function`, on bus 0.
    fn config(&self, function: u8, offset: u8) -> (value: u32)
        requires
            offset % 4 == 0,
        ensures
            value == self.spec_config(function, offset),
    ;

    /// The quadword at physical address `address`, uncached.
    fn memory(&self, address: u64) -> (value: u64)
        requires
            address % 8 == 0,
            address + 8 <= self.spec_end(),
        ensures
            value == self.spec_memory(address),
    ;
}

/// A VT-d unit of the host bridge's, by the device behind it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unit {
    /// Every device that has no unit of its own.
    Default,
    Graphics,
    Imaging,
    /// A Thunderbolt port, by its unit's place among the four registers at `TBTBAR`.
    Thunderbolt(u8),
}

impl Unit {
    /// What hv's log calls the devices behind the unit, and the register that places it.
    pub fn names(self) -> (&'static str, &'static str) {
        match self {
            Unit::Default => ("the devices without a VT-d unit of their own", "VTDPVC0BAR"),
            Unit::Graphics => ("the graphics (00:02.0)", "GFXVTBAR"),
            Unit::Imaging => ("the imaging unit (00:05.0)", "IPUVTDBAR"),
            Unit::Thunderbolt(i) => (
                "a Thunderbolt port (00:07.0 to 00:07.3)",
                match i {
                    0 => "MCHBAR + 7888h",
                    1 => "MCHBAR + 7890h",
                    2 => "MCHBAR + 7898h",
                    _ => "MCHBAR + 78A0h",
                },
            ),
        }
    }
}

/// Checks that the DMAR, whose units' registers are at `units`, lists the unit of every device
/// that has one and is there, each at its own base, on a host bridge that hv knows. `named` says
/// whether the DMAR names the imaging unit as a device that one of its units translates. That's
/// enough for hv where IPUVTDBAR says that the imaging unit's is off, and `check` then returns what
/// IPUVTDBAR reads.
pub fn check<R: Registers>(regs: &R, units: &[u64], named: bool) -> (r: Result<
    Option<u64>,
    Refusal,
>)
    ensures
        r is Ok ==> spec::complete(regs, units@, named),
{
    let window = window(regs)?;
    let mut found: Vec<u64> = Vec::new();
    take(Unit::Default, regs.memory(window + VTDPVC0BAR), units, &mut found)?;
    if there(regs, GRAPHICS) {
        take(Unit::Graphics, regs.memory(window + GFXVTBAR), units, &mut found)?;
    }
    if regs.config(HOST_BRIDGE, 0) >> 24 == ELEVENTH {
        thunderbolt(regs, window, units, &mut found)?;
    }
    if !there(regs, IMAGING) {
        return Ok(None);
    }
    let bar = quadword(regs, IMAGING, IPUVTDBAR);
    if bar & ENABLE == 0 && named {
        return Ok(Some(bar));
    }
    take(Unit::Imaging, bar, units, &mut found)?;
    Ok(None)
}

/// Adds to `found` the base that `unit`'s register `bar` gives, if the unit is on, one of `units`
/// is there, and none of `found` is.
fn take(unit: Unit, bar: u64, units: &[u64], found: &mut Vec<u64>) -> (r: Result<(), Refusal>)
    requires
        spec::apart(old(found)@, units@),
    ensures
        r is Ok ==> {
            &&& bar & ENABLE != 0
            &&& final(found)@ == old(found)@.push(bar & UNIT_BASE)
            &&& spec::apart(final(found)@, units@)
        },
{
    let base = bar & UNIT_BASE;
    if bar & ENABLE == 0 {
        return Err(Refusal::UnitOff { unit, bar });
    }
    if !holds(units, base) {
        return Err(Refusal::UnitLeftOut { unit, at: base });
    }
    if holds(found, base) {
        return Err(Refusal::UnitsShareBase { unit, at: base });
    }
    found.push(base);
    Ok(())
}

/// Adds to `found`, if a Thunderbolt port is there, the base of each of the ports' units that's on,
/// as `take` does, and checks that at least as many are on as ports are there. MCHBAR's window is
/// at `window`.
fn thunderbolt<R: Registers>(regs: &R, window: u64, units: &[u64], found: &mut Vec<u64>) -> (r:
    Result<(), Refusal>)
    requires
        window == spec::mchbar(regs) & WINDOW_BASE,
        window % 8 == 0,
        window + WINDOW <= regs.spec_end(),
        spec::apart(old(found)@, units@),
    ensures
        r is Ok ==> {
            &&& spec::ports(regs, PORTS as int) <= spec::on(regs, PORTS as int).len()
            &&& final(found)@ == old(found)@ + spec::ports_units(regs)
            &&& spec::apart(final(found)@, units@)
        },
{
    let ports = ports(regs);
    if ports == 0 {
        assert(found@ =~= old(found)@ + spec::ports_units(regs));
        return Ok(());
    }
    let before = found.len();
    let mut i: u8 = 0;
    while i < PORTS
        invariant
            i <= PORTS,
            window == spec::mchbar(regs) & WINDOW_BASE,
            window % 8 == 0,
            window + WINDOW <= regs.spec_end(),
            before == old(found)@.len(),
            found@ == old(found)@ + spec::on(regs, i as int),
            spec::apart(found@, units@),
        decreases PORTS - i,
    {
        let bar = regs.memory(window + TBTBAR + 8 * i as u64);
        assert(bar == spec::port(regs, i as int));
        if bar & ENABLE != 0 {
            take(Unit::Thunderbolt(i), bar, units, found)?;
        }
        assert(found@ =~= old(found)@ + spec::on(regs, i + 1));
        i += 1;
    }
    let on = found.len() - before;
    if on < ports {
        return Err(Refusal::PortWithoutUnit { ports, on });
    }
    Ok(())
}

/// How many of the Thunderbolt ports are there.
fn ports<R: Registers>(regs: &R) -> (n: usize)
    ensures
        n == spec::ports(regs, PORTS as int),
{
    let mut n: usize = 0;
    let mut i: u8 = 0;
    while i < PORTS
        invariant
            n <= i <= PORTS,
            n == spec::ports(regs, i as int),
        decreases PORTS - i,
    {
        if there(regs, THUNDERBOLT + i) {
            n += 1;
        }
        i += 1;
    }
    n
}

/// Where MCHBAR's window starts, if it's on and hv can read all of it.
fn window<R: Registers>(regs: &R) -> (r: Result<u64, Refusal>)
    ensures
        r matches Ok(base) ==> {
            &&& spec::mchbar(regs) & ENABLE != 0
            &&& base == spec::mchbar(regs) & WINDOW_BASE
            &&& base % 8 == 0
            &&& base + WINDOW <= regs.spec_end()
        },
{
    let mchbar = quadword(regs, HOST_BRIDGE, MCHBAR);
    let base = mchbar & WINDOW_BASE;
    assert((mchbar & 0x3ff_fffe_0000) % 8 == 0) by (bit_vector);
    let end = regs.end();
    if mchbar & ENABLE == 0 || end < base || end - base < WINDOW {
        return Err(Refusal::Mchbar { mchbar });
    }
    Ok(base)
}

/// Whether one of `units` is `base`.
fn holds(units: &[u64], base: u64) -> (r: bool)
    ensures
        r == units@.contains(base),
{
    let mut i: usize = 0;
    while i < units.len()
        invariant
            i <= units.len(),
            forall|j: int| 0 <= j < i ==> units@[j] != base,
        decreases units.len() - i,
    {
        if units[i] == base {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `function` is there.
fn there<R: Registers>(regs: &R, function: u8) -> (r: bool)
    ensures
        r == spec::there(regs, function),
{
    regs.config(function, 0) as u16 != ABSENT
}

/// The quadword at `offset` of `function`'s configuration space.
fn quadword<R: Registers>(regs: &R, function: u8, offset: u8) -> (value: u64)
    requires
        offset % 4 == 0,
        offset < 0xfc,
    ensures
        value == spec::quadword(regs, function, offset),
{
    regs.config(function, offset) as u64 | (regs.config(function, offset + 4) as u64) << 32
}

} // verus!
