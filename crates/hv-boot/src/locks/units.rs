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
//! own, too. So [`check`] compares the DMAR with the registers that place these units.
//!
//! Volume 2 gives the registers, among them the "Graphics Intel VT remap engine registers
//! (GFXVTBAR)" and the "PEG/DMI VC0 Intel VT remap engine registers (VTDPVC0BAR)": 631122, page 45,
//! for the 11th generation's UP3, UP4, and H35 lines; 655259, 26, and 710723, 50, for the 12th's S
//! and H lines; and 743846, 42, for the 13th and 14th's S lines. Intel's own firmware code says the
//! same of these two, "HW UNIT1 for IGD" and "HW UNIT3 for all other - PEG, USB, SATA etc" (Slim
//! Bootloader's `Silicon/AlderlakePkg/Include/Register/VtdRegs.h`, at commit 18dfcfcee).
//!
//! Once firmware is done, software only reads these registers ("BIOS RW, SMM R, OS R"), and so it
//! is with the one that turns the devices on (DEVEN). So the root can't change what hv found.

use vstd::prelude::*;

use super::Refusal;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The functions whose registers hv reads, on bus 0, each by its device in bits 7:3 and its
/// function in bits 2:0: the host bridge, 00:00.0; the graphics, 00:02.0; and the imaging unit,
/// 00:05.0. One that firmware turned off is "not visible" (DEVEN's D2EN and D5EN: 631122, pages 73
/// to 75; 655259, 47 to 49; 710723, 76 to 78; 743846, 63 to 65).
pub const HOST_BRIDGE: u8 = 0x00;

pub const GRAPHICS: u8 = 0x10;

pub const IMAGING: u8 = 0x28;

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

/// What each of these three gives: the base (bits 41:12, of which the 11th generation has 38:12),
/// and whether the unit's registers are there at all (bit 0).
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
}

impl Unit {
    /// What hv's log calls the devices behind the unit, and the register that places it.
    pub fn names(self) -> (&'static str, &'static str) {
        match self {
            Unit::Default => ("the devices without a VT-d unit of their own", "VTDPVC0BAR"),
            Unit::Graphics => ("the graphics (00:02.0)", "GFXVTBAR"),
            Unit::Imaging => ("the imaging unit (00:05.0)", "IPUVTDBAR"),
        }
    }
}

/// Checks that the DMAR, whose units' registers are at `units`, lists the unit of every device
/// that's there, on a host bridge that hv knows.
pub fn check<R: Registers>(regs: &R, units: &[u64]) -> (r: Result<(), Refusal>)
    ensures
        r is Ok ==> spec::complete(regs, units@),
{
    let window = window(regs)?;
    listed(Unit::Default, regs.memory(window + VTDPVC0BAR), units)?;
    if there(regs, GRAPHICS) {
        listed(Unit::Graphics, regs.memory(window + GFXVTBAR), units)?;
    }
    if there(regs, IMAGING) {
        listed(Unit::Imaging, quadword(regs, IMAGING, IPUVTDBAR), units)?;
    }
    Ok(())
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

/// Checks that `unit`, which its register `bar` places, is on, and that one of `units` is there.
fn listed(unit: Unit, bar: u64, units: &[u64]) -> (r: Result<(), Refusal>)
    ensures
        r is Ok <==> spec::listed(bar, units@),
{
    let base = bar & UNIT_BASE;
    if bar & ENABLE == 0 {
        Err(Refusal::UnitOff { unit, bar })
    } else if holds(units, base) {
        Ok(())
    } else {
        Err(Refusal::UnitLeftOut { unit, at: base })
    }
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
