// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! When a DMAR lists every VT-d unit of the host bridge's that it must.
use super::{
    ABSENT, ELEVENTH, ENABLE, GFXVTBAR, GRAPHICS, HOST_BRIDGE, IMAGING, IPUVTDBAR, LENGTH, MCHBAR,
    PCIEXBAR, PORTS, Registers, TBTBAR, THUNDERBOLT, TWO_SEGMENTS, UNIT_BASE, VTDPVC0BAR,
    WINDOW_BASE,
};
use vstd::prelude::*;

verus! {

/// Whether `function` is there.
pub open spec fn there<R: Registers>(regs: &R, function: u8) -> bool {
    regs.spec_config(function, 0) as u16 != ABSENT
}

/// The quadword at `offset` of `function`'s configuration space.
pub open spec fn quadword<R: Registers>(regs: &R, function: u8, offset: u8) -> u64 {
    regs.spec_config(function, offset) as u64 | (regs.spec_config(
        function,
        (offset + 4) as u8,
    ) as u64) << 32
}

pub open spec fn mchbar<R: Registers>(regs: &R) -> u64 {
    quadword(regs, HOST_BRIDGE, MCHBAR)
}

/// The register at `offset` of MCHBAR's window.
pub open spec fn register<R: Registers>(regs: &R, offset: u64) -> u64 {
    regs.spec_memory(((mchbar(regs) & WINDOW_BASE) + offset) as u64)
}

/// Which of the Thunderbolt ports TBT_PCIe0 to TBT_PCIe3 has the IDs `ids`, if one has.
pub open spec fn port(ids: u32) -> Option<u8> {
    match ids {
        0x9a23_8086 => Some(0),
        0x9a25_8086 => Some(1),
        0x9a27_8086 => Some(2),
        0x9a29_8086 => Some(3),
        _ => None,
    }
}

/// The register that places the unit of the Thunderbolt port at function `i`, if hv knows the port.
pub open spec fn port_bar<R: Registers>(regs: &R, i: int) -> Option<u64> {
    match port(regs.spec_config((THUNDERBOLT + i) as u8, 0)) {
        Some(n) => Some(register(regs, (TBTBAR + 8 * n) as u64)),
        None => None,
    }
}

/// hv knows the Thunderbolt port at function `i`, if one is there, and the port's unit is on.
pub open spec fn port_on<R: Registers>(regs: &R, i: int) -> bool {
    there(regs, (THUNDERBOLT + i) as u8) ==> {
        &&& port_bar(regs, i) matches Some(bar)
        &&& bar & ENABLE != 0
    }
}

/// All Thunderbolt ports are in PCI segment 0, so that hv finds each one that's there, and each
/// one's unit is on.
pub open spec fn ports_on<R: Registers>(regs: &R) -> bool {
    &&& regs.spec_config(HOST_BRIDGE, PCIEXBAR) & LENGTH < TWO_SEGMENTS
    &&& forall|i: int| 0 <= i < PORTS ==> #[trigger] port_on(regs, i)
}

/// The bases of the units of the Thunderbolt ports that are there, of the first `n` functions.
pub open spec fn ports_units<R: Registers>(regs: &R, n: int) -> Seq<u64>
    decreases n,
{
    if n <= 0 {
        seq![]
    } else if there(regs, (THUNDERBOLT + n - 1) as u8) {
        ports_units(regs, n - 1).push(port_bar(regs, n - 1)->0 & UNIT_BASE)
    } else {
        ports_units(regs, n - 1)
    }
}

pub open spec fn eleventh<R: Registers>(regs: &R) -> bool {
    regs.spec_config(HOST_BRIDGE, 0) >> 24 == ELEVENTH
}

/// The base of the imaging unit's unit: IPUVTDBAR's, or, if that says that the unit is off, the one
/// of the unit that names the imaging unit in the DMAR, `named`.
pub open spec fn imaging<R: Registers>(regs: &R, named: Option<u64>) -> Option<u64> {
    let bar = quadword(regs, IMAGING, IPUVTDBAR);
    if bar & ENABLE != 0 {
        Some(bar & UNIT_BASE)
    } else {
        named
    }
}

/// The bases of the units of the devices that are there: the default unit's; the graphics'; those
/// of the Thunderbolt ports, on the 11th generation; and the imaging unit's.
pub open spec fn bases<R: Registers>(regs: &R, named: Option<u64>) -> Seq<u64> {
    let bases = seq![register(regs, VTDPVC0BAR) & UNIT_BASE];
    let bases = if there(regs, GRAPHICS) {
        bases.push(register(regs, GFXVTBAR) & UNIT_BASE)
    } else {
        bases
    };
    let bases = if eleventh(regs) {
        bases + ports_units(regs, PORTS as int)
    } else {
        bases
    };
    if there(regs, IMAGING) {
        bases.push(imaging(regs, named)->0)
    } else {
        bases
    }
}

/// No two of `bases` are the same, and `units` has each.
pub open spec fn apart(bases: Seq<u64>, units: Seq<u64>) -> bool {
    &&& bases.no_duplicates()
    &&& forall|i: int| 0 <= i < bases.len() ==> units.contains(#[trigger] bases[i])
}

/// The DMAR, whose units' registers are at `units`, lists the unit of every device that has one and
/// is there, each at its own base. The registers say that each of these is on: the default one; the
/// graphics'; that of each of the 11th generation's Thunderbolt ports; and the imaging unit's, or
/// else the DMAR names the imaging unit as a device of its unit at `named`.
pub open spec fn complete<R: Registers>(regs: &R, units: Seq<u64>, named: Option<u64>) -> bool {
    &&& mchbar(regs) & ENABLE != 0
    &&& register(regs, VTDPVC0BAR) & ENABLE != 0
    &&& there(regs, GRAPHICS) ==> register(regs, GFXVTBAR) & ENABLE != 0
    &&& eleventh(regs) ==> ports_on(regs)
    &&& there(regs, IMAGING) ==> imaging(regs, named) is Some
    &&& apart(bases(regs, named), units)
}

} // verus!
