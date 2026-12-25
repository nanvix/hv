// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! When a DMAR lists every VT-d unit of the host bridge's that it must.
use super::{
    ABSENT, ELEVENTH, ENABLE, GFXVTBAR, GRAPHICS, HOST_BRIDGE, IMAGING, IPUVTDBAR, MCHBAR, PORTS,
    Registers, TBTBAR, THUNDERBOLT, UNIT_BASE, VTDPVC0BAR, WINDOW_BASE,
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

/// How many of the first `n` Thunderbolt ports are there.
pub open spec fn ports<R: Registers>(regs: &R, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else if there(regs, (THUNDERBOLT + n - 1) as u8) {
        ports(regs, n - 1) + 1
    } else {
        ports(regs, n - 1)
    }
}

/// The register that places the unit `i` of the Thunderbolt ports'.
pub open spec fn port<R: Registers>(regs: &R, i: int) -> u64 {
    register(regs, (TBTBAR + 8 * i) as u64)
}

/// The bases of those of the first `n` of the Thunderbolt ports' units that are on.
pub open spec fn on<R: Registers>(regs: &R, n: int) -> Seq<u64>
    decreases n,
{
    if n <= 0 {
        seq![]
    } else if port(regs, n - 1) & ENABLE != 0 {
        on(regs, n - 1).push(port(regs, n - 1) & UNIT_BASE)
    } else {
        on(regs, n - 1)
    }
}

/// Those of all four, if a Thunderbolt port is there.
pub open spec fn ports_units<R: Registers>(regs: &R) -> Seq<u64> {
    if ports(regs, PORTS as int) > 0 {
        on(regs, PORTS as int)
    } else {
        seq![]
    }
}

pub open spec fn eleventh<R: Registers>(regs: &R) -> bool {
    regs.spec_config(HOST_BRIDGE, 0) >> 24 == ELEVENTH
}

/// The bases that the registers give for the units of the devices that are there: the default
/// unit; the graphics'; those of the Thunderbolt ports that are on, on the 11th generation; and the
/// imaging unit's, if it's on.
pub open spec fn bases<R: Registers>(regs: &R) -> Seq<u64> {
    let bases = seq![register(regs, VTDPVC0BAR) & UNIT_BASE];
    let bases = if there(regs, GRAPHICS) {
        bases.push(register(regs, GFXVTBAR) & UNIT_BASE)
    } else {
        bases
    };
    let bases = if eleventh(regs) {
        bases + ports_units(regs)
    } else {
        bases
    };
    let ipuvtdbar = quadword(regs, IMAGING, IPUVTDBAR);
    if there(regs, IMAGING) && ipuvtdbar & ENABLE != 0 {
        bases.push(ipuvtdbar & UNIT_BASE)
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
/// is there, each at its own base. All of these are on: the default one; the graphics'; on the 11th
/// generation, at least as many of the Thunderbolt ports' as ports are there; and the imaging
/// unit's, or else the DMAR names the imaging unit as a device that one of its units translates
/// (`named`).
pub open spec fn complete<R: Registers>(regs: &R, units: Seq<u64>, named: bool) -> bool {
    &&& mchbar(regs) & ENABLE != 0
    &&& register(regs, VTDPVC0BAR) & ENABLE != 0
    &&& there(regs, GRAPHICS) ==> register(regs, GFXVTBAR) & ENABLE != 0
    &&& eleventh(regs) ==> ports(regs, PORTS as int) <= on(regs, PORTS as int).len()
    &&& there(regs, IMAGING) ==> quadword(regs, IMAGING, IPUVTDBAR) & ENABLE != 0 || named
    &&& apart(bases(regs), units)
}

} // verus!
