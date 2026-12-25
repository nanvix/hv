// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! When a DMAR lists every VT-d unit of the host bridge's that it must.
use super::{
    ABSENT, ENABLE, GFXVTBAR, GRAPHICS, HOST_BRIDGE, IMAGING, IPUVTDBAR, MCHBAR, Registers,
    UNIT_BASE, VTDPVC0BAR, WINDOW_BASE,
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

/// The unit whose registers `bar` places is on, and one of `units` is there.
pub open spec fn listed(bar: u64, units: Seq<u64>) -> bool {
    bar & ENABLE != 0 && units.contains(bar & UNIT_BASE)
}

/// The DMAR, whose units' registers are at `units`, lists the unit of every device that's there:
/// the default unit; the graphics', if there's a graphics; and the imaging unit's, if there's one.
pub open spec fn complete<R: Registers>(regs: &R, units: Seq<u64>) -> bool {
    &&& mchbar(regs) & ENABLE != 0
    &&& listed(register(regs, VTDPVC0BAR), units)
    &&& there(regs, GRAPHICS) ==> listed(register(regs, GFXVTBAR), units)
    &&& there(regs, IMAGING) ==> listed(quadword(regs, IMAGING, IPUVTDBAR), units)
}

} // verus!
