// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv takes of the chipset's registers, what they must say, and what of P2SB's memory range hv
//! keeps from the root.

use vstd::prelude::*;

use super::*;

verus! {

/// The bridge whose IDs are in doubleword `id` is `chipset`'s, one that hv knows.
pub open spec fn is(id: u32, chipset: Chipset) -> bool {
    &&& CHIPSETS@.contains(chipset)
    &&& id as u16 == INTEL
    &&& chipset.first <= (id >> 16) as u16 <= chipset.last
}

/// P2SB's memory range on `chipset`, its first byte and its size, from the halves of its base
/// register, `low` and `high`: bits 3:0 of `low` say that it's a 64-bit memory range, and bits 23:4
/// are 0. It lies below `end`, and not at 0.
pub open spec fn range(chipset: Chipset, low: u32, high: u32, end: u64) -> Option<(u64, u64)> {
    let base = ((high as u64) << 32u64) | ((low & 0xff00_0000) as u64);
    let size = if chipset.desktop && low & 0x0f00_0000 == 0 {
        WIDE
    } else {
        NARROW
    };
    if low & 0x00ff_ffff == 4 && base != 0 && base + size <= end {
        Some((base, size))
    } else {
        None
    }
}

/// A doubleword that hv read, and where: in `function`'s configuration space, through the
/// configuration ports, or in memory.
pub ghost enum Reading {
    Ports { function: u16, offset: u16, value: u32 },
    Memory { address: u64, value: u32 },
}

/// What hv read of the chipset where it finds P2SB's memory range: the bridge's IDs, which are
/// `chipset`'s; P2SB's IDs, its command register, and the halves of its base register; and ACPIBA.
pub ghost struct Values {
    pub chipset: Chipset,
    pub bridge: u32,
    pub ids: u32,
    pub command: u32,
    pub low: u32,
    pub high: u32,
    pub acpiba: u32,
}

/// hv's writes, which were `before`, are `after` now: it wrote nothing since, or took P2SB out of
/// hiding and then hid it again.
pub open spec fn hidden_again(before: Seq<u8>, after: Seq<u8>) -> bool {
    after == before || after == before.push(0).push(HIDE)
}

/// `readings` have `v`, which allows hv to start with `found`: hv knows the chipset; P2SB's IDs read
/// the same through the configuration ports and at `page`, and they're Intel's; P2SB answers in its
/// memory range, which its base register gives, `found`'s, below `end`; and in that range, ACPIBA's
/// enable bit is clear.
pub open spec fn allowed(
    v: Values,
    readings: Seq<Reading>,
    page: u64,
    end: u64,
    found: Found,
) -> bool {
    let ports = |function: u16, offset: u16, value: u32|
        readings.contains(Reading::Ports { function, offset, value });
    let memory = |address: int, value: u32|
        readings.contains(Reading::Memory { address: address as u64, value });
    &&& ports(BRIDGE, ID, v.bridge)
    &&& is(v.bridge, v.chipset)
    &&& found.bridge == (v.bridge >> 16) as u16
    &&& ports(P2SB, ID, v.ids)
    &&& memory(page + ID, v.ids)
    &&& v.ids as u16 == INTEL
    &&& ports(P2SB, COMMAND, v.command)
    &&& v.command & MEMORY_SPACE != 0
    &&& ports(P2SB, BASE_LOW, v.low)
    &&& ports(P2SB, BASE_HIGH, v.high)
    &&& range(v.chipset, v.low, v.high, end) == Some((found.base, found.size))
    &&& memory(found.base + ACPIBA, v.acpiba)
    &&& v.acpiba & ACPIBA_ENABLE == 0
}

/// Port `port` of the sideband is one of the fabric's segments'.
pub open spec fn fabric(port: int) -> bool {
    ||| FABRIC_FIRST <= port <= FABRIC_LAST
    ||| FURTHER_FIRST <= port <= FURTHER_LAST
    ||| port == CSME
}

/// Byte `a` belongs to what hv keeps from the root of P2SB's memory range, `size` bytes from `base`
/// on: the registers of the fabric's ports, of DMI's, and of the two that broadcast, and everything
/// past the first 16 MiB, which are all the ports' registers from 64 KiB on.
pub open spec fn kept(base: int, size: int, a: int) -> bool {
    let port = (a - base) / (PORT_BYTES as int);
    &&& base <= a < base + size
    &&& fabric(port) || port == DMI || BROADCASTS <= port
}

/// Byte `a` is in one of `windows`.
pub open spec fn held(windows: Seq<Window>, a: int) -> bool {
    exists|i: int|
        #![trigger windows[i]]
        0 <= i < windows.len() && windows[i].base <= a < windows[i].end()
}

impl Window {
    /// The first byte past it.
    pub open spec fn end(self) -> int {
        self.base + (0x1000u64 << (self.order as u64))
    }
}

impl Found {
    /// P2SB's memory range has one of its two sizes, is aligned to it, and doesn't lie at 0.
    pub open spec fn wf(self) -> bool {
        &&& self.size == NARROW || self.size == WIDE
        &&& self.base % self.size == 0
        &&& self.base != 0
        &&& self.base + self.size <= u64::MAX
    }
}

} // verus!
