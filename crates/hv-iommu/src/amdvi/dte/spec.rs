// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the device table that hv writes holds, as hv-hwspec's `amdvi` reads its entries.

use hv_hwspec::amdvi::Dte;
use vstd::prelude::*;

verus! {

/// Bits 63:0 of the entry that sends a device to the root identity domain, whose I/O page tables'
/// root is at `root`: V (bit 0), TV (bit 1), Mode 4 (bits 11:9), the root (bits 51:12), IR (bit
/// 61), and IW (bit 62).
pub open spec fn lo(root: u64) -> u64 {
    root | 0x6000_0000_0000_0803
}

/// Bits 127:64 of that entry, with SysMgt `sysmgt` (bits 105:104): DomainID `DOMAIN` (bits
/// 79:64), and every other field clear.
pub open spec fn hi(sysmgt: u64) -> u64 {
    (sysmgt << 40u64) | super::DOMAIN as u64
}

/// The entry's first 128 bits, which address translation reads (§2.2.2.1).
pub open spec fn entry(root: u64, sysmgt: u64) -> Dte {
    Dte { lo: lo(root), hi: hi(sysmgt) }
}

/// The physical address of the device table's frame `k`, the table being at `base`.
pub open spec fn frame(base: u64, k: int) -> u64 {
    (base + k * 0x1000) as u64
}

/// Whether `t` is one of the first `n` frames of the device table at `base`.
pub open spec fn among(base: u64, n: int, t: u64) -> bool {
    exists|k: int| 0 <= k < n && t == #[trigger] frame(base, k)
}

/// Entry `j` of the device table's frame `k`, DeviceID `k * 128 + j`, sends its device to the root
/// identity domain at `root`, with SysMgt `sysmgt`: the frame's words `4 * j` to `4 * j + 3` hold
/// `lo(root)`, `hi(sysmgt)`, and zeros.
pub open spec fn holds_slot(
    contents: Map<u64, Seq<u64>>,
    base: u64,
    k: int,
    j: int,
    root: u64,
    sysmgt: u64,
) -> bool {
    let f = frame(base, k);
    &&& contents.contains_key(f)
    &&& contents[f].len() == 512
    &&& contents[f][4 * j] == lo(root)
    &&& contents[f][4 * j + 1] == hi(sysmgt)
    &&& contents[f][4 * j + 2] == 0
    &&& contents[f][4 * j + 3] == 0
}

} // verus!
