// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! DMA remapping in legacy mode (VT-d §3.4.2, §3.7, §3.15, §7.1.3, §9.1, §9.3, §9.8).
//!
//! The model covers requests without PASID with the Root Table Address Register in legacy mode
//! (RTADDR_REG.TTM = 00b), second-stage I/O read/write bits disabled (RTADDR_REG.SSIRWE = 0),
//! and hardware that doesn't cache faulting entries (CAP_REG.CM = 0). Scalable mode, first-stage
//! and nested translation, interrupt remapping, and page requests are not modeled.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;

verus! {

/// The capabilities of a remapping hardware unit that translation depends on (§11.4.2,
/// §11.4.3).
pub struct VtdCaps {
    /// The host address width, HAW: bits 63:HAW of table pointers, and bits 51:HAW of
    /// second-stage entries, are reserved.
    pub haw: u64,
    /// The maximum guest address width: CAP_REG.MGAW (bits 21:16) plus one.
    pub mgaw: u64,
    /// CAP_REG.SAGAW (bits 12:8): bit 1 is 39-bit (3-level), 2 is 48-bit (4-level), and 3 is
    /// 57-bit (5-level) second-stage translation.
    pub sagaw: u64,
    /// CAP_REG.SSLPS bits 0 and 1 (bits 34 and 35): 2-MByte and 1-GByte pages.
    pub page_2m: bool,
    pub page_1g: bool,
    /// CAP_REG.ND (bits 2:0): domain IDs are 4 + 2 * ND bits wide.
    pub nd: u64,
    /// ECAP_REG.PT: the pass-through translation type.
    pub pass_through: bool,
    /// ECAP_REG.DT: device-TLBs, which translation type 01b serves.
    pub device_tlb: bool,
    /// ECAP_REG.SC: bit 11 of a second-stage leaf is the snoop control (SNP) rather than reserved.
    pub snoop_control: bool,
}

/// A context entry: the low and high 64 bits of a 128-bit entry (§9.3).
pub struct ContextEntry {
    pub lo: u64,
    pub hi: u64,
}

/// The address of entry `index` of the table at `table`: 256 entries of 16 bytes (§9.1, §9.3).
pub open spec fn entry16_addr(table: PhysAddr, index: u64) -> PhysAddr {
    (table & mask(51, 12)) | ((index & 0xff) << 4)
}

/// Whether a root entry, the 128-bit pair (`lo`, `hi`), is present and sets no reserved bit:
/// bits 11:1, bits 63:HAW, and bits 127:64 (§9.1).
pub open spec fn root_entry_valid(caps: VtdCaps, lo: u64, hi: u64) -> bool {
    bit(lo, 0) && lo & mask(11, 1) == 0 && lo >> caps.haw == 0 && hi == 0
}

/// The translation type: bits 3:2 (§9.3).
pub open spec fn context_tt(ctx: ContextEntry) -> u64 {
    bits(ctx.lo, 3, 2)
}

/// The address width: bits 66:64 (§9.3).
pub open spec fn context_aw(ctx: ContextEntry) -> u64 {
    bits(ctx.hi, 2, 0)
}

/// The domain identifier: bits 87:72 (§9.3).
pub open spec fn context_did(ctx: ContextEntry) -> u64 {
    bits(ctx.hi, 23, 8)
}

/// Whether a present context entry sets a reserved bit: bits 11:4, bit 71, bits 127:88, the
/// domain-ID bits beyond the supported width, and, unless the entry is pass-through, which
/// ignores it, bits 63:HAW of the second-stage pointer (§9.3).
pub open spec fn context_reserved_bit_set(caps: VtdCaps, ctx: ContextEntry) -> bool {
    let did_width = 4 + 2 * caps.nd;
    ||| ctx.lo & mask(11, 4) != 0
    ||| bit(ctx.hi, 7)
    ||| ctx.hi & mask(63, 24) != 0
    ||| did_width < 16 && ctx.hi & mask(23, (8 + did_width) as u64) != 0
    ||| context_tt(ctx) != 2 && ctx.lo >> caps.haw != 0
}

/// Whether the hardware supports a context entry's address width and translation type (§9.3).
pub open spec fn context_supported(caps: VtdCaps, ctx: ContextEntry) -> bool {
    let tt = context_tt(ctx);
    let aw = context_aw(ctx);
    &&& 1 <= aw <= 3 && bit(caps.sagaw, aw)
    &&& tt == 0 || (tt == 1 && caps.device_tlb) || (tt == 2 && caps.pass_through)
}

/// Whether a context entry is present, sets no reserved bit, and is supported.
pub open spec fn context_entry_valid(caps: VtdCaps, ctx: ContextEntry) -> bool {
    bit(ctx.lo, 0) && !context_reserved_bit_set(caps, ctx) && context_supported(caps, ctx)
}

/// The context entry for requester `source_id` in the root table at `rta`: the root entry for
/// its bus locates a context table, and the device and function select the entry (§3.4.2).
/// `None` means that the hardware blocks every request from `source_id` (Table 30: LRT.2,
/// LRT.3, LCT.2, LCT.3, LCT.4.1, LCT.4.2).
pub open spec fn context_entry(
    mem: PhysMem,
    caps: VtdCaps,
    rta: PhysAddr,
    source_id: u16,
) -> Option<ContextEntry> {
    let root = entry16_addr(rta, (source_id >> 8) as u64);
    let at = entry16_addr(mem(root), (source_id & 0xff) as u64);
    let ctx = ContextEntry { lo: mem(at), hi: mem((at + 8) as u64) };
    if root_entry_valid(caps, mem(root), mem((root + 8) as u64)) && context_entry_valid(caps, ctx) {
        Some(ctx)
    } else {
        None
    }
}

} // verus!
