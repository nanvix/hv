// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Which instructions cause VM exits in VMX non-root operation (SDM Vol. 3C §28.1): RDMSR,
//! WRMSR, and the I/O instructions, whose exits the MSR and I/O bitmaps select (§28.1.3,
//! §27.6.4, §27.6.9).
//!
//! The predicates describe executions that pass the checks with priority over VM exits
//! (§28.1.1), such as the CPL 0 requirement of RDMSR and WRMSR and the I/O-permission checks of
//! the I/O instructions; other executions fault instead.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::addr::*;
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::vmx::controls::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// Bit `n` of the bit array at `base`: bit `n % 8` of byte `n / 8` (§27.6.4, §27.6.9), read from
/// memory as one little-endian 64-bit word per 8-byte-aligned address.
pub open spec fn bitmap_bit(mem: PhysMem, base: PhysAddr, n: u64) -> bool {
    bit(mem((base + n / 64 * 8) as u64), n % 64)
}

/// Whether the MSR bitmaps cover MSR `msr`: 00000000H to 00001FFFH and C0000000H to C0001FFFH
/// (§28.1.3).
pub open spec fn msr_in_bitmaps(msr: u32) -> bool {
    msr <= 0x1fff || (0xc000_0000 <= msr && msr <= 0xc000_1fff)
}

/// The offset in the MSR-bitmap page of the bitmap for MSR `msr`: 0 for reads and 800H for
/// writes of the low MSRs, and 400H and C00H for the high MSRs (§27.6.9).
pub open spec fn msr_bitmap_offset(msr: u32, write: bool) -> u64 {
    let access: u64 = if write {
        0x800
    } else {
        0
    };
    let range: u64 = if msr >= 0xc000_0000 {
        0x400
    } else {
        0
    };
    (access + range) as u64
}

/// Whether RDMSR (`write` false) or WRMSR (`write` true) with ECX = `msr` causes a VM exit in
/// VMX non-root operation with controls `c` (§28.1.3): always without "use MSR bitmaps" and for
/// an MSR that the bitmaps don't cover, and otherwise when the MSR's bit in its bitmap is 1.
pub open spec fn msr_access_exits(mem: PhysMem, c: VmcsControls, msr: u32, write: bool) -> bool {
    ||| !c.msr_bitmaps()
    ||| !msr_in_bitmaps(msr)
    ||| bitmap_bit(
        mem,
        (c.msr_bitmap + msr_bitmap_offset(msr, write)) as u64,
        (msr & 0x1fff) as u64,
    )
}

/// The I/O-bitmap bit for port `port`: bit `port` of I/O bitmap A for ports 0000H to 7FFFH, and
/// bit `port - 8000H` of I/O bitmap B for ports 8000H to FFFFH (§27.6.4).
pub open spec fn io_bitmap_bit(mem: PhysMem, c: VmcsControls, port: u64) -> bool {
    if port < 0x8000 {
        bitmap_bit(mem, c.io_bitmap_a, port)
    } else {
        bitmap_bit(mem, c.io_bitmap_b, (port - 0x8000) as u64)
    }
}

/// Whether an IN, INS, OUT, or OUTS instruction that accesses the `size` ports from `port` (1,
/// 2, or 4) causes a VM exit in VMX non-root operation with controls `c` (§28.1.3): with "use
/// I/O bitmaps", when the bit of a port that it accesses is 1, or when the access wraps around
/// from FFFFH to 0000H; without it, when "unconditional I/O exiting" is 1.
pub open spec fn io_access_exits(mem: PhysMem, c: VmcsControls, port: u16, size: u64) -> bool
    recommends
        size == 1 || size == 2 || size == 4,
{
    if c.io_bitmaps() {
        ||| port + size > 0x1_0000
        ||| exists|p: u64| port <= p < port + size && #[trigger] io_bitmap_bit(mem, c, p)
    } else {
        c.unconditional_io_exiting()
    }
}

} // verus!
