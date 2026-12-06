// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's configuration space as hv-ctl.md's table gives it: for each doubleword of the header,
//! the bits that a write keeps (`writable`), and what every other bit reads (`fixed`).
use vstd::prelude::*;

use super::*;

verus! {

/// The configuration space as values: the header's doublewords, and N.
pub struct ConfigView {
    pub regs: Seq<u32>,
    pub entries: u16,
}

impl View for Config {
    type V = ConfigView;

    open(super) spec fn view(&self) -> ConfigView {
        ConfigView { regs: self.regs@, entries: self.entries }
    }
}

/// The header has `REGS` doublewords, the bits of each that a write doesn't keep read as the
/// contract gives them, and N is from 1 to `MAX_ENTRIES`.
pub open spec fn wf(c: ConfigView) -> bool {
    &&& c.regs.len() == REGS
    &&& 1 <= c.entries <= MAX_ENTRIES
    &&& forall|i: int| 0 <= i < REGS ==> #[trigger] c.regs[i] & !writable(i) == fixed(i, c.entries)
}

/// The doubleword at offset `4 * i`, as the root reads it: 0 past the header.
pub open spec fn dword(c: ConfigView, i: int) -> u32 {
    if 0 <= i < REGS {
        c.regs[i]
    } else {
        0
    }
}

/// Whether the function may send its MSI-X messages (hv-ctl.md, "Delivery"): MSI-X Enable (40h)
/// and Bus Master Enable (04h) are set, and the Function Mask (40h) is clear.
pub open spec fn gates_open(c: ConfigView) -> bool {
    &&& dword(c, 16) & MSIX_ENABLE != 0
    &&& dword(c, 1) & BUS_MASTER != 0
    &&& dword(c, 16) & FUNCTION_MASK == 0
}

/// BAR0's address: its address bits in 10h, and 14h.
pub open spec fn bar0(c: ConfigView) -> u64 {
    (dword(c, 5) as u64) << 32 | (dword(c, 4) & BAR0_LOW) as u64
}

/// Whether BAR0 decodes the register window at `window` (hv-ctl.md, "Its registers"): it holds the
/// window's address, and Memory Space Enable (04h) is set.
pub open spec fn decodes(c: ConfigView, window: u64) -> bool {
    bar0(c) == window && dword(c, 1) & MEMORY_SPACE != 0
}

/// The bits of the doubleword at offset `4 * i` that a write keeps: Command's Memory Space Enable,
/// Bus Master Enable, and INTx Disable (04h); the cache line size (0Ch); BAR0's address (10h and
/// 14h); the interrupt line (3Ch); and Message Control's Function Mask and MSI-X Enable (40h).
pub open spec fn writable(i: int) -> u32 {
    if i == 1 {
        COMMAND_BITS
    } else if i == 3 || i == 15 {
        0xff
    } else if i == 4 {
        BAR0_LOW
    } else if i == 5 {
        0xffff_ffff
    } else if i == 16 {
        FUNCTION_MASK | MSIX_ENABLE
    } else {
        0
    }
}

/// What the other bits of the doubleword at offset `4 * i` read, with an MSI-X table of `entries`
/// entries: the vendor and device IDs (00h), and again as the subsystem's (2Ch); Status's
/// Capabilities List (06h); the revision and class code (08h); BAR0's type (10h); the capabilities
/// pointer (34h); MSI-X's ID and Table Size, N - 1 (40h); and where the table and the PBA lie in
/// BAR0 (44h and 48h). Every other bit reads 0: among them the header type's (a single function),
/// BAR2 to BAR5, the expansion ROM, the interrupt pin (no INTx), and the next capability pointer.
pub open spec fn fixed(i: int, entries: u16) -> u32 {
    if i == 0 || i == 11 {
        VENDOR_ID as u32 | (DEVICE_ID as u32) << 16
    } else if i == 1 {
        CAPABILITIES_LIST
    } else if i == 2 {
        REVISION as u32 | CLASS << 8
    } else if i == 4 {
        BAR0_TYPE
    } else if i == 13 {
        MSIX_CAP
    } else if i == 16 {
        MSIX_ID | ((entries - 1) as u32) << 16
    } else if i == 17 {
        TABLE_OFFSET
    } else if i == 18 {
        PBA_OFFSET
    } else {
        0
    }
}

/// What a write keeps at reset: BAR0 holds the register window's address, `window`.
pub open spec fn initial(window: u64, i: int) -> u32 {
    if i == 4 {
        window as u32
    } else if i == 5 {
        (window >> 32) as u32
    } else {
        0
    }
}

/// An access of `size` bytes at `offset` in the function's space, naturally aligned.
pub open spec fn valid(offset: u16, size: u8) -> bool {
    &&& size == 1 || size == 2 || size == 4
    &&& offset < SPACE
    &&& offset % (size as u16) == 0
}

/// How far an access at `offset` lies into its doubleword, in bits.
pub open spec fn shift(offset: u16) -> u32 {
    ((offset % 4) * 8) as u32
}

/// The low `size` bytes of a doubleword.
pub open spec fn mask(size: u8) -> u32 {
    if size == 1 {
        0xff
    } else if size == 2 {
        0xffff
    } else {
        0xffff_ffff
    }
}

/// The bits of its doubleword that an access of `size` bytes at `offset` covers.
pub open spec fn lanes(offset: u16, size: u8) -> u32 {
    mask(size) << shift(offset)
}

/// `old`, with the bits in `m` taken from `new`.
pub open spec fn merge(old: u32, new: u32, m: u32) -> u32 {
    (old & !m) | (new & m)
}

} // verus!
