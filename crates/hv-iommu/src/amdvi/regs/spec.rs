// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the values that hv writes to an AMD IOMMU's registers hold (§3.4.1, §3.4.15).

use vstd::prelude::*;

use super::*;

verus! {

/// The features that the Extended Feature Registers `efr` and `efr2` report (MMIO 0030h and
/// 01A0h): HATS in bits 11:10 of `efr`, where 00b, 01b, and 10b mean 4, 5, and 6 levels, IASup in
/// bit 6, PCSup in bit 9, PerfOptSup in bit 45, vIommuSup in bit 55, and HTRangeIgnore in bit 11
/// of `efr2`.
pub open spec fn features(efr: u64, efr2: u64) -> Features {
    let hats = (efr >> 10u64) & 3;
    Features {
        hats_levels: if hats == 3 {
            None
        } else {
            Some((4 + hats) as u64)
        },
        ia_sup: efr & 0x40 != 0,
        pc_sup: efr & 0x200 != 0,
        perf_opt_sup: efr & 0x2000_0000_0000 != 0,
        viommu_sup: efr & 0x80_0000_0000_0000 != 0,
        ht_range_ignore: efr2 & 0x800 != 0,
    }
}

/// The size of the register window of an IOMMU with features `f` (§2.3).
pub open spec fn window(f: Features) -> u64 {
    if f.pc_sup {
        0x8_0000
    } else {
        0x4000
    }
}

/// The control register that turns on an IOMMU whose control register read `read`.
pub open spec fn control_on(read: u64) -> u64 {
    (read & !CONTROL_OFF) | CONTROL_ON
}

/// Whether `base` is the address of a 4-KByte page that the IOMMU can reach: aligned, and below
/// 2^52, the widest physical address that its registers hold.
pub open spec fn page_base(base: u64) -> bool {
    base & 0xfff == 0 && base < 0x10_0000_0000_0000
}

/// The device table base register for a table of 64K entries at `base`.
pub open spec fn dev_tab(base: u64) -> u64 {
    base | 0x1ff
}

/// The table base that a device table, command buffer, or event log base register `r` holds, in
/// its bits 51:12.
pub open spec fn base_of(r: u64) -> u64 {
    r & 0x000f_ffff_ffff_f000
}

/// The device table base register `r`'s table base.
pub open spec fn dev_tab_base(r: u64) -> u64 {
    base_of(r)
}

/// The number of 32-byte entries of the device table that register `r` describes: 128 for each
/// of the Size field's (bits 8:0) value plus one 4-KByte pages.
pub open spec fn dev_tab_entries(r: u64) -> u64 {
    (((r & 0x1ff) + 1) * 128) as u64
}

/// The base register of a command buffer or an event log at `base` with 2^`len` entries.
pub open spec fn log_base(base: u64, len: u64) -> u64 {
    base | (len << 56u64)
}

/// The buffer base that a command buffer or event log base register `r` holds.
pub open spec fn log_base_of(r: u64) -> u64 {
    base_of(r)
}

/// The length field of a command buffer or event log base register `r`, bits 59:56: the buffer
/// holds 2^`log_len(r)` entries.
pub open spec fn log_len(r: u64) -> u64 {
    (r >> 56u64) & 0xf
}

/// The value of a head or tail pointer register that points at entry `index`.
pub open spec fn pointer(index: u64) -> u64 {
    index << 4u64
}

/// The entry that a head or tail pointer register's value `p` points at, from its bits 18:4.
pub open spec fn index(p: u64) -> u64 {
    (p >> 4u64) & 0x7fff
}

/// A device table base register keeps its table's base, and describes 64K entries.
pub proof fn lemma_dev_tab(base: u64)
    requires
        page_base(base),
    ensures
        dev_tab_base(dev_tab(base)) == base,
        dev_tab_entries(dev_tab(base)) == 0x1_0000,
{
    assert(base & 0xfff == 0 && base < 0x10_0000_0000_0000 ==> (base | 0x1ff)
        & 0x000f_ffff_ffff_f000 == base) by (bit_vector);
    assert((base | 0x1ff) & 0x1ff == 0x1ff) by (bit_vector);
}

/// A command buffer or event log base register keeps its buffer's base and length.
pub proof fn lemma_log_base(base: u64, len: u64)
    requires
        page_base(base),
        8 <= len <= 15,
    ensures
        log_base_of(log_base(base, len)) == base,
        log_len(log_base(base, len)) == len,
{
    assert(base & 0xfff == 0 && base < 0x10_0000_0000_0000 && len <= 15 ==> (base | (len << 56u64))
        & 0x000f_ffff_ffff_f000 == base) by (bit_vector);
    assert(base < 0x10_0000_0000_0000 && len <= 15 ==> ((base | (len << 56u64)) >> 56u64) & 0xf
        == len) by (bit_vector);
}

} // verus!
