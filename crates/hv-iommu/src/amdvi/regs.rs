// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The registers of an AMD IOMMU that hv uses (§3.4), and the values that it writes to them
//! (docs/architecture/boot.md, "AMD-Vi first").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The offsets of the registers that hv accesses in an IOMMU's register window (§3.4.1, §3.4.9,
/// §3.4.13, §3.4.15, §3.4.16): the device table's, the command buffer's, and the event log's
/// bases, the control register, the exclusion range's base and limit, the two Extended Feature
/// Registers, the Performance Optimization Control Register, the command buffer's and the event
/// log's head and tail pointers, and the status register. All are 8 bytes wide but the
/// Performance Optimization Control Register, which has 4.
pub const DEV_TAB: usize = 0x0000;

pub const CMD_BUF: usize = 0x0008;

pub const EVT_LOG: usize = 0x0010;

pub const CONTROL: usize = 0x0018;

pub const EXCL_BASE: usize = 0x0020;

pub const EXCL_LIMIT: usize = 0x0028;

pub const EFR: usize = 0x0030;

/// The Performance Optimization Control Register (MMIO 016Ch), which exists where EFR reports
/// PerfOptSup, and is reserved otherwise (§3.4.9).
pub const PERF_OPT: usize = 0x016c;

pub const EFR2: usize = 0x01a0;

pub const CMD_HEAD: usize = 0x2000;

pub const CMD_TAIL: usize = 0x2008;

pub const EVT_HEAD: usize = 0x2010;

pub const EVT_TAIL: usize = 0x2018;

pub const STATUS: usize = 0x2020;

/// The bytes of the register window that hv maps: its first 16 KBytes, which every IOMMU has, and
/// which hold every register above (§2.3).
pub const MAPPED: u64 = 0x4000;

/// The alignment of a register window's base. The specification disagrees with itself: Capability
/// Offset 04h's field definition requires the base's bits 18:14 clear, while the paragraph that
/// introduces the register allows a 16-KByte-aligned base without performance counters (§3.2).
/// hv takes the strict reading. A base with those bits clear decodes the same under both, and
/// hv must keep the whole window out of the root's nested tables: under the looser reading, a
/// processor that follows the field definition could place the window at the 512-KByte boundary
/// below the base that IVRS reports, and hv's exclusion would miss its start.
pub const WINDOW_ALIGN: u64 = 0x8_0000;

/// The control register's bits that hv sets to turn an IOMMU on (MMIO 0018h): IommuEn (bit 0);
/// HtTunEn (bit 1), so that a HyperTransport tunnel's upstream traffic is translated too, whatever
/// IVHD's flag says, where Linux follows the flag, since with it clear that traffic isn't
/// translated at all; EventLogEn (bit 2); Coherent (bit 10), so that the IOMMU's device-table
/// reads snoop the CPU caches; and CmdBufEn (bit 12).
pub const CONTROL_ON: u64 = 0x1407;

/// The control register's bits that hv keeps clear, the features that it doesn't use (MMIO 0018h):
/// the event and completion-wait interrupts (bits 3 and 4), since hv polls; peripheral page
/// requests (13 to 15, 39, 42, and 45); guest translation (16); guest virtual APIC (17, 25 to 29,
/// and 55); the dual logs (30 to 33); device table segmentation (34 to 36), which `amdvi` doesn't
/// model; memory address routing (40); host access and dirty updates (46 and 47); x2APIC
/// interrupts (50 and 51); the virtualized IOMMU (52 and 53); tiered memory page migration (56);
/// and SNP's guest virtual APIC modes (61 to 63). Also the bits that the specification reserves
/// outright (49 and 57), which software writes as 0 (§3). *Reading:* hv assumes, from that rule,
/// that a later revision keeps 0 as the behavior that revision 3.11 describes, which `amdvi`
/// models.
pub const CONTROL_OFF: u64 = 0xe3be_e59f_fe03_e018;

/// Control register bits (MMIO 0018h): IommuEn (bit 0), and CmdBufEn (bit 12), with both of which
/// the IOMMU fetches commands, and EventLogEn (bit 2), with which, and IommuEn, it logs events.
pub const IOMMU_EN: u64 = 0x1;

pub const CMD_BUF_EN: u64 = 0x1000;

pub const EVENT_LOG_EN: u64 = 0x4;

/// Status register bits (MMIO 2020h): the event log overflowed (bit 0), an event was logged (bit
/// 1), a COMPLETION_WAIT completed (bit 2), and the event log and the command buffer run (bits 3
/// and 4).
pub const EVENT_OVERFLOW: u64 = 0x1;

pub const EVENT_LOG_INT: u64 = 0x2;

pub const COM_WAIT_INT: u64 = 0x4;

pub const EVENT_LOG_RUN: u64 = 0x8;

pub const CMD_BUF_RUN: u64 = 0x10;

/// PerfOptEn, bit 13 of the Performance Optimization Control Register (MMIO 016Ch), whose other
/// bits are reserved: set, it lets privileged integrated devices, such as GPUs, reach system
/// memory without the IOMMU (§3.4.9).
pub const PERF_OPT_EN: u32 = 0x2000;

/// The size of a command and of an event log entry: 16 bytes (§2.4, §2.5).
pub const ENTRY: u64 = 16;

/// What hv uses of an IOMMU's Extended Feature Registers (MMIO 0030h and 01A0h). Where an IOMMU
/// doesn't have one, such as EFR without Capability Offset 00h's EFRSup, the register is reserved
/// and may read anything, so the caller passes 0 for it instead of reading it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Features {
    /// HATS (EFR bits 11:10): the host translation levels supported, 4 to 6, or `None` for the
    /// reserved encoding 11b.
    pub hats_levels: Option<u64>,
    /// IASup (EFR bit 6): INVALIDATE_IOMMU_ALL is supported (§2.4.8).
    pub ia_sup: bool,
    /// PCSup (EFR bit 9): performance counters, with a 512-KByte register window (§2.3).
    pub pc_sup: bool,
    /// PerfOptSup (EFR bit 45): the Performance Optimization Control Register exists, whose
    /// PerfOptEn lets privileged integrated devices bypass the IOMMU (§3.4.9).
    pub perf_opt_sup: bool,
    /// vIommuSup (EFR bit 55): the IOMMU has the virtualized IOMMU, whose MMIO regions' bases
    /// lie in its function's vendor-specific capability block (§2.10, §3.3).
    pub viommu_sup: bool,
    /// HTRangeIgnore (EFR2 bit 11): the HyperTransport range is translated like other addresses
    /// (§2.1.2), which `amdvi` doesn't model.
    pub ht_range_ignore: bool,
}

/// The features that the Extended Feature Registers `efr` and `efr2` report.
pub fn features(efr: u64, efr2: u64) -> (f: Features)
    ensures
        f == spec::features(efr, efr2),
{
    let hats = (efr >> 10u64) & 3;
    proof {
        assert((efr >> 10u64) & 3 <= 3) by (bit_vector);
    }
    Features {
        hats_levels: if hats == 3 {
            None
        } else {
            Some(4 + hats)
        },
        ia_sup: efr & 0x40 != 0,
        pc_sup: efr & 0x200 != 0,
        perf_opt_sup: efr & 0x2000_0000_0000 != 0,
        viommu_sup: efr & 0x80_0000_0000_0000 != 0,
        ht_range_ignore: efr2 & 0x800 != 0,
    }
}

/// The size of the register window of an IOMMU with features `f`, which the root's nested tables
/// leave out: 512 KBytes with performance counters, and 16 KBytes otherwise (§2.3).
pub fn window(f: &Features) -> (w: u64)
    ensures
        w == spec::window(*f),
{
    if f.pc_sup {
        0x8_0000
    } else {
        0x4000
    }
}

/// The control register with which hv turns an IOMMU on, from the value `read` that it read
/// there: the reset value, since hv refuses an IOMMU that firmware left enabled. hv sets
/// `CONTROL_ON`, Coherent among it, clears `CONTROL_OFF`, the reserved bits among it, and keeps
/// the rest as read: among them BlkStopMrkEn's (bit 41) reset to 1; PassPW, ResPassPW, and Isoc
/// (bits 8, 9, and 11), whose resets to 0 are the strict ordering, and which firmware sets as its
/// platform needs; the invalidation time-out; the SMI filter's enables, firmware's protection of
/// SMM; SlfWBdis (bit 23), which the specification names without describing, and which Linux
/// keeps as read too; and CRW (bits 21:18), which is read-only.
pub fn control_on(read: u64) -> (c: u64)
    ensures
        c == spec::control_on(read),
{
    (read & !CONTROL_OFF) | CONTROL_ON
}

/// The device table base register for a table at `base` with all 64K entries: bits 51:12 the
/// base, and Size 1FFh, for 512 pages of 4 KBytes (MMIO 0000h).
pub fn dev_tab(base: u64) -> (r: u64)
    requires
        spec::page_base(base),
    ensures
        r == spec::dev_tab(base),
        spec::dev_tab_base(r) == base,
        spec::dev_tab_entries(r) == 0x1_0000,
{
    proof {
        spec::lemma_dev_tab(base);
    }
    base | 0x1ff
}

/// The base register of a command buffer or an event log at `base` with 2^`len` entries of 16
/// bytes: bits 51:12 the base, and bits 59:56 `len`, at least 8, for 4 KBytes (MMIO 0008h and
/// 0010h).
pub fn log_base(base: u64, len: u64) -> (r: u64)
    requires
        spec::page_base(base),
        8 <= len <= 15,
    ensures
        r == spec::log_base(base, len),
        spec::log_base_of(r) == base,
        spec::log_len(r) == len,
{
    proof {
        spec::lemma_log_base(base, len);
    }
    base | (len << 56u64)
}

/// The head or tail pointer register's value for entry `index` of a command buffer or an event
/// log: its byte offset, in bits 18:4 (MMIO 2000h to 2018h).
pub fn pointer(index: u64) -> (p: u64)
    requires
        index < 0x8000,
    ensures
        p == spec::pointer(index),
        spec::index(p) == index,
{
    proof {
        assert(index < 0x8000 ==> ((index << 4u64) >> 4u64) & 0x7fff == index) by (bit_vector);
    }
    index << 4u64
}

/// The entry that head or tail pointer register value `p` points at.
pub fn index(p: u64) -> (i: u64)
    ensures
        i == spec::index(p),
        i < 0x8000,
{
    proof {
        assert((p >> 4u64) & 0x7fff < 0x8000) by (bit_vector);
    }
    (p >> 4u64) & 0x7fff
}

} // verus!
