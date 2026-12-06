// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-ctl's device as hv-ctl.md gives it: where an access lands, what hv refuses, and what a read
//! returns.
use vstd::prelude::*;

use super::*;
use crate::hvctl::config::spec::valid as config_valid;
use crate::hvctl::config::spec::{ConfigView, decodes, dword as config_dword, mask, shift};
use crate::hvctl::msix::PBA_START;
use crate::hvctl::msix::proofs::lemma_zero;
use crate::hvctl::msix::spec::initial as msix_initial;
use crate::hvctl::msix::spec::valid as msix_valid;
use crate::hvctl::msix::spec::{
    MsixView, bit, dword as msix_dword, pending, settled, unmasked, value,
};
use hv_abi_verus::hvctl::BAR0_SIZE;

verus! {

/// The device as values: its configuration space, BAR0's registers, and where its ECAM range and
/// its register window lie.
pub struct DeviceView {
    pub config: ConfigView,
    pub msix: MsixView,
    pub ecam: u64,
    pub window: u64,
}

impl View for Device {
    type V = DeviceView;

    open(super) spec fn view(&self) -> DeviceView {
        DeviceView { config: self.config@, msix: self.msix@, ecam: self.ecam, window: self.window }
    }
}

/// Where hv may put the device: its ECAM range 1-MiB-aligned, its register window aligned to BAR0's
/// size, both inside the address space, and apart.
pub open spec fn placed(ecam: u64, window: u64) -> bool {
    &&& ecam as int % ECAM_BYTES as int == 0
    &&& ecam + ECAM_BYTES <= 0x1_0000_0000_0000_0000
    &&& window as int % BAR0_SIZE as int == 0
    &&& window + BAR0_SIZE <= 0x1_0000_0000_0000_0000
    &&& window + BAR0_SIZE <= ecam || ecam + ECAM_BYTES <= window
}

/// Whether `addr` lies in the device's ECAM range.
pub open spec fn in_ecam(d: DeviceView, addr: u64) -> bool {
    d.ecam <= addr < d.ecam + ECAM_BYTES
}

/// Whether `addr` lies in the device's register window.
pub open spec fn in_window(d: DeviceView, addr: u64) -> bool {
    d.window <= addr < d.window + BAR0_SIZE
}

/// Where an access at `addr` lands in its function's configuration space, in the ECAM range.
pub open spec fn page(d: DeviceView, addr: u64) -> u16 {
    ((addr - d.ecam) % PAGE as int) as u16
}

/// Where an access at `addr` lands in BAR0, in the register window.
pub open spec fn offset(d: DeviceView, addr: u64) -> u16 {
    (addr - d.window) as u16
}

/// Whether hv refuses an access of `size` bytes at `addr` with #GP: in the ECAM range, one that
/// isn't 1, 2, or 4 bytes, naturally aligned, and in the window, one that isn't 4 or 8.
pub open spec fn refused(d: DeviceView, addr: u64, size: u8) -> bool {
    if in_ecam(d, addr) {
        !config_valid(page(d, addr), size)
    } else {
        !msix_valid(offset(d, addr), size)
    }
}

/// Whether an access at `addr` reaches the device's state: function 0's configuration space in the
/// ECAM range, or BAR0's registers while BAR0 decodes the window.
pub open spec fn reaches(d: DeviceView, addr: u64) -> bool {
    if in_ecam(d, addr) {
        addr - d.ecam < PAGE
    } else {
        decodes(d.config, d.window)
    }
}

/// All ones, in `size` bytes.
pub open spec fn all_ones(size: u8) -> u64 {
    if size == 8 {
        0xffff_ffff_ffff_ffff
    } else if size == 4 {
        0xffff_ffff
    } else if size == 2 {
        0xffff
    } else {
        0xff
    }
}

/// What a read of `size` bytes at `addr` returns: what the access reaches, or all ones.
pub open spec fn reads(d: DeviceView, addr: u64, size: u8) -> u64 {
    if !reaches(d, addr) {
        all_ones(size)
    } else if in_ecam(d, addr) {
        let p = page(d, addr);
        ((config_dword(d.config, (p / 4) as int) >> shift(p)) & mask(size)) as u64
    } else {
        value(d.msix, offset(d, addr), size)
    }
}

/// At reset, no entry waits, so none waits that may send.
pub proof fn lemma_reset_settled(m: MsixView, open: bool)
    requires
        forall|i: int| #[trigger] msix_dword(m, i) == msix_initial(m.entries, i),
        1 <= m.entries <= 255,
    ensures
        settled(m, open),
{
    assert forall|k: int| 0 <= k < m.entries implies !(#[trigger] pending(m, k) && unmasked(
        m,
        open,
        k,
    )) by {
        let i = PBA_START + k / 32;
        assert(msix_dword(m, i) == msix_initial(m.entries, i));
        lemma_zero(bit(k));
    }
}

} // verus!
