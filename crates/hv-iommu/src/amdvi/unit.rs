// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! An AMD IOMMU's bring-up registers, and the trusted model of how the IOMMU responds to hv's
//! accesses to them (docs/architecture/boot.md, "AMD-Vi first").
//!
//! Every access is a trusted wrapper (`external_body`), whose specification says how it changes
//! [`Hw`], the state of the IOMMU that hv's proofs track. The order that §2.3.1 and the control
//! register ask for is in their preconditions: hv clears the exclusion range and points the IOMMU
//! at its device table, command buffer, and event log while the IOMMU is off, and only then turns
//! it on.

use vstd::prelude::*;

use super::mmio::Bus;
use super::regs::{
    CMD_BUF, CONTROL, DEV_TAB, EFR, EFR2, EVT_LOG, EXCL_BASE, EXCL_LIMIT, Features, STATUS,
    control_on, features,
};

#[cfg(test)]
mod tests;

verus! {

/// The state of an IOMMU that hv's proofs track.
pub struct Hw {
    /// What its Extended Feature Registers report, which never changes.
    pub features: Features,
    /// The control register (MMIO 0018h): as hv found it, then as hv writes it.
    pub control: u64,
    /// The device table, command buffer, and event log base registers (MMIO 0000h, 0008h, and
    /// 0010h), once hv has written them.
    pub dev_tab: Option<u64>,
    pub cmd_buf: Option<u64>,
    pub evt_log: Option<u64>,
    /// hv has cleared the exclusion range's base and limit registers (MMIO 0020h and 0028h).
    pub excl_clear: bool,
}

/// Whether the IOMMU is off: IommuEn (bit 0) clear, so that it translates nothing, reads no
/// commands, and writes no events (MMIO 0018h).
pub open spec fn off(hw: Hw) -> bool {
    hw.control & 1 == 0
}

/// Whether hv may turn the IOMMU on: it's off, its exclusion range is clear, and it knows hv's
/// device table, command buffer, and event log (§2.3.1).
pub open spec fn ready(hw: Hw) -> bool {
    &&& off(hw)
    &&& hw.excl_clear
    &&& hw.dev_tab is Some
    &&& hw.cmd_buf is Some
    &&& hw.evt_log is Some
}

/// An IOMMU's registers, through a bus.
pub struct Regs<B: Bus> {
    bus: B,
    efr_sup: bool,
    // Only ghost code reads the model, and plain builds erase it.
    #[allow(dead_code)]
    hw: Ghost<Hw>,
}

impl<B: Bus> Regs<B> {
    pub closed spec fn hw(&self) -> Hw {
        self.hw@
    }

    /// Takes over the IOMMU whose registers `bus` reaches, where `efr_sup` says whether its
    /// capability header reports the Extended Feature Registers (Capability Offset 00h's
    /// EFRSup). hv hasn't written any of its registers yet.
    #[verifier::external_body]
    pub fn new(bus: B, efr_sup: bool) -> (regs: Self)
        ensures
            regs.hw().dev_tab is None,
            regs.hw().cmd_buf is None,
            regs.hw().evt_log is None,
            !regs.hw().excl_clear,
    {
        Regs { bus, efr_sup, hw: Ghost::assume_new() }
    }

    /// Reads what the Extended Feature Registers report, or 0 for both where the IOMMU has none:
    /// the registers are reserved then, and may read anything (MMIO 0030h and 01A0h).
    #[verifier::external_body]
    pub fn features(&self) -> (f: Features)
        ensures
            f == self.hw().features,
    {
        if self.efr_sup {
            features(self.bus.read64(EFR), self.bus.read64(EFR2))
        } else {
            features(0, 0)
        }
    }

    /// Reads the control register, which only software changes (MMIO 0018h).
    #[verifier::external_body]
    pub fn control(&self) -> (c: u64)
        ensures
            c == self.hw().control,
    {
        self.bus.read64(CONTROL)
    }

    /// Reads the status register, which the IOMMU changes on its own (MMIO 2020h).
    #[verifier::external_body]
    pub fn status(&self) -> u64 {
        self.bus.read64(STATUS)
    }

    /// Clears the exclusion range's base and limit registers, which turns it off (ExEn and Allow
    /// clear), while the IOMMU is off (MMIO 0020h and 0028h). That holds outside SNP, which hv
    /// doesn't enable: there, 0020h holds the completion store's base, locked.
    #[verifier::external_body]
    pub fn clear_exclusion(&mut self)
        requires
            off(old(self).hw()),
        ensures
            final(self).hw() == (Hw { excl_clear: true, ..old(self).hw() }),
    {
        self.bus.write64(EXCL_BASE, 0);
        self.bus.write64(EXCL_LIMIT, 0)
    }

    /// Writes the device table base register `r` while the IOMMU is off (MMIO 0000h).
    #[verifier::external_body]
    pub fn set_dev_tab(&mut self, r: u64)
        requires
            off(old(self).hw()),
        ensures
            final(self).hw() == (Hw { dev_tab: Some(r), ..old(self).hw() }),
    {
        self.bus.write64(DEV_TAB, r)
    }

    /// Writes the command buffer base register `r` while the IOMMU is off, which also resets the
    /// command buffer's head and tail pointers to 0 (MMIO 0008h, §2.4).
    #[verifier::external_body]
    pub fn set_cmd_buf(&mut self, r: u64)
        requires
            off(old(self).hw()),
        ensures
            final(self).hw() == (Hw { cmd_buf: Some(r), ..old(self).hw() }),
    {
        self.bus.write64(CMD_BUF, r)
    }

    /// Writes the event log base register `r` while the IOMMU is off, which also clears the event
    /// log's head and tail pointers (MMIO 0010h, §2.5).
    #[verifier::external_body]
    pub fn set_evt_log(&mut self, r: u64)
        requires
            off(old(self).hw()),
        ensures
            final(self).hw() == (Hw { evt_log: Some(r), ..old(self).hw() }),
    {
        self.bus.write64(EVT_LOG, r)
    }

    /// Turns the IOMMU on, with its event log and command buffer, by writing `control_on` of the
    /// control register as hv found it (MMIO 0018h). It's ready: §2.3.1 asks for the bases before
    /// IommuEn, CmdBufEn, and EventLogEn.
    #[verifier::external_body]
    pub fn turn_on(&mut self)
        requires
            ready(old(self).hw()),
        ensures
            final(self).hw() == (Hw {
                control: super::regs::spec::control_on(old(self).hw().control),
                ..old(self).hw()
            }),
    {
        self.bus.write64(CONTROL, control_on(self.bus.read64(CONTROL)))
    }
}

} // verus!
