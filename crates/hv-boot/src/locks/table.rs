// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The host bridges whose locks hv knows, and their locks: hv's hardware model of the platform's
//! lock bits (docs/TRUSTED.md, "Hardware models"), from Intel's datasheets for the families that
//! [`HOST_BRIDGES`] lists.
//!
//! On these families, firmware ends its work by setting MSR_BIOS_DONE's IA_UNTRUSTED (bit 0), a
//! write-once bit, on each thread, which "locks the memory configuration from changes by software
//! that is running on this thread". Its package bit (bit 1) says that every thread of the package
//! has it (SDM Vol. 4, Table 2-44, which §2.17.4 and §2.17.5 extend to these families). The
//! datasheets' volume 2 gives the host bridge's registers that place memory, MCHBAR, PCIEXBAR,
//! DMIBAR, and the VT-d units' windows (GFXVTBAR and VTDPVC0BAR) the access "BIOS RW, SMM R, OS R":
//! once firmware is done, software outside SMM, the root included, only reads them. The PAM
//! registers stay writable ("OS RW") unless PAM0's lock is set.
//!
//! hv requires IA_UNTRUSTED on every thread; SMRR valid over a range that covers TSEG, the SMRAM
//! that the host bridge places, on every CPU, which keeps software outside SMM out of SMRAM and
//! which only SMM can change (SDM Vol. 4, Table 2-2); and, as defense in depth, every lock bit that
//! the datasheets give the host bridge's registers.
//!
//! The chipsets beside these host bridges are the 500 to 700 series: 631120 and 710279 describe those
//! on the processor's package, and 680836 and 743845 the desktops'. Each has PM1a's control register 4
//! ports above the base of its power management's ports (section 4.2.2), and SMI_EN 30h ports above
//! it (section 4.2.5, and in 680836 and 743845 section 4.2.4). SMI_EN's bit 0, GBL_SMI_EN, turns the
//! chipset's SMIs on and off, and software may write it until the firmware locks it: "When the
//! SMI_LOCK bit is set, this bit cannot be changed". SMI_LOCK then stays set: "once set, this bit can
//! only be cleared by RSMRST#" (section 4.3.2). hv requires that lock, too ([`smi`](super::smi)). Bit
//! 7 of SMI_EN, BIOS_RLS, "always reads a '0'", so a port that reads 1 there isn't SMI_EN's.

use vstd::prelude::*;

use super::{IA32_SMRR_PHYSMASK, Lock, Name, Register, SMRR_MASK, SMRR_VALID};

verus! {

/// Intel's PCI vendor ID.
pub const INTEL: u16 = 0x8086;

/// The host bridges whose locks hv knows: bus 0, device 0, function 0 of vendor [`INTEL`], by
/// device ID, from the "Host Device ID (DID0)" tables of their datasheets' volume 1, for the lines
/// whose volume 2 gives the host bridge's registers (Intel document numbers in parentheses). A
/// device ID that more than one line lists names the same host bridge in each. Before a line comes
/// in whose processors have architectural PEBS (CPUID.23H:EAX[5]), [`writers`](super::writers) needs
/// a row for it.
pub const HOST_BRIDGES: [u16; 21] = [
// 11th generation Intel Core, UP3, UP4, and H35 lines (631121, Table 15-3; 631122).

    0x9a02,
    0x9a04,
    0x9a12,
    0x9a14,
    0x9a1a,
    // 12th generation Intel Core, S line (655258, Table 102; 655259).
    0x4610,
    0x4630,
    0x4648,
    0x4650,
    0x4660,
    0x4668,
    // 12th generation Intel Core, H line (655258, Table 102; 710723).
    0x4621,
    0x4629,
    0x4641,
    0x4649,
    // 13th and 14th generation Intel Core, S line and its refresh (743844, Table 103; 743846),
    // besides 0x4610, 0x4630, and 0x4648, which are the 12th generation's S line's.
    0x4640,
    0xa700,
    0xa703,
    0xa704,
    0xa705,
    0xa740,
];

/// QEMU's q35 host bridge. hv knows none of its locks, but the chipset beside it, QEMU's model of the
/// ICH9, has the switch for SMIs, and its lock, as [`HOST_BRIDGES`]' chipsets do (hw/isa/lpc_ich9.c).
/// So hv's tests show how it tries the switch.
pub const Q35: u16 = 0x29c0;

/// MSR_BIOS_DONE.
pub const MSR_BIOS_DONE: u32 = 0x151;

/// MSR_BIOS_DONE's IA_UNTRUSTED, the SDM's BIOS done indication, which firmware sets on each
/// thread.
pub const IA_UNTRUSTED: u64 = 1 << 0;

/// MSR_BIOS_DONE's package BIOS done indication: every thread of the package has IA_UNTRUSTED.
pub const PACKAGE_BIOS_DONE: u64 = 1 << 1;

/// BGSM's offset in the host bridge's configuration space: the base of GTT stolen memory, where
/// TSEG ends.
pub const BGSM: u8 = 0xb4;

/// TSEGMB's offset: the base of TSEG, SMRAM below the graphics stolen memory.
pub const TSEGMB: u8 = 0xb8;

/// BGSM's and TSEGMB's bits 31:20, which hold their base: TSEG spans the addresses from TSEGMB's to
/// BGSM's, and the processor relies on SMRR to keep software outside SMM out of it (the datasheets'
/// volume 2, "TSEG").
pub const BASE_BITS: u64 = 0xfff0_0000;

/// The locks that firmware must have closed on [`HOST_BRIDGES`]: IA_UNTRUSTED on every thread,
/// SMRR valid over a range, and the lock bit of each host-bridge register that the datasheets
/// lock ("Locked by"), in the configuration-space doubleword that starts with the register. Each
/// lock bit is the register's bit 0, but PAVPC's PAVPLCK, its bit 2, and PAM0's locks every PAM
/// register.
pub const LOCKS: [Lock; 12] = [
    Lock {
        name: Name::BiosDone,
        register: Register::Msr(MSR_BIOS_DONE),
        all: IA_UNTRUSTED | PACKAGE_BIOS_DONE,
        any: 0,
    },
    Lock {
        name: Name::SmrrPhysMask,
        register: Register::Msr(IA32_SMRR_PHYSMASK),
        all: SMRR_VALID,
        any: SMRR_MASK,
    },
    Lock { name: Name::Ggc, register: Register::Config(0x50), all: 1, any: 0 },
    Lock { name: Name::Pavpc, register: Register::Config(0x58), all: 1 << 2, any: 0 },
    Lock { name: Name::Dpr, register: Register::Config(0x5c), all: 1, any: 0 },
    Lock { name: Name::Pam0, register: Register::Config(0x80), all: 1, any: 0 },
    Lock { name: Name::Tom, register: Register::Config(0xa0), all: 1, any: 0 },
    Lock { name: Name::Touud, register: Register::Config(0xa8), all: 1, any: 0 },
    Lock { name: Name::Bdsm, register: Register::Config(0xb0), all: 1, any: 0 },
    Lock { name: Name::Bgsm, register: Register::Config(BGSM), all: 1, any: 0 },
    Lock { name: Name::Tsegmb, register: Register::Config(TSEGMB), all: 1, any: 0 },
    Lock { name: Name::Tolud, register: Register::Config(0xbc), all: 1, any: 0 },
];

/// Whether hv knows the locks of the host bridge whose PCI vendor and device IDs are `vendor` and
/// `device`: [`LOCKS`] if so.
pub fn known(vendor: u16, device: u16) -> (r: bool)
    ensures
        r == (vendor == INTEL && HOST_BRIDGES@.contains(device)),
{
    vendor == INTEL && holds(HOST_BRIDGES.as_slice(), device)
}

/// Whether the chipset beside the host bridge whose PCI vendor and device IDs are `vendor` and
/// `device` has the switch for SMIs where [`smi`](super::smi) looks for it.
pub fn has_smi_switch(vendor: u16, device: u16) -> (r: bool)
    ensures
        r == (vendor == INTEL && (HOST_BRIDGES@.contains(device) || device == Q35)),
{
    known(vendor, device) || vendor == INTEL && device == Q35
}

/// Whether `devices` holds `device`.
fn holds(devices: &[u16], device: u16) -> (r: bool)
    ensures
        r == devices@.contains(device),
{
    let mut i = 0;
    while i < devices.len()
        invariant
            i <= devices.len(),
            forall|j: int| 0 <= j < i ==> devices@[j] != device,
        decreases devices.len() - i,
    {
        if devices[i] == device {
            return true;
        }
        i += 1;
    }
    false
}

} // verus!
