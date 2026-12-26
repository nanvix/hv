// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The platform's lock bits (docs/architecture/boot.md, "VT-d first"). Before firmware hands over,
//! it locks the host bridge's registers that place memory, and it closes SMRAM. Were a lock open,
//! the root could remap memory around hv, or write SMM code, which runs above hv, so hv refuses to
//! start (owner decision, 2026-12-01). hv reads each lock at boot, through the legacy PCI
//! configuration ports or `rdmsr`, and `first_open` says which one, if any, firmware left open. A
//! register that hv can't read, such as an MSR that the processor doesn't have, leaves its lock
//! open.
//!
//! [`table`] lists, by their PCI IDs, the host bridges whose locks hv knows, and their locks: that
//! is hv's hardware model of the platform's locks (docs/TRUSTED.md). hv refuses to start on any
//! other host bridge, unless hv.toml's development-only override lets it.
//!
//! Firmware must also have left off, on every CPU, the features with which a processor writes memory
//! by itself, which [`writers`] lists: `check_writers` says which one, if any, is on.
//!
//! `check_known`, `check_closed`, and `check_smrr` make hv's decisions in the order that hv's boot
//! takes them, and a [`Refusal`] says why hv refuses, in the words of hv's log, so that tools that
//! predict hv's refusals off the machine print hv's own lines. One lock, the chipset's for its SMIs,
//! hv can't read, so it tries what it locks ([`smi`]).
//!
//! [`units`] is the model of these host bridges' VT-d units, and checks that the DMAR leaves none
//! of them out.

use core::fmt;

use units::Unit;
use vstd::prelude::*;

pub mod smi;
#[cfg(verus_keep_ghost)]
pub mod spec;
pub mod table;
#[cfg(test)]
mod tests;
pub mod units;
pub mod writers;

use writers::{Feature, WRITERS, Writer};

verus! {

/// The I/O port of the legacy PCI configuration mechanism's address register, CONFIG_ADDRESS.
pub const CONFIG_ADDRESS: u16 = 0xcf8;

/// The I/O port of its data register, CONFIG_DATA.
pub const CONFIG_DATA: u16 = 0xcfc;

/// IA32_SMRR_PHYSBASE: SMRR's base (bits 31:12) and memory type. Like IA32_SMRR_PHYSMASK, only SMM
/// can write it (SDM Vol. 4, Table 2-2).
pub const IA32_SMRR_PHYSBASE: u32 = 0x1f2;

/// IA32_SMRR_PHYSMASK: SMRR's mask (bits 31:12) and valid bit.
pub const IA32_SMRR_PHYSMASK: u32 = 0x1f3;

/// IA32_SMRR_PHYSMASK's valid bit.
pub const SMRR_VALID: u64 = 1 << 11;

/// SMRR's base and mask bits, 31:12.
pub const SMRR_MASK: u64 = 0xffff_f000;

/// Where a lock is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Register {
    /// The doubleword at this 4-byte-aligned offset of the host bridge's PCI configuration space:
    /// bus 0, device 0, function 0.
    Config(u8),
    /// A model-specific register.
    Msr(u32),
}

/// A lock's register, by its name in the datasheets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name {
    BiosDone,
    Ggc,
    Pavpc,
    Dpr,
    MesegMask,
    Pam0,
    RemapBase,
    RemapLimit,
    Tom,
    Touud,
    Bdsm,
    Bgsm,
    Tsegmb,
    Tolud,
    Smramc,
    LtLockMemory,
    SmrrPhysMask,
}

/// A lock that firmware must have closed: its register has every bit of `all` set, and at least
/// one bit of `any`, unless `any` is 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lock {
    pub name: Name,
    pub register: Register,
    pub all: u64,
    pub any: u64,
}

/// The CONFIG_ADDRESS value that reads the doubleword at `offset` of the configuration space of
/// `function`, on bus 0: enable (bit 31), `function`'s device (bits 7:3) and function (bits 2:0),
/// and the offset's doubleword. The host bridge is function 0.
pub fn config_address(function: u8, offset: u8) -> (address: u32)
    ensures
        address == spec::config_address(function, offset),
{
    0x8000_0000u32 | (function as u32) << 8 | (offset as u32 & 0xfc)
}

/// Whether `value`, `lock`'s register, closes `lock`. A register that hv couldn't read (`None`),
/// such as an MSR that the processor doesn't have, leaves its lock open.
pub fn closed(lock: &Lock, value: Option<u64>) -> (r: bool)
    ensures
        r == spec::closed(*lock, value),
{
    match value {
        Some(value) => value & lock.all == lock.all && (lock.any == 0 || value & lock.any != 0),
        None => false,
    }
}

/// The first of `locks` that `values`, each one's register in order, leaves open; `None` if
/// firmware closed them all.
pub fn first_open(locks: &[Lock], values: &[Option<u64>]) -> (open: Option<usize>)
    requires
        locks@.len() == values@.len(),
    ensures
        match open {
            Some(i) => {
                &&& i < locks@.len()
                &&& !spec::closed(locks@[i as int], values@[i as int])
                &&& forall|j: int|
                    #![trigger locks@[j]]
                    0 <= j < i ==> spec::closed(locks@[j], values@[j])
            },
            None => spec::all_closed(locks@, values@),
        },
{
    let mut i = 0;
    while i < locks.len()
        invariant
            locks@.len() == values@.len(),
            i <= locks@.len(),
            forall|j: int| #![trigger locks@[j]] 0 <= j < i ==> spec::closed(locks@[j], values@[j]),
        decreases locks@.len() - i,
    {
        if !closed(&locks[i], values[i]) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// SMRR's range, from IA32_SMRR_PHYSBASE `base` and IA32_SMRR_PHYSMASK `mask`: its first byte and
/// its size, if `mask` is valid and its bits select a power-of-two size, to which the base is
/// aligned. An address is then in the range if its bits that the mask selects are the base's.
pub fn smrr_range(base: u64, mask: u64) -> (range: Option<(u64, u64)>)
    ensures
        range == spec::smrr_range(base, mask),
{
    let size = (!(mask as u32 & SMRR_MASK as u32)) as u64 + 1;
    let first = (base as u32 & SMRR_MASK as u32) as u64;
    if mask & SMRR_VALID != 0 && size & (size - 1) == 0 && first & (size - 1) == 0 {
        Some((first, size))
    } else {
        None
    }
}

/// Whether SMRR's range, from `base` and `mask`, covers the addresses from `start` to `end`, of
/// which there is at least one.
pub fn smrr_covers(base: u64, mask: u64, start: u64, end: u64) -> (r: bool)
    ensures
        r == spec::smrr_covers(base, mask, start, end),
{
    match smrr_range(base, mask) {
        Some((first, size)) => start < end && first <= start && end <= first + size,
        None => false,
    }
}

/// Whether the processor may have `writer`'s feature, from `max`, its highest basic CPUID leaf, and
/// `leaf`, the EAX, EBX, ECX, and EDX of `writer`'s leaf.
pub fn may_have(writer: &Writer, max: u32, leaf: &[u32; 4]) -> (r: bool)
    ensures
        r == spec::may_have(*writer, max, leaf@),
{
    writer.leaf <= max && (leaf[0] & writer.needs[0] != 0 || leaf[1] & writer.needs[1] != 0
        || leaf[2] & writer.needs[2] != 0 || leaf[3] & writer.needs[3] != 0)
}

/// Whether `value`, what `writer`'s MSR reads, has the feature on. Nothing turns it on where the CPU
/// doesn't have the feature or the MSR (`None`).
pub fn on(writer: &Writer, value: Option<u64>) -> (r: bool)
    ensures
        r == spec::on(*writer, value),
{
    match value {
        Some(value) => value & writer.on != 0,
        None => false,
    }
}

/// Why hv refuses to start on what firmware left, or on its host bridge's VT-d units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// hv doesn't know the locks of the host bridge with these PCI vendor and device IDs.
    Unknown { vendor: u16, device: u16 },
    /// Firmware left `lock` open on the host bridge `vendor:device`: its register reads `value`,
    /// or nothing if it's an MSR that the processor doesn't have.
    Open { vendor: u16, device: u16, lock: Lock, value: Option<u64> },
    /// SMRR's range, from IA32_SMRR_PHYSBASE `base` and IA32_SMRR_PHYSMASK `mask` (`None` where
    /// RDMSR faults), doesn't cover TSEG, from `start` to `end`.
    Smrr { base: Option<u64>, mask: Option<u64>, start: u64, end: u64 },
    /// The SMRR of the CPU that hv numbers `index` isn't the bootstrap processor's.
    CpuSmrr { index: u32 },
    /// Firmware left `writer`'s feature on, on the CPU that hv numbers `index`: its MSR reads
    /// `value`.
    Writes { index: u32, writer: Writer, value: Option<u64> },
    /// MCHBAR, which reads `mchbar`, has its window off, or not where hv can read all of it, so hv
    /// can't tell where the VT-d units are.
    Mchbar { mchbar: u64 },
    /// `unit` is off, though there's a device behind it: its register reads `bar`.
    UnitOff { unit: Unit, bar: u64 },
    /// The DMAR leaves out `unit`, whose registers are `at` this address, though there's a device
    /// behind it.
    UnitLeftOut { unit: Unit, at: u64 },
    /// `unit`'s registers are `at` this address, and so are those of another device's unit.
    UnitsShareBase { unit: Unit, at: u64 },
    /// PCIEXBAR, which reads `pciexbar`, has room for a second PCI segment, where the processor's
    /// Thunderbolt ports may be.
    SecondSegment { pciexbar: u32 },
    /// The Thunderbolt port at this function of 00:07 has IDs that hv doesn't know, so it can't
    /// tell which unit is the port's.
    UnknownPort { function: u8, vendor: u16, device: u16 },
    /// Firmware left the chipset's switch for SMIs open: a write moves it, in SMI_EN at `port`. Or hv
    /// doesn't find SMI_EN (`None`): the FADT names no PM1a control register, its port would be past
    /// the last one, or nothing answers there.
    SmiSwitch { port: Option<u16> },
}

/// A refusal as hv's log says it, after `hv: error: `: "hv refuses to start: ", then why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused(pub Refusal);

/// Checks that hv knows the locks of the host bridge whose PCI vendor and device IDs are `vendor`
/// and `device`.
pub fn check_known(vendor: u16, device: u16) -> (r: Result<(), Refusal>)
    ensures
        r is Ok <==> vendor == table::INTEL && table::HOST_BRIDGES@.contains(device),
        r is Err ==> r == Err::<(), Refusal>(Refusal::Unknown { vendor, device }),
{
    if table::known(vendor, device) {
        Ok(())
    } else {
        Err(Refusal::Unknown { vendor, device })
    }
}

/// Checks that `values`, the registers of the locks of host bridge `vendor:device` in
/// [`table::LOCKS`]' order, close every lock: if not, hv refuses with the first that they leave
/// open.
pub fn check_closed(vendor: u16, device: u16, values: &[Option<u64>]) -> (r: Result<(), Refusal>)
    requires
        values@.len() == table::LOCKS@.len(),
    ensures
        r is Ok <==> spec::all_closed(table::LOCKS@, values@),
{
    match first_open(table::LOCKS.as_slice(), values) {
        Some(i) => Err(Refusal::Open { vendor, device, lock: table::LOCKS[i], value: values[i] }),
        None => Ok(()),
    }
}

/// TSEG, the SMRAM that the host bridge places: from TSEGMB's base, in its doubleword `tsegmb`,
/// to BGSM's, in `bgsm`.
pub fn tseg(tsegmb: u32, bgsm: u32) -> (r: (u64, u64))
    ensures
        r == spec::tseg(tsegmb, bgsm),
{
    (tsegmb as u64 & table::BASE_BITS, bgsm as u64 & table::BASE_BITS)
}

/// Checks that SMRR's range, from IA32_SMRR_PHYSBASE `base` and IA32_SMRR_PHYSMASK `mask` (`None`
/// where RDMSR faults), covers TSEG, from the host bridge's doublewords `tsegmb` and `bgsm`; if so,
/// returns the two MSRs.
pub fn check_smrr(base: Option<u64>, mask: Option<u64>, tsegmb: u32, bgsm: u32) -> (r: Result<
    (u64, u64),
    Refusal,
>)
    ensures
        r is Ok <==> spec::smrr_covers_tseg(base, mask, tsegmb, bgsm),
        r matches Ok((b, m)) ==> base == Some(b) && mask == Some(m),
{
    let (start, end) = tseg(tsegmb, bgsm);
    match (base, mask) {
        (Some(b), Some(m)) if smrr_covers(b, m, start, end) => Ok((b, m)),
        _ => Err(Refusal::Smrr { base, mask, start, end }),
    }
}

/// Checks that firmware left every feature of [`WRITERS`] off on the CPU that hv numbers `index`,
/// from `values`, what the MSR of each reads there, in order (`on`): if not, hv refuses with the
/// first that's on.
pub fn check_writers(index: u32, values: &[Option<u64>; 4]) -> (r: Result<(), Refusal>)
    ensures
        r is Ok <==> forall|i: int| 0 <= i < 4 ==> !#[trigger] spec::on(WRITERS@[i], values@[i]),
        r matches Err(refusal) ==> exists|i: int|
            0 <= i < 4 && #[trigger] spec::on(WRITERS@[i], values@[i]) && refusal == (
            Refusal::Writes { index, writer: WRITERS@[i], value: values@[i] }),
{
    let mut i = 0;
    while i < 4
        invariant
            i <= 4,
            forall|j: int| 0 <= j < i ==> !#[trigger] spec::on(WRITERS@[j], values@[j]),
        decreases 4 - i,
    {
        if on(&WRITERS[i], values[i]) {
            return Err(Refusal::Writes { index, writer: WRITERS[i], value: values[i] });
        }
        i += 1;
    }
    Ok(())
}

/// Says why hv refuses to start, for its log. Verus has no model of `core::fmt`, so it skips this
/// (docs/TRUSTED.md).
#[verifier::external]
impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let reading = |f: &mut fmt::Formatter<'_>, value: Option<u64>|
            match value {
                Some(value) => write!(f, "reads {value:#x}"),
                None => f.write_str("faults on RDMSR"),
            };
        match *self {
            Refusal::Unknown { vendor, device } => {
                write!(f, "hv doesn't know the lock bits of host bridge {vendor:04x}:{device:04x}")
            },
            Refusal::Open { vendor, device, lock, value } => {
                let name = match lock.name {
                    Name::BiosDone => "MSR_BIOS_DONE's IA_UNTRUSTED on every thread",
                    Name::Ggc => "GGC.GGCLCK",
                    Name::Pavpc => "PAVPC.PAVPLCK",
                    Name::Dpr => "DPR.LOCK",
                    Name::MesegMask => "MESEG_MASK.MELCK",
                    Name::Pam0 => "PAM0.LOCK",
                    Name::RemapBase => "REMAPBASE.LOCK",
                    Name::RemapLimit => "REMAPLIMIT.LOCK",
                    Name::Tom => "TOM.LOCK",
                    Name::Touud => "TOUUD.LOCK",
                    Name::Bdsm => "BDSM.LOCK",
                    Name::Bgsm => "BGSM.LOCK",
                    Name::Tsegmb => "TSEGMB.LOCK",
                    Name::Tolud => "TOLUD.LOCK",
                    Name::Smramc => "SMRAMC.D_LCK",
                    Name::LtLockMemory => "LT_LOCK_MEMORY",
                    Name::SmrrPhysMask => "IA32_SMRR_PHYSMASK's valid range",
                };
                write!(f, "firmware left {name} open on host bridge {vendor:04x}:{device:04x}: ")?;
                match lock.register {
                    Register::Config(offset) => write!(f, "configuration offset {offset:#x} ")?,
                    Register::Msr(index) => write!(f, "MSR {index:#x} ")?,
                }
                reading(f, value)
            },
            Refusal::Smrr { base, mask, start, end } => {
                write!(f, "SMRR doesn't cover TSEG, {start:#x} to {end:#x}: IA32_SMRR_PHYSBASE ")?;
                reading(f, base)?;
                f.write_str(", IA32_SMRR_PHYSMASK ")?;
                reading(f, mask)
            },
            Refusal::CpuSmrr { index } => {
                write!(f, "CPU {index}'s SMRR differs from the bootstrap processor's")
            },
            Refusal::Writes { index, writer, value } => {
                let (feature, msr) = match writer.feature {
                    Feature::ProcessorTrace => ("Processor Trace", "IA32_RTIT_CTL"),
                    Feature::HardwareFeedback => (
                        "the hardware feedback interface",
                        "IA32_HW_FEEDBACK_CONFIG",
                    ),
                    Feature::Pebs => ("PEBS", "IA32_PEBS_ENABLE"),
                    Feature::RemoteActionRequests => ("Remote Action Requests", "MSR_RAR_CONTROL"),
                };
                write!(f, "firmware left {feature} on, with which CPU {index} writes memory by ")?;
                write!(f, "itself: {msr} (MSR {:#x}) ", writer.msr)?;
                reading(f, value)
            },
            Refusal::Mchbar { mchbar } => {
                f.write_str("hv can't tell where the host bridge's VT-d units are: MCHBAR ")?;
                reading(f, Some(mchbar))
            },
            Refusal::UnitOff { unit, bar } => {
                let (devices, register) = unit.names();
                write!(f, "nothing translates the DMA of {devices}: {register} ")?;
                reading(f, Some(bar))?;
                f.write_str(", so its VT-d unit is off")
            },
            Refusal::UnitLeftOut { unit, at } => {
                let (devices, register) = unit.names();
                write!(f, "nothing translates the DMA of {devices}: the DMAR leaves out ")?;
                write!(f, "{register}'s VT-d unit, at {at:#x}")
            },
            Refusal::UnitsShareBase { unit, at } => {
                let (devices, _) = unit.names();
                write!(f, "the VT-d unit of {devices} is at {at:#x}, and so is another one")
            },
            Refusal::SecondSegment { pciexbar } => {
                f.write_str("hv can't tell where the Thunderbolt ports are: PCIEXBAR ")?;
                reading(f, Some(pciexbar.into()))?;
                f.write_str(", with room for a second PCI segment")
            },
            Refusal::UnknownPort { function, vendor, device } => {
                write!(f, "hv doesn't know the VT-d unit of the Thunderbolt port at ")?;
                write!(f, "00:07.{function}, {vendor:04x}:{device:04x}")
            },
            Refusal::SmiSwitch { port: Some(port) } => {
                write!(f, "firmware left the switch for SMIs open: GBL_SMI_EN, at port {port:#x}")
            },
            Refusal::SmiSwitch { port: None } => {
                f.write_str("the FADT's PM1a control register doesn't lead to the switch for SMIs")
            },
        }
    }
}

/// Says that hv refuses to start, and why, as hv's log does. Verus skips this, as it does
/// `Refusal`'s.
#[verifier::external]
impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "hv refuses to start: {}", self.0)
    }
}

} // verus!
