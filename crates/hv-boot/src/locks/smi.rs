// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The chipset's switch for SMIs, GBL_SMI_EN (T2, #3123): while it's off, the chipset raises none. A
//! root that could turn it off would give the firmware's SMI handler a command then, and turn it on
//! again once hv's CPUs go on with their registers, which the handler may change
//! (docs/threat-model.md). So the firmware must have locked it.
//!
//! The lock itself, SMI_LOCK, is in the memory of a device that the firmware hides. But a locked
//! switch doesn't move ([`table`](super::table)). So hv tries it at boot ([`is_locked`]): it writes
//! the switch the other way round, and reads it back. If it moved, hv puts it back, and refuses to
//! start.
//!
//! Nothing moves where nothing answers, either: such a port reads all ones, whatever hv writes. But
//! SMI_EN's BIOS_RLS always reads 0. So hv looks there first, and where it reads 1, hv writes
//! nothing, and refuses to start.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;

verus! {

/// How far SMI_EN, the register that holds the switch, is above PM1a's control register: they're
/// 30h and 4 ports above the same base.
pub const FROM_PM1A: u16 = 0x2c;

/// The switch: GBL_SMI_EN, SMI_EN's bit 0.
pub const GBL_SMI_EN: u32 = 1 << 0;

/// EOS, with which the firmware's handler ends an SMI. Software can only set it.
pub const EOS: u32 = 1 << 1;

/// BIOS_RLS, of which a 1 asks ACPI's software for an interrupt, and which always reads 0.
pub const BIOS_RLS: u32 = 1 << 7;

/// SMI_EN, as the datasheets describe its switch. The firmware's handler, which may change the
/// register at any time, is left out.
pub trait SmiEn {
    /// Whether the chipset answers at the register's port.
    spec fn answers(&self) -> bool;

    /// Whether the switch is on.
    spec fn on(&self) -> bool;

    /// Whether SMI_LOCK is set, which it then is until a reset.
    spec fn locked(&self) -> bool;

    /// Reads the register, whose BIOS_RLS reads 0. Where nothing answers, every bit reads 1.
    fn read(&mut self) -> (value: u32)
        ensures
            value & BIOS_RLS == 0 <==> old(self).answers(),
            old(self).answers() ==> (value & GBL_SMI_EN != 0 <==> final(self).on()),
            final(self).answers() == old(self).answers(),
            final(self).on() == old(self).on(),
            final(self).locked() == old(self).locked(),
    ;

    /// Writes `value` to the register. The switch takes its bit, unless it's locked.
    fn write(&mut self, value: u32)
        requires
            old(self).answers(),
            value & (EOS | BIOS_RLS) == 0,
        ensures
            final(self).answers() == old(self).answers(),
            final(self).on() == if old(self).locked() {
                old(self).on()
            } else {
                value & GBL_SMI_EN != 0
            },
            final(self).locked() == old(self).locked(),
    ;
}

/// SMI_EN's port, where PM1a's control register is at port `pm1a`, if its four ports are there.
pub fn port(pm1a: u16) -> (r: Option<u16>)
    ensures
        r == if pm1a + FROM_PM1A + 4 <= 0x1_0000 {
            Some((pm1a + FROM_PM1A) as u16)
        } else {
            None::<u16>
        },
{
    if pm1a <= 0xffff - (FROM_PM1A + 3) {
        Some(pm1a + FROM_PM1A)
    } else {
        None
    }
}

/// Whether the firmware has locked the switch, or `None` where nothing answers at the register's
/// port. The switch is afterwards as it was before.
pub fn is_locked<R: SmiEn>(smi_en: &mut R) -> (r: Option<bool>)
    ensures
        r == if old(smi_en).answers() {
            Some(old(smi_en).locked())
        } else {
            None::<bool>
        },
        final(smi_en).on() == old(smi_en).on(),
{
    let before = smi_en.read();
    if before & BIOS_RLS != 0 {
        return None;
    }
    smi_en.write(turned(before));
    let after = smi_en.read();
    let stayed = before & GBL_SMI_EN == after & GBL_SMI_EN;
    proof {
        proofs::lemma_switch(before);
        proofs::lemma_switch(after);
    }
    if !stayed {
        smi_en.write(turned(after));
    }
    Some(stayed)
}

/// What turns the switch of a register that reads `value` the other way round, and leaves the rest
/// as it is.
fn turned(value: u32) -> (r: u32)
    ensures
        r & (EOS | BIOS_RLS) == 0,
        r & GBL_SMI_EN != 0 <==> value & GBL_SMI_EN == 0,
        r | GBL_SMI_EN | EOS | BIOS_RLS == value | GBL_SMI_EN | EOS | BIOS_RLS,
{
    proof {
        proofs::lemma_turned(value);
    }
    (value ^ GBL_SMI_EN) & !(EOS | BIOS_RLS)
}

} // verus!
