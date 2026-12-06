// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What a stage B VP's accesses to its vLAPIC do once they exited to hv (hv-spec's `Exit::Apic`):
//! a RDMSR or a WRMSR of one of the APIC's MSRs (`switch::spec::apic_msr`), or a MOV from or to
//! CR8 (docs/architecture/vlapic.md, "Running a stage B VP"). hv serves each from the VP's vLAPIC
//! under the slot's lock (`apic`'s rules), and completes the instruction, raises #GP, or ends the
//! run for an EOI broadcast after it releases the lock.

#[cfg(test)]
mod tests;

use vstd::prelude::*;

use hv_vlapic::registers::Effect;
use hv_vlapic::vlapic::Vlapic;

verus! {

/// IA32_APIC_BASE's MSR index.
pub const IA32_APIC_BASE: u32 = 0x1b;

/// IA32_TSC_DEADLINE's MSR index.
pub const IA32_TSC_DEADLINE: u32 = 0x6e0;

/// A stage B VP's access to its vLAPIC (hv-spec's `ApicAccess`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// RDMSR of this MSR.
    Read(u32),
    /// WRMSR of this MSR.
    Write(u32),
    /// MOV from CR8.
    Cr8Read,
    /// MOV to CR8.
    Cr8Write,
}

/// What the vLAPIC made of an access (hv-spec's `ApicResult`, with the vLAPIC's state after it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The access raises #GP(0), and the vLAPIC is as it was.
    Fault,
    /// A read, of this value.
    Read(u64),
    /// A write, with what the vLAPIC asks of hv beyond its registers: an EOI broadcast, which ends
    /// the run, an IPI to send, or a timer register's write. A write may change more than its
    /// effect says, `Effect::None` included: IA32_TSC_DEADLINE, the LVT timer entry, or a change of
    /// IA32_APIC_BASE's mode may arm, move, or disarm the timer, and the TPR, CR8, an EOI, or the
    /// SVR may change which pending interrupt the vLAPIC lets through. So after every write, the
    /// caller reads the timer again (`Vlapic::armed_deadline`) and plans the next entry anew.
    Written(Effect),
}

/// Serves `access` from `vlapic`, where `operand` is a write's value (EDX:EAX, or the register of a
/// MOV to CR8) and `maxphyaddr` the VP's physical-address width. A read and a fault leave the
/// vLAPIC as it was.
pub fn serve(vlapic: &mut Vlapic, access: Access, operand: u64, maxphyaddr: u64) -> (o: Outcome)
    requires
        maxphyaddr < 64,
        access matches Access::Read(msr) ==> crate::switch::spec::apic_msr(msr),
        access matches Access::Write(msr) ==> crate::switch::spec::apic_msr(msr),
    ensures
        o is Fault || o is Read ==> final(vlapic)@ == old(vlapic)@,
{
    match access {
        Access::Read(msr) => if msr == IA32_APIC_BASE {
            Outcome::Read(vlapic.apic_base())
        } else if msr == IA32_TSC_DEADLINE {
            Outcome::Read(vlapic.tsc_deadline())
        } else {
            match vlapic.rdmsr(msr) {
                Some(value) => Outcome::Read(value),
                None => Outcome::Fault,
            }
        },
        Access::Write(msr) => if msr == IA32_APIC_BASE {
            if vlapic.set_apic_base(operand, maxphyaddr) {
                Outcome::Written(Effect::None)
            } else {
                Outcome::Fault
            }
        } else if msr == IA32_TSC_DEADLINE {
            vlapic.set_tsc_deadline(operand);
            Outcome::Written(Effect::None)
        } else {
            match vlapic.wrmsr(msr, operand) {
                Some(effect) => Outcome::Written(effect),
                None => Outcome::Fault,
            }
        },
        Access::Cr8Read => Outcome::Read(vlapic.cr8()),
        Access::Cr8Write => if vlapic.set_cr8(operand) {
            Outcome::Written(Effect::None)
        } else {
            Outcome::Fault
        },
    }
}

} // verus!
