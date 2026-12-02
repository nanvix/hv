// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Interprocessor interrupts (IPIs) in x2APIC mode (SDM Vol. 3A §13.6, §13.8, §13.12): what an
//! IPI that software sends by writing the interrupt command register (ICR, MSR 830H) delivers,
//! which local APICs it addresses, and what it does to a processor in VMX operation (Vol. 3C
//! §26.8, §28.2, §28.4.1).
//!
//! hv puts every local APIC in x2APIC mode before it starts the root, so xAPIC mode isn't
//! modeled. Each logical processor has a unique x2APIC ID, and FFFF_FFFFH is never one
//! (§13.12.1.3).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

verus! {

/// The delivery mode of an IPI (ICR bits 10:8, §13.6.1, Figure 13-28).
pub enum DeliveryMode {
    Fixed,
    Smi,
    Nmi,
    /// INIT. Pentium 4 and later processors don't support INIT level de-assert, so the level and
    /// trigger-mode flags (ICR bits 14 and 15) don't change it.
    Init,
    /// A start-up IPI (SIPI).
    StartUp,
}

/// Whether ICR value `icr` sets no reserved bit that WRMSR checks: bits 31:20, 17:16, and 13.
/// WRMSR raises #GP for a write that sets one (§13.12.1.3, Figure 13-28). Bit 12, the delivery
/// status of xAPIC mode, which x2APIC mode removes (§13.12.9), is ignored on writes.
pub open spec fn icr_reserved_clear(icr: u64) -> bool {
    icr & (mask(31, 20) | mask(17, 16) | mask(13, 13)) == 0
}

/// The delivery mode that ICR value `icr` names, or `None` for the reserved values 001b (lowest
/// priority, which only xAPIC mode supports), 011b, and 111b.
pub open spec fn icr_delivery_mode(icr: u64) -> Option<DeliveryMode> {
    match bits(icr, 10, 8) {
        0 => Some(DeliveryMode::Fixed),
        2 => Some(DeliveryMode::Smi),
        4 => Some(DeliveryMode::Nmi),
        5 => Some(DeliveryMode::Init),
        6 => Some(DeliveryMode::StartUp),
        _ => None,
    }
}

/// The vector (ICR bits 7:0): the interrupt that a fixed IPI delivers, and the start-up page
/// that a SIPI names. The other delivery modes ignore it.
pub open spec fn icr_vector(icr: u64) -> u64 {
    bits(icr, 7, 0)
}

/// Whether the IPI uses logical destination mode (ICR bit 11) rather than physical.
pub open spec fn icr_logical(icr: u64) -> bool {
    bit(icr, 11)
}

/// The destination shorthand (ICR bits 19:18): 00b none, 01b self, 10b all including self, and
/// 11b all excluding self.
pub open spec fn icr_shorthand(icr: u64) -> u64 {
    bits(icr, 19, 18)
}

/// The destination field (ICR bits 63:32, §13.12.9).
pub open spec fn icr_destination(icr: u64) -> u64 {
    icr >> 32
}

/// The logical x2APIC ID that x2APIC mode derives from x2APIC ID `id`, as its LDR reads: the
/// cluster ID, ID bits 19:4, in bits 31:16, and 1 << ID[3:0] in bits 15:0 (§13.12.10.2).
pub open spec fn logical_id(id: u32) -> u64 {
    (bits(id as u64, 19, 4) << 16) | (1u64 << bits(id as u64, 3, 0))
}

/// Whether the IPI that the local APIC with x2APIC ID `sender` sends with ICR value `icr`
/// addresses the local APIC with x2APIC ID `target` (§13.6.2, §13.12.9, §13.12.10). Without a
/// shorthand, FFFF_FFFFH is a broadcast in both destination modes; otherwise physical mode names
/// an x2APIC ID, and logical mode a cluster ID (bits 31:16) and a set of logical IDs in that
/// cluster (bits 15:0). A shorthand overrides the destination mode and field.
pub open spec fn ipi_addresses(sender: u32, icr: u64, target: u32) -> bool {
    let dest = icr_destination(icr);
    let ldr = logical_id(target);
    match icr_shorthand(icr) {
        0 => {
            ||| dest == 0xffff_ffff
            ||| !icr_logical(icr) && dest == target as u64
            ||| icr_logical(icr) && dest >> 16 == ldr >> 16 && dest & ldr & 0xffff != 0
        },
        1 => target == sender,
        2 => true,
        _ => target != sender,
    }
}

/// The VMX state of a processor that accepts an IPI.
pub enum CpuState {
    /// VMX root operation, in which hv runs.
    Root,
    /// VMX non-root operation, with the current VMCS's "external-interrupt exiting", "NMI
    /// exiting", and "virtual NMIs" controls (Table 27-5), its blocking by STI or by MOV SS (bit
    /// 0 or 1 of the interruptibility state) and by NMI (bit 3, Table 27-3), and its activity
    /// state: 0 active, 1 HLT, 2 shutdown, or 3 wait-for-SIPI (§27.4.2).
    NonRoot {
        external_interrupt_exiting: bool,
        nmi_exiting: bool,
        virtual_nmis: bool,
        blocking_by_sti_or_mov_ss: bool,
        blocking_by_nmi: bool,
        activity: u32,
    },
}

/// What an IPI that a processor accepts does there.
pub enum IpiEffect {
    /// A VM exit with this basic exit reason (Appendix C): 0 for an NMI ("exception or NMI"), 1
    /// for an external interrupt, 3 for an INIT signal, and 4 for a SIPI.
    VmExit(u64),
    /// Either `VmExit` with this basic exit reason, at once, or `Pending`: while blocking by STI
    /// or by MOV SS lasts, which is implementation-specific (§28.4.1), and, for a fixed
    /// interrupt, until the local APIC dispatches it, which it does only once the interrupt's
    /// priority class exceeds the processor-priority class (§13.8.3.1, §13.8.4).
    VmExitOrPending(u64),
    /// Delivery through the IDT of the software that runs, with this vector, once RFLAGS.IF,
    /// blocking by STI or by MOV SS, the processor priority, or NMI blocking allow it: a fixed
    /// interrupt's vector, or 2 for an NMI.
    Delivered(u64),
    /// Held pending while the processor's state blocks it.
    Pending,
    /// Discarded.
    Discarded,
}

/// The effect of an accepted IPI with delivery mode `mode` and vector `vector` at a processor
/// in state `cpu`, or `None` for an SMI, which isn't modeled. VMX root operation blocks INIT
/// (§26.8). In VMX non-root operation, an external interrupt or an NMI causes a VM exit if the
/// corresponding control is 1, and an INIT always does. With such a control 1, blocking by STI
/// or by MOV SS may or may not hold the external interrupt or the NMI pending (§28.4.1), and the
/// local APIC holds a fixed interrupt until the processor priority lets it dispatch it
/// (§13.8.3.1), so the VM exit may come later. With "virtual NMIs" 0, blocking by NMI holds
/// NMIs pending, also with "NMI exiting" 1; with "virtual NMIs" 1, NMIs are never blocked that
/// way (Table 27-5). A SIPI causes a VM exit in the wait-for-SIPI state and is discarded in any
/// other. The wait-for-SIPI state blocks external interrupts, NMIs, and INIT, and the shutdown
/// state blocks external interrupts (§28.2).
pub open spec fn ipi_effect(cpu: CpuState, mode: DeliveryMode, vector: u64) -> Option<IpiEffect> {
    match cpu {
        CpuState::Root => match mode {
            DeliveryMode::Fixed => Some(IpiEffect::Delivered(vector)),
            DeliveryMode::Nmi => Some(IpiEffect::Delivered(2)),
            DeliveryMode::Init => Some(IpiEffect::Pending),
            DeliveryMode::StartUp => Some(IpiEffect::Discarded),
            DeliveryMode::Smi => None,
        },
        CpuState::NonRoot {
            external_interrupt_exiting,
            nmi_exiting,
            virtual_nmis,
            blocking_by_sti_or_mov_ss,
            blocking_by_nmi,
            activity,
        } => {
            let wait_for_sipi = activity == 3;
            match mode {
                DeliveryMode::Fixed => if wait_for_sipi || activity == 2 {
                    Some(IpiEffect::Pending)
                } else if external_interrupt_exiting {
                    Some(IpiEffect::VmExitOrPending(1))
                } else {
                    Some(IpiEffect::Delivered(vector))
                },
                DeliveryMode::Nmi => if wait_for_sipi || (blocking_by_nmi && !virtual_nmis) {
                    Some(IpiEffect::Pending)
                } else if nmi_exiting && blocking_by_sti_or_mov_ss {
                    Some(IpiEffect::VmExitOrPending(0))
                } else if nmi_exiting {
                    Some(IpiEffect::VmExit(0))
                } else {
                    Some(IpiEffect::Delivered(2))
                },
                DeliveryMode::Init => if wait_for_sipi {
                    Some(IpiEffect::Pending)
                } else {
                    Some(IpiEffect::VmExit(3))
                },
                DeliveryMode::StartUp => if wait_for_sipi {
                    Some(IpiEffect::VmExit(4))
                } else {
                    Some(IpiEffect::Discarded)
                },
                DeliveryMode::Smi => None,
            }
        },
    }
}

} // verus!
