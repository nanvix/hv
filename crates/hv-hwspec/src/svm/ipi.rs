// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What an interprocessor interrupt (IPI) does to a processor under SVM (APM Vol. 2 §15.13,
//! §15.17, §15.21.1, §15.21.8, §15.27.8, §15.28, §15.30.1, Tables 15-12 and 15-13; §16.5,
//! §16.11.3, §16.13), the counterpart of `apic::ipi_effect`'s VMX states, and which x2APIC ICR
//! values a WRMSR accepts on AMD processors.
//!
//! SVM has no state in which a guest waits for a SIPI, and no SIPI intercept. An INIT puts a
//! processor in its INIT state, "a halted state (INIT state) which is responsive only to a
//! subsequent Startup IPI" (§15.27.8, §16.5), and the APM describes SIPIs only for that state,
//! so what a SIPI does to a processor in any other state is left open (strict). A processor in the
//! INIT state runs neither hv nor a guest, so the model leaves that state out. A hypervisor
//! therefore parks a guest's application processors itself, and turns the guest's INIT and SIPI
//! IPIs, whose ICR writes it intercepts, into its own signals.
//!
//! A processor that takes an INIT "reinitializes the control registers, segment registers and GP
//! registers in a manner similar to RESET" and resumes at RESET's address (§15.21.8), so hv would
//! lose it. VM_CR.R_INIT turns such an INIT into #SX, which consumes it (§15.28). An INIT that
//! arrives while GIF is 0, or that a guest's INIT intercept caught, stays pending until GIF is set,
//! and is then taken or redirected by R_INIT as it is at that moment, so #SX too comes only once
//! GIF is 1 (§15.13.4, §15.21.8, §15.28). An INIT that the platform asserts on the INIT pin is
//! handled as an INIT IPI is, since §15.21.8 applies the same mechanisms to both: `ipi_effect`'s
//! INIT cases are the pin's too, and R_INIT redirects it as #SX with error code 1.
//!
//! In x2APIC mode, the ICR's low half is xAPIC's, but for its reserved bits and message types
//! (§16.13), so its message types and destination fields read as `apic` reads them. Physical mode
//! names an x2APIC ID, FFFF_FFFFh broadcasts (§16.13), logical mode names a cluster and a set of
//! logical IDs in it, which each processor matches against its Logical Destination Register (MSR
//! 80Dh, §16.14), and the shorthands are xAPIC's (§16.5). A processor derives its LDR from its
//! x2APIC ID as `apic::logical_id` does: "logical_id[15:0] = 1 << x2APIC_ID[3:0] and
//! cluster_id[15:0] = x2APIC_ID[19:4]" (§16.14). So `apic::ipi_addresses` is AMD's addressing.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::apic::*;
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::svm::exit::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// VM_CR.R_INIT, bit 1 of `vm_cr`: while it's set, an INIT that the processor would take becomes
/// #SX (§15.30.1). VM_CR.LOCK stops writes to LOCK and SVMDIS only, so R_INIT stays writable.
pub open spec fn r_init(vm_cr: u64) -> bool {
    bit(vm_cr, 1)
}

/// The SVM state of a processor that accepts an IPI, outside the INIT state.
pub enum SvmCpuState {
    /// Host mode, with GIF `gif` and VM_CR.R_INIT `r_init`.
    Host { gif: bool, r_init: bool },
    /// Running a guest, where GIF is 1, with the VMCB's INTR, NMI, and INIT intercepts and
    /// VM_CR.R_INIT `r_init`. VMRUN sets GIF (§15.5.1) and virtual GIF is off
    /// (`vmrun::vmcb_modeled`), but a guest may clear GIF with CLGI unless its VMCB intercepts
    /// CLGI (§15.17); such a guest's state is left out.
    Guest { intr: bool, nmi: bool, init: bool, r_init: bool },
}

/// What an IPI that a processor accepts does there.
pub enum SvmIpiEffect {
    /// A #VMEXIT with this exit code at the next instruction boundary, after which the IPI's
    /// event stays pending for the host (Table 15-12).
    Exit(u64),
    /// Either `Exit` with this exit code, or `Pending` while the guest's state holds the event
    /// back: a maskable interrupt waits for RFLAGS.IF, the host's at VMRUN with V_INTR_MASKING
    /// (§15.21.1), for the interrupt shadow, and for the local APIC's priority, and an NMI may wait
    /// one instruction after STI (§15.13.2). After the #VMEXIT, the event stays pending for the
    /// host (§15.13, Table 15-13).
    ExitOrPending(u64),
    /// Delivery to the software that runs, hv in host mode and the guest in a guest, with this
    /// vector, once what masks the event allows it: a fixed interrupt's vector, 2 for an NMI, or 30
    /// for #SX, a fault with error code 1 that consumes the INIT (§15.28). Each goes through the
    /// IDT, but for a guest's #SX, which, like any exception that a guest raises, exits instead
    /// where its VMCB intercepts exception 30 (§15.21.8, `svm::intercepts::exception_exits`), the
    /// INIT consumed either way.
    Delivered(u64),
    /// Held pending until GIF is 1 (Table 15-10).
    Pending,
    /// The processor takes INIT (§15.21.8).
    Init,
}

/// The effect of an accepted IPI with delivery mode `mode` and vector `vector` at a processor in
/// state `cpu`, or `None` for an SMI, which isn't modeled, and for a SIPI, which is open. GIF 0
/// holds INITs, NMIs, and maskable interrupts pending (Table 15-10). With GIF 1, in a guest, the
/// INTR, NMI, and INIT intercepts turn them into #VMEXITs, after which they stay pending (Tables
/// 15-12 and 15-13); otherwise the processor takes them, but takes an INIT as #SX while R_INIT is
/// set (Table 15-12), which a guest's VMCB may intercept as it does any exception (`Delivered`).
pub open spec fn ipi_effect(cpu: SvmCpuState, mode: DeliveryMode, vector: u64) -> Option<
    SvmIpiEffect,
> {
    match mode {
        DeliveryMode::Smi | DeliveryMode::StartUp => None,
        _ => match cpu {
            SvmCpuState::Host { gif, r_init } => if !gif {
                Some(SvmIpiEffect::Pending)
            } else {
                match mode {
                    DeliveryMode::Fixed => Some(SvmIpiEffect::Delivered(vector)),
                    DeliveryMode::Nmi => Some(SvmIpiEffect::Delivered(2)),
                    _ => if r_init {
                        Some(SvmIpiEffect::Delivered(30))
                    } else {
                        Some(SvmIpiEffect::Init)
                    },
                }
            },
            SvmCpuState::Guest { intr, nmi, init, r_init } => match mode {
                DeliveryMode::Fixed => if intr {
                    Some(SvmIpiEffect::ExitOrPending(VMEXIT_INTR))
                } else {
                    Some(SvmIpiEffect::Delivered(vector))
                },
                DeliveryMode::Nmi => if nmi {
                    Some(SvmIpiEffect::ExitOrPending(VMEXIT_NMI))
                } else {
                    Some(SvmIpiEffect::Delivered(2))
                },
                _ => if init {
                    Some(SvmIpiEffect::Exit(VMEXIT_INIT))
                } else if r_init {
                    Some(SvmIpiEffect::Delivered(30))
                } else {
                    Some(SvmIpiEffect::Init)
                },
            },
        },
    }
}

/// Whether x2APIC ICR value `icr` sets none of the bits that a WRMSR to it checks on an AMD
/// processor, 31:20, 17:16, and 13:12, which are MBZ: a WRMSR that sets one raises #GP(0)
/// (§16.11.3, §16.13, Figure 16-34, whose table prints the low half's 31:20 as "55:20", as in the
/// 64-bit xAPIC layout). Unlike the SDM (`apic::icr_reserved_clear`), the APM makes bit 12,
/// xAPIC's delivery status, MBZ in x2APIC mode.
pub open spec fn icr_reserved_clear(icr: u64) -> bool {
    icr & (mask(31, 20) | mask(17, 16) | mask(13, 12)) == 0
}

} // verus!
