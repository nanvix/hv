// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's x2APIC driver (SDM Vol. 3A §11.12). hv switches each CPU's local APIC to x2APIC mode and
//! sends its IPIs through the x2APIC ICR, whose values `hv_smp::x2apic` composes. hv runs with
//! interrupts disabled, so it takes only NMIs, and the root gets the local APIC's other functions.

use hv_intrinsics::{cpu, msr};
use hv_smp::x2apic::{
    APIC_BASE_ENABLE, APIC_BASE_EXTD, APIC_BASE_MSR, ICR_MSR, Icr, SVR_ENABLE, SVR_MSR,
};

/// CPUID.01H:ECX\[21\]: the processor supports x2APIC mode.
const CPUID_X2APIC: u32 = 1 << 21;

/// The spurious-interrupt vector, which hv never takes: it runs with interrupts disabled.
const SPURIOUS_VECTOR: u64 = 0xff;

/// Switches this CPU's local APIC to x2APIC mode and enables it. Returns `false`, changing
/// nothing, if the processor has no x2APIC.
pub fn enable() -> bool {
    if cpu::cpuid(1, 0).ecx & CPUID_X2APIC == 0 {
        return false;
    }
    // SAFETY: IA32_APIC_BASE exists on every processor with a local APIC, and reading it has no
    // side effect.
    let base = unsafe { msr::read(APIC_BASE_MSR) };
    if base & APIC_BASE_EXTD == 0 {
        // x2APIC mode is entered from xAPIC mode (SDM Vol. 3A §11.12.5), so the APIC is enabled
        // first.
        let xapic = base | APIC_BASE_ENABLE;
        // SAFETY: the processor supports x2APIC mode, and both writes keep the APIC's base
        // address. hv doesn't use the xAPIC's memory-mapped registers.
        unsafe {
            msr::write(APIC_BASE_MSR, xapic);
            msr::write(APIC_BASE_MSR, xapic | APIC_BASE_EXTD);
        }
    }
    // SAFETY: in x2APIC mode the spurious-interrupt vector register is an MSR, and enabling the
    // APIC only lets it accept and send IPIs.
    unsafe { msr::write(SVR_MSR, SVR_ENABLE | SPURIOUS_VECTOR) };
    true
}

/// Sends the IPI that `icr` describes. What it does to its targets is the caller's concern. Every
/// store before the call reaches memory before the IPI is sent, so the target sees what the IPI
/// announces.
pub fn send(icr: Icr) {
    msr::fence();
    // SAFETY: in x2APIC mode, writing the ICR only sends the IPI, which `enable` let this APIC do.
    unsafe { msr::write(ICR_MSR, icr.0) };
}
