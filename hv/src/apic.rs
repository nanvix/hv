// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's x2APIC driver (SDM Vol. 3A §13.12). hv switches each CPU's local APIC to x2APIC mode and
//! sends its IPIs through the x2APIC ICR, whose values `hv_smp::x2apic` composes. hv runs with
//! interrupts disabled, so it takes only NMIs, and the root gets the local APIC's other functions.

use hv_boot::apic::{NoX2apic, check_x2apic};
use hv_intrinsics::{cpu, msr};
use hv_smp::x2apic::{
    APIC_BASE_ENABLE, APIC_BASE_EXTD, APIC_BASE_MSR, ICR_MSR, Icr, SVR_ENABLE, SVR_MSR,
};

/// The spurious-interrupt vector, which hv never takes: it runs with interrupts disabled.
const SPURIOUS_VECTOR: u64 = 0xff;

/// The logical destination register (LDR), which x2APIC mode makes read-only (SDM Vol. 3A Table
/// 13-6).
const LDR_MSR: u32 = 0x80d;

/// The x2APIC registers that `reset` uses (SDM Vol. 3A Table 13-6).
const VERSION_MSR: u32 = 0x803;
pub const TPR_MSR: u32 = 0x808;
const EOI_MSR: u32 = 0x80b;
const ISR_MSR: u32 = 0x810;
const ESR_MSR: u32 = 0x828;
const LVT_CMCI_MSR: u32 = 0x82f;
const LVT_TIMER_MSR: u32 = 0x832;
const LVT_THERMAL_MSR: u32 = 0x833;
const LVT_PMI_MSR: u32 = 0x834;
const LVT_LINT0_MSR: u32 = 0x835;
const LVT_LINT1_MSR: u32 = 0x836;
const LVT_ERROR_MSR: u32 = 0x837;
const TIMER_INITIAL_COUNT_MSR: u32 = 0x838;
const TIMER_DIVIDE_MSR: u32 = 0x83e;

/// An LVT entry's mask bit.
const LVT_MASKED: u64 = 1 << 16;

/// The words of the in-service register, 32 vectors each.
const ISR_WORDS: u32 = 8;

/// Switches this CPU's local APIC to x2APIC mode and enables it. Fails, changing nothing, if the
/// processor has no x2APIC (hv-boot's verified `check_x2apic`).
pub fn enable() -> Result<(), NoX2apic> {
    check_x2apic(cpu::cpuid(1, 0).ecx)?;
    // SAFETY: IA32_APIC_BASE exists on every processor with a local APIC, and reading it has no
    // side effect.
    let base = unsafe { msr::read(APIC_BASE_MSR) };
    if base & APIC_BASE_EXTD == 0 {
        // x2APIC mode is entered from xAPIC mode (SDM Vol. 3A §13.12.5), so the APIC is enabled
        // first.
        let xapic = base | APIC_BASE_ENABLE;
        // SAFETY: the processor supports x2APIC mode, and both writes keep the APIC's base
        // address. hv doesn't use the xAPIC's memory-mapped registers, and the APIC base holds
        // none of hv's running state (`msr::write`).
        unsafe {
            msr::write(APIC_BASE_MSR, xapic);
            msr::write(APIC_BASE_MSR, xapic | APIC_BASE_EXTD);
        }
    }
    // SAFETY: in x2APIC mode the spurious-interrupt vector register is an MSR, and enabling the
    // APIC only lets it accept and send IPIs; it holds none of hv's running state.
    unsafe { msr::write(SVR_MSR, SVR_ENABLE | SPURIOUS_VECTOR) };
    Ok(())
}

/// This CPU's logical x2APIC ID, as its LDR reads, once `enable` put its local APIC in x2APIC mode,
/// or None if the read faults, as it may under a host whose x2APIC lacks the register.
pub fn ldr() -> Option<u64> {
    // SAFETY: in x2APIC mode the LDR is a read-only MSR, and reading it has no side effect; every
    // caller runs on hv's IDT, whose #GP handler resumes after a read that faults.
    unsafe { msr::try_read(LDR_MSR) }
}

/// Sends the IPI that `icr` describes. What it does to its targets is the caller's concern. Every
/// store before the call reaches memory before the IPI is sent, so the target sees what the IPI
/// announces.
pub fn send(icr: Icr) {
    msr::fence();
    // SAFETY: in x2APIC mode, writing the ICR only sends the IPI, which `enable` let this APIC do;
    // the ICR holds none of hv's running state.
    unsafe { msr::write(ICR_MSR, icr.0) };
}

/// Resets this CPU's local APIC as INIT does, for an INIT that hv applies to the root vCPU here,
/// except for what software can't reset (SDM Vol. 3A §13.4.7, §13.12.5.1). It masks every LVT
/// entry, stops the timer, empties the in-service register with EOIs, clears TPR and the error
/// status, and disables the APIC (SVR FFH). The x2APIC ID and mode stay, as on hardware, and so
/// do the IRR and TMR, which software can't clear: an interrupt that the APIC accepted already
/// waits until the root enables the APIC again. hv itself only sends IPIs and takes NMIs, which a
/// disabled APIC still does.
pub fn reset() {
    // SAFETY: in x2APIC mode the version register is a read-only MSR.
    let max_lvt = (unsafe { msr::read(VERSION_MSR) } >> 16) & 0xff;
    // The LVT entries that the version register's last-entry index says exist, as Linux's
    // clear_local_APIC checks them: the thermal entry from 5 on, the CMCI one from 6.
    let lvts = [
        (LVT_TIMER_MSR, 0),
        (LVT_LINT0_MSR, 0),
        (LVT_LINT1_MSR, 0),
        (LVT_ERROR_MSR, 3),
        (LVT_PMI_MSR, 4),
        (LVT_THERMAL_MSR, 5),
        (LVT_CMCI_MSR, 6),
    ];
    // SAFETY: in x2APIC mode these registers are MSRs, and none holds any of hv's running state.
    // The APIC is enabled while the EOIs empty the ISR, and hv, which runs with interrupts
    // disabled, takes none of the interrupts that this lets the APIC accept. Masking the LVT
    // entries and stopping the timer only stop interrupts, and TPR, the error status, and SVR get
    // their values after INIT.
    unsafe {
        msr::write(SVR_MSR, SVR_ENABLE | SPURIOUS_VECTOR);
        for (lvt, since) in lvts {
            if max_lvt >= since {
                msr::write(lvt, LVT_MASKED);
            }
        }
        msr::write(TIMER_INITIAL_COUNT_MSR, 0);
        msr::write(TIMER_DIVIDE_MSR, 0);
        msr::write(TPR_MSR, 0);
        // Each EOI clears the highest vector in service, so there are at most 256.
        for _ in 0..256 {
            if (0..ISR_WORDS).all(|word| msr::read(ISR_MSR + word) == 0) {
                break;
            }
            msr::write(EOI_MSR, 0);
        }
        // A write latches the errors since the last one, so the second clears the status.
        msr::write(ESR_MSR, 0);
        msr::write(ESR_MSR, 0);
        msr::write(SVR_MSR, SPURIOUS_VECTOR);
    }
}
