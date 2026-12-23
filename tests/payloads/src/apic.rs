// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The local APIC, in x2APIC mode. hv switches the root's local APICs to x2APIC mode before it
//! starts the root (docs/PLAN.md section 4.3); natively, the payload does it itself. A child's
//! vmm_level case uses xAPIC mode too ([`Mode`]).

use core::arch::asm;

use crate::catch::{self, Exception};
use crate::x86;

const IA32_APIC_BASE: u32 = 0x1b;
const X2APIC_ID: u32 = 0x802;
const X2APIC_EOI: u32 = 0x80b;
const X2APIC_SVR: u32 = 0x80f;
const X2APIC_ICR: u32 = 0x830;
const X2APIC_LVT_LINT0: u32 = 0x835;
/// The APIC's page in xAPIC mode, at its power-up address, which the boot page tables map.
const PAGE: u64 = 0xfee0_0000;
/// Registers by their offsets in the page: the EOI, the SVR, and the TMR and the IRR, which have a
/// bit for each vector, 32 to a register. An x2APIC MSR is 800H plus the offset over 16.
const EOI_OFFSET: u32 = 0xb0;
const SVR_OFFSET: u32 = 0xf0;
const TMR_OFFSET: u32 = 0x180;
const IRR_OFFSET: u32 = 0x200;
/// CPUID.1:ECX: the x2APIC exists.
const X2APIC: u32 = 1 << 21;
/// IA32_APIC_BASE's global enable and x2APIC mode.
const EN: u64 = 1 << 11;
const EXTD: u64 = 1 << 10;
/// The SVR: software-enabled, with the spurious vector 0xFF.
const SVR: u64 = 1 << 8 | 0xff;
/// An LVT entry's mask.
const LVT_MASKED: u64 = 1 << 16;
/// The ICR's NMI delivery mode.
pub const NMI: u32 = 0b100 << 8;
/// The ICR's logical destination mode, and its shorthands: self, all including self, and all
/// excluding self.
pub const LOGICAL: u32 = 1 << 11;
pub const SELF: u32 = 0b01 << 18;
pub const ALL: u32 = 0b10 << 18;
pub const OTHERS: u32 = 0b11 << 18;

/// Puts this CPU's local APIC in x2APIC mode, and enables it.
pub fn init() -> Result<(), &'static str> {
    if x86::cpuid(1, 0).ecx & X2APIC == 0 {
        return Err("the processor has no x2APIC");
    }
    let base = catch::rdmsr(IA32_APIC_BASE).map_err(|_| "IA32_APIC_BASE can't be read")?;
    if base & EXTD == 0 {
        // SAFETY: a disabled APIC enters x2APIC mode through xAPIC mode. Neither changes anything
        // the payload uses: it reaches the APIC through MSRs only.
        let xapic = unsafe { catch::wrmsr(IA32_APIC_BASE, base | EN) };
        // SAFETY: as above.
        let x2apic = unsafe { catch::wrmsr(IA32_APIC_BASE, base | EN | EXTD) };
        xapic
            .and(x2apic)
            .map_err(|_| "the APIC refused x2APIC mode")?;
    }
    // SAFETY: the APIC delivers no interrupt while interrupts are off, and its spurious vector
    // has a handler.
    unsafe { catch::wrmsr(X2APIC_SVR, SVR) }.map_err(|_| "the APIC refused to be enabled")
}

/// A mode of the local APIC, which says how the payload reaches its registers.
#[derive(Clone, Copy)]
pub enum Mode {
    /// Through the APIC's page.
    Xapic,
    /// Through MSRs.
    X2apic,
}

impl Mode {
    /// Whether an interrupt on `vector` is pending, and so not in service yet: its IRR bit.
    pub fn pending(self, vector: u64) -> bool {
        self.bit(IRR_OFFSET, vector as u32)
    }

    /// Whether the last interrupt on `vector` was level-triggered: its TMR bit.
    pub fn level(self, vector: u64) -> bool {
        self.bit(TMR_OFFSET, vector as u32)
    }

    /// Signals the end of the interrupt that this CPU is handling.
    pub fn eoi(self) {
        match self {
            // SAFETY: an EOI only retires the interrupt in service.
            Self::Xapic => unsafe { page(EOI_OFFSET).write_volatile(0) },
            Self::X2apic => eoi(),
        }
    }

    /// The bit of `vector` in the registers that start at `offset`.
    fn bit(self, offset: u32, vector: u32) -> bool {
        let offset = offset + vector / 32 * 16;
        let value = match self {
            // SAFETY: the page is mapped, and reading these registers has no side effects.
            Self::Xapic => unsafe { page(offset).read_volatile() },
            Self::X2apic => catch::rdmsr(0x800 + offset / 16).map_or(0, |value| value as u32),
        };
        value & 1 << (vector % 32) != 0
    }
}

/// The register at `offset` in the APIC's page.
fn page(offset: u32) -> *mut u32 {
    (PAGE + u64::from(offset)) as *mut u32
}

/// Takes this CPU's local APIC from x2APIC mode to xAPIC mode, and enables it. Only disabling the
/// APIC ends x2APIC mode, which resets its registers and so masks LINT0. [`init`] undoes this.
pub fn leave_x2apic() -> Result<(), Exception> {
    let base = catch::rdmsr(IA32_APIC_BASE)? & !(EN | EXTD);
    for base in [base, base | EN] {
        // SAFETY: interrupts are off, and the payload uses the APIC again only once it's enabled.
        unsafe { catch::wrmsr(IA32_APIC_BASE, base) }?;
    }
    // SAFETY: the page is mapped, and the spurious vector has a handler.
    unsafe { page(SVR_OFFSET).write_volatile(SVR as u32) };
    Ok(())
}

/// This CPU's x2APIC ID.
pub fn id() -> u32 {
    catch::rdmsr(X2APIC_ID).map_or(u32::MAX, |id| id as u32)
}

/// The logical x2APIC ID of the CPU with the x2APIC ID `id` (SDM Vol. 3A, section 13.12.10.2):
/// its cluster, `id[19:4]`, and its bit in the cluster, `1 << id[3:0]`.
pub fn logical(id: u32) -> u32 {
    (id >> 4) << 16 | 1 << (id & 0xf)
}

/// Signals the end of the interrupt that this CPU is handling.
pub fn eoi() {
    // SAFETY: an EOI only retires the interrupt in service.
    let _ = unsafe { catch::wrmsr(X2APIC_EOI, 0) };
}

/// Masks LINT0, where the firmware may leave the 8259's interrupts.
pub fn mask_lint0() -> Result<(), Exception> {
    let lvt = catch::rdmsr(X2APIC_LVT_LINT0)?;
    // SAFETY: masking an interrupt source only keeps its interrupts away.
    unsafe { catch::wrmsr(X2APIC_LVT_LINT0, lvt | LVT_MASKED) }
}

/// Sends an IPI to the x2APIC `destination`: `command` is the ICR's low half (vector, delivery
/// mode, level, trigger mode, and shorthand).
///
/// # Safety
///
/// The IPI must not break the payload's memory safety, as INIT and SIPI can.
pub unsafe fn send(destination: u32, command: u32) -> Result<(), Exception> {
    let icr = u64::from(destination) << 32 | u64::from(command);
    // A WRMSR to an x2APIC register doesn't wait for the stores before it, so the IPI could
    // arrive before them without the fences (SDM Vol. 3A, section 13.12.3).
    // SAFETY: the fences only order memory accesses.
    unsafe { asm!("mfence", "lfence", options(nostack, preserves_flags)) };
    // SAFETY: the caller guarantees the IPI is harmless.
    unsafe { catch::wrmsr(X2APIC_ICR, icr) }
}
