// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! WRMSR to the MSRs whose writes hv checks on the root's behalf: IA32_APIC_BASE, with the
//! x2APIC lock, and IA32_XSS (SDM Vol. 3A §13.4.4 and §13.12.5, Vol. 1 §13.3, and Vol. 4
//! Table 2-2). Each predicate says when such a WRMSR raises a general-protection exception
//! instead of writing the MSR.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

pub spec const IA32_APIC_BASE: u32 = 0x1b;

/// IA32_XAPIC_DISABLE_STATUS, which IA32_ARCH_CAPABILITIES (10AH) bit 21 enumerates. Its bit 0,
/// LEGACY_XAPIC_DISABLED, locks the local APIC in x2APIC mode.
pub spec const IA32_XAPIC_DISABLE_STATUS: u32 = 0xbd;

pub spec const IA32_XSS: u32 = 0xda0;

/// The mode of a local APIC, which IA32_APIC_BASE.EN (bit 11) and EXTD (bit 10) select
/// (§13.12.5).
pub enum ApicMode {
    /// EN = 0 and EXTD = 0.
    Disabled,
    /// EN = 1 and EXTD = 0.
    XApic,
    /// EN = 1 and EXTD = 1.
    X2Apic,
    /// EN = 0 and EXTD = 1, which no write can select.
    Invalid,
}

/// The mode that IA32_APIC_BASE value `v` selects.
pub open spec fn apic_mode(v: u64) -> ApicMode {
    if bit(v, 11) {
        if bit(v, 10) {
            ApicMode::X2Apic
        } else {
            ApicMode::XApic
        }
    } else if bit(v, 10) {
        ApicMode::Invalid
    } else {
        ApicMode::Disabled
    }
}

/// Whether IA32_APIC_BASE value `v` sets a reserved bit: bits 7:0, bit 9, and bits
/// 63:MAXPHYADDR. Bit 8 is the BSP flag, and bits (MAXPHYADDR-1):12 hold the base address of
/// the xAPIC's registers (§13.4.4).
pub open spec fn apic_base_reserved(maxphyaddr: u64, v: u64) -> bool {
    v & (mask(7, 0) | mask(9, 9) | mask(63, maxphyaddr)) != 0
}

/// Whether WRMSR of `new` to IA32_APIC_BASE, which holds `old`, raises #GP (§13.4.4,
/// §13.12.5): for a reserved bit; for EXTD = 1 on a processor without x2APIC support
/// (`x2apic`, CPUID.01H:ECX\[21\]); for the invalid mode; for a change from x2APIC mode to xAPIC
/// mode or from the disabled state to x2APIC mode, which the mode transitions don't allow; and,
/// with the x2APIC locked (`locked`, LEGACY_XAPIC_DISABLED), for any write that leaves x2APIC
/// mode.
pub open spec fn apic_base_write_faults(
    x2apic: bool,
    locked: bool,
    maxphyaddr: u64,
    old: u64,
    new: u64,
) -> bool {
    let from = apic_mode(old);
    let to = apic_mode(new);
    ||| apic_base_reserved(maxphyaddr, new)
    ||| !x2apic && bit(new, 10)
    ||| to is Invalid
    ||| from is X2Apic && to is XApic
    ||| from is Disabled && to is X2Apic
    ||| locked && from is X2Apic && !(to is X2Apic)
}

/// Whether WRMSR of `new` to IA32_XSS raises #GP: the MSR exists only with XSAVES support
/// (`xsaves`, CPUID.(EAX=0DH,ECX=1):EAX\[3\]; Vol. 4 Table 2-2), so without it every write
/// faults; with it, a write faults when it sets a bit that the processor doesn't support as an
/// IA32_XSS state component, which CPUID.(EAX=0DH,ECX=1):EDX:ECX enumerates in `supported`
/// (Vol. 1 §13.3).
pub open spec fn xss_write_faults(xsaves: bool, supported: u64, new: u64) -> bool {
    !xsaves || new & !supported != 0
}

} // verus!
