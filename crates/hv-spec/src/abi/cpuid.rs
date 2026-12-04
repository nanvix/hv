// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The CPUID bits that follow a VP's registers, which hv sets as the CPU does once it has the
//! VP's results for a leaf (docs/abi.md, Policy; `exit::cpuid_dynamic`): CPUID.01H:ECX.OSXSAVE
//! follows CR4.OSXSAVE, CPUID.(07H,0):ECX.OSPKE follows CR4.PKE, and leaf 0Dh's EBX is the size
//! of the XSAVE area for the components that XCR0 enables (subleaf 0, the standard format) and
//! that XCR0 and IA32_XSS enable (subleaf 1, the compacted format, if the VP's results report
//! XSAVEC or XSAVES), in the CPU's XSAVE layout.
use vstd::prelude::*;

use hv_abi_verus::register::register_name;

use super::xsave::{area_size, standard_size};
use super::{field, reg, reg_value};
use crate::prim::*;

verus! {

/// CPUID.01H:ECX.OSXSAVE, bit 27.
pub spec const OSXSAVE: u64 = 1u64 << 27;

/// CPUID.(07H,0):ECX.OSPKE, bit 4.
pub spec const OSPKE: u64 = 1u64 << 4;

/// CR4.OSXSAVE's bit.
pub spec const CR4_OSXSAVE: nat = 18;

/// CR4.PKE's bit.
pub spec const CR4_PKE: nat = 22;

/// CPUID.(0Dh,1):EAX.XSAVEC's bit: XSAVEC, which writes the compacted format.
pub spec const XSAVEC: nat = 1;

/// CPUID.(0Dh,1):EAX.XSAVES' bit: XSAVES, which writes the compacted format with the supervisor
/// components.
pub spec const XSAVES: nat = 3;

/// CPUID.(0Dh,1):EAX, `eax`, reports an instruction that writes the compacted format, so that
/// EBX reports its area's size. A CPU with neither reports no such size, and hv leaves EBX as it
/// is: the CPU's own for the root, and the VMM's for a child, as KVM does.
pub open spec fn compacts(eax: nat) -> bool {
    field(eax, XSAVEC, 2) == 1 || field(eax, XSAVES, 2) == 1
}

/// `value`, a CPUID register's, with the bits of `mask` set if `on`, and clear otherwise.
pub open spec fn with_bits(value: nat, mask: u64, on: bool) -> nat {
    if on {
        (value as u64 | mask) as nat
    } else {
        (value as u64 & !mask) as nat
    }
}

/// Bit `bit` of register `id` is set in `regs`.
pub open spec fn reg_bit(regs: Regs, id: RegId, bit: nat) -> bool {
    field(reg_value(regs, id) as nat, bit, 2) == 1
}

/// The XSAVE components that register `id`, XCR0 or IA32_XSS, enables in `regs`.
pub open spec fn components(regs: Regs, id: RegId) -> u64 {
    reg_value(regs, id) as u64
}

/// `base`, CPUID's results for `leaf` and `subleaf`, with the bits that follow registers `regs`
/// (`exit::cpuid_dynamic`). The other leaves keep `base`.
pub open spec fn dynamic(base: (nat, nat, nat, nat), regs: Regs, leaf: nat, subleaf: nat) -> (
    nat,
    nat,
    nat,
    nat,
) {
    let cr4 = reg(register_name::CR4);
    let xcr0 = components(regs, reg(register_name::XFEM));
    let xss = components(regs, reg(register_name::XSS));
    if leaf == 1 {
        (base.0, base.1, with_bits(base.2, OSXSAVE, reg_bit(regs, cr4, CR4_OSXSAVE)), base.3)
    } else if leaf == 7 && subleaf == 0 {
        (base.0, base.1, with_bits(base.2, OSPKE, reg_bit(regs, cr4, CR4_PKE)), base.3)
    } else if leaf == 0xd && subleaf == 0 {
        (base.0, standard_size(xcr0), base.2, base.3)
    } else if leaf == 0xd && subleaf == 1 && compacts(base.0) {
        (base.0, area_size(xcr0 | xss), base.2, base.3)
    } else {
        base
    }
}

} // verus!
