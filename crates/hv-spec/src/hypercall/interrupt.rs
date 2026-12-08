// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interrupts that a VMM asserts at an APIC destination in a stage B partition, as TLFS
//! `HvCallAssertVirtualInterrupt` takes them (docs/abi.md, "Stage B: hv's APIC for children"):
//! which of the partition's VPs receive one, exactly.
//! - A destination names a VP as an IPI's names a local APIC in the mode of the VP's vLAPIC
//!   (hv-hwspec's `lapic::ipi::addresses`), with the vLAPIC's choices where that model leaves
//!   room. A pulse of a LINT pin names the VPs whose APIC ID is the destination.
//! - Every VP that the destination names receives a fixed interrupt, an NMI, or a pulse, but a
//!   lowest-priority interrupt goes to one of them, as hv-hwspec's `lapic::ipi::receivers` allows:
//!   the lowest-index one whose vLAPIC is software-enabled, or else the lowest-index one.
use vstd::prelude::*;

use hv_hwspec::apic::ipi_addresses;

use crate::abi::apic::{APIC_LDR, apic_id, dfr, enabled, software_enabled, value_or, x2apic};
use crate::hypercall::InterruptKind;
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// Whether destination `dest` fits the destination field of x2APIC mode (if `x2apic`), 32 bits,
/// or of xAPIC mode, 8 bits.
pub open spec fn fits(dest: u64, x2apic: bool) -> bool {
    if x2apic {
        dest < 0x1_0000_0000
    } else {
        dest < 0x100
    }
}

/// The ICR value of an IPI without a shorthand to destination `dest`, logical if `logical`, in
/// x2APIC mode (if `x2apic`) or in xAPIC mode: the destination in bits 63:32 or 63:56, and the
/// destination mode in bit 11.
pub open spec fn icr(dest: u64, logical: bool, x2apic: bool) -> u64 {
    let field = if x2apic {
        dest << 32u64
    } else {
        dest << 56u64
    };
    if logical {
        field | 0x800
    } else {
        field
    }
}

/// Whether destination `dest`, logical if `logical`, names VP `x`: as an IPI's destination names a
/// local APIC in the mode of the VP's vLAPIC (hv-hwspec's `apic::ipi_addresses` and
/// `lapic::ipi::xapic_addresses`), with the vLAPIC's choices where xAPIC mode's model leaves room
/// (docs/architecture/vlapic.md, "Choices where the SDM leaves room"): a logical destination of FFH
/// names every VP, even one whose logical ID is 0, and a DFR model other than flat and cluster
/// none. A destination wider than the mode's field (`fits`) names no VP, and none names a globally
/// disabled vLAPIC, which takes no interrupt messages. It's opaque, since it reads the VP's
/// registers bit by bit.
#[verifier::opaque]
pub open spec fn addressed(x: Vp, dest: u64, logical: bool) -> bool {
    let id = apic_id(x.regs);
    if x2apic(x.regs) {
        fits(dest, true) && ipi_addresses(id, icr(dest, logical, true), id)
    } else if enabled(x.regs) {
        let ldr = ((value_or(x.regs, APIC_LDR, 0) as u32) >> 24u32) as u64;
        let model = dfr(x.regs) >> 28u32;
        &&& fits(dest, false)
        &&& if !logical {
            dest == 0xff || dest == id as u8 as u64
        } else if dest == 0xff {
            true
        } else if model == 0xf {
            dest & ldr != 0
        } else if model == 0 {
            dest >> 4u64 == ldr >> 4u64 && dest & ldr & 0xf != 0
        } else {
            false
        }
    } else {
        false
    }
}

/// The VPs of partition `part`, by index, that the VMM's interrupt `kind` to destination `dest`,
/// logical if `logical`, names (`addressed`). A pulse of a LINT pin names those whose APIC ID is
/// `dest` instead, whatever their vLAPICs' modes, since the pins work without the APIC.
pub open spec fn named(part: Partition, kind: InterruptKind, dest: u64, logical: bool) -> Set<
    VpIndex,
> {
    part.vps.dom().filter(
        |i: VpIndex|
            if kind is Lint {
                apic_id(part.vps[i].regs) as u64 == dest
            } else {
                addressed(part.vps[i], dest, logical)
            },
    )
}

/// The lowest index in `s`, if it holds any (`proofs::lemma_least`).
#[verifier::opaque]
pub open spec fn least(s: Set<VpIndex>) -> Option<VpIndex> {
    if exists|i: VpIndex| s.contains(i) {
        Some(choose|i: VpIndex| s.contains(i) && forall|j: VpIndex| s.contains(j) ==> i <= j)
    } else {
        None
    }
}

/// The VP of partition `part` that receives a lowest-priority interrupt whose destination names
/// the VPs `named`, if any: the lowest-index one whose vLAPIC is software-enabled, or else the
/// lowest-index one, as the vLAPIC picks a lowest-priority IPI's receiver. It reads no priority.
pub open spec fn lowest(part: Partition, named: Set<VpIndex>) -> Option<VpIndex> {
    match least(named.filter(|i: VpIndex| software_enabled(part.vps[i].regs))) {
        Some(i) => Some(i),
        None => least(named),
    }
}

/// The VPs of partition `part`, by index, that receive the VMM's interrupt `kind` to destination
/// `dest`, logical if `logical`: each one that it names (`named`), but for a lowest-priority
/// interrupt the one that `lowest` picks. It's opaque, since it reads every VP's vLAPIC.
#[verifier::opaque]
pub open spec fn receivers(part: Partition, kind: InterruptKind, dest: u64, logical: bool) -> Set<
    VpIndex,
> {
    let named = named(part, kind, dest, logical);
    if kind is LowestPriority {
        match lowest(part, named) {
            Some(i) => set![i],
            None => Set::empty(),
        }
    } else {
        named
    }
}

} // verus!
