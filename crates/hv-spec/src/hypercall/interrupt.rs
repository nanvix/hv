// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The interrupts that a VMM asserts at an APIC destination in a stage B partition, as TLFS
//! `HvCallAssertVirtualInterrupt` takes them (docs/abi.md, "Stage B: hv's APIC for children"):
//! which of the partition's VPs receive one, exactly, and what each of them takes.
//! - A destination names a VP as an IPI's names a local APIC in the mode of the VP's vLAPIC
//!   (hv-hwspec's `lapic::ipi::addresses`), with the vLAPIC's choices where that model leaves
//!   room. A pulse of a LINT pin names the VPs whose APIC ID is the destination.
//! - Every VP that the destination names receives a fixed interrupt, an NMI, or a pulse, but a
//!   lowest-priority interrupt goes to one of them, as hv-hwspec's `lapic::ipi::receivers` allows:
//!   the lowest-index one whose vLAPIC is software-enabled, or else the lowest-index one.
//! - A receiver takes a fixed or lowest-priority interrupt into its IRR as it takes
//!   `AssertInterrupt`'s (`env::fixed_receipt`), an NMI as its pending NMI, and a pulse as the
//!   pin's LVT entry delivers it (hv-hwspec's `lapic::local::lint_allows`), a fixed LINT1 entry's
//!   vector always edge-triggered.
//! - The call's output names the halted receivers that took the interrupt, for `hvdrv` to wake. A
//!   VP that waits for a SIPI isn't one of them, since nothing that the call delivers starts it.
//!
//! `scan` gives the finalized call's per-VP observations and relates them to this single-state rule.
use vstd::prelude::*;

use hv_hwspec::apic::ipi_addresses;
use hv_hwspec::bits::bit;
use hv_hwspec::lapic::access::{Apic, LVT_MASK, lvt_index};
use hv_hwspec::lapic::local::{Pin, Signal, lint_allows, lint_delivery, pin_lvt};

use crate::abi::apic::{
    APIC_LDR, apic_id, apic_of, dfr, enabled, mode, software_enabled, value_or, x2apic,
};
use crate::env::{fixed_receipt, received};
use crate::exit::{INIT_SIGNAL, NMI_VECTOR};
use crate::hypercall::InterruptKind;
use crate::prim::*;
use crate::state::*;

pub mod proofs;
pub mod scan;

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

/// A LINT pulse names the full APIC ID in any mode; other requests address the APIC bus.
pub open spec fn names(x: Vp, kind: InterruptKind, dest: u64, logical: bool) -> bool {
    if kind is Lint {
        apic_id(x.regs) as u64 == dest
    } else {
        addressed(x, dest, logical)
    }
}

/// The VPs of partition `part`, by index, that the VMM's interrupt names in this state.
pub open spec fn named(part: Partition, kind: InterruptKind, dest: u64, logical: bool) -> Set<
    VpIndex,
> {
    part.vps.dom().filter(|i: VpIndex| names(part.vps[i], kind, dest, logical))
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

/// Whether the call takes the VMM's interrupt `kind`, logical if `logical`, with `vector`
/// (docs/abi.md, "Stage B"): a fixed or lowest-priority interrupt's vector is from 16 to 255, and a
/// pulse's destination is physical. An NMI or a pulse ignores its vector.
pub open spec fn input_valid(kind: InterruptKind, logical: bool, vector: nat) -> bool {
    match kind {
        InterruptKind::Fixed | InterruptKind::LowestPriority => 16 <= vector <= 255,
        InterruptKind::Nmi => true,
        InterruptKind::Lint { .. } => !logical,
    }
}

/// Whether VP `x` may take a pulse at `pin` as the VMM's event with `vector`, with `receipt`
/// (`env::received`), as the pin's LVT entry delivers it (hv-hwspec's `lapic::local::lint_allows`),
/// with the vLAPIC's choice where that model leaves room:
/// - a fixed entry's vector goes in as `AssertInterrupt`'s does (`env::fixed_receipt`): into the
///   IRR, or, below 16, as an error, which may raise the error interrupt. It's level-triggered if
///   the entry's trigger mode says so, but at LINT1, which doesn't support level-sensitive
///   interrupts, always edge-triggered;
/// - an NMI pends, and an INIT latches (`env::latch`), as an IPI's does;
/// - a masked entry, a reserved delivery mode, an SMI, which children don't have, and an external
///   interrupt, which the VMM's PIC supplies through the interrupt window, deliver nothing.
///
/// With the vLAPIC globally disabled, no LVT entry plays a part: LINT0 is the VP's INTR input,
/// for the PIC, and LINT1 its NMI input. It's opaque, as `env::fixed_receipt` is.
#[verifier::opaque]
pub open spec fn lint_receipt(x: Vp, pin: Pin, vector: nat, receipt: Receipt) -> bool {
    let a = apic_of(x);
    let entry = a.lvt[lvt_index(pin_lvt(pin))];
    let fixed = enabled(x.regs) && entry & LVT_MASK == 0 && lint_delivery(entry) is Fixed;
    let level = pin is Lint0 && bit(entry as u64, 15);
    exists|mid: Apic, signal: Option<Signal>|
        #![trigger lint_allows(a, mode(x.regs), pin, mid, signal)]
        lint_allows(a, mode(x.regs), pin, mid, signal) && match signal {
            Some(Signal::Nmi) => vector == NMI_VECTOR && receipt is Pend,
            Some(Signal::Init) => vector == INIT_SIGNAL && receipt is Pend,
            Some(_) => receipt is Dropped,
            None => if fixed {
                vector == (entry & 0xff) as nat && fixed_receipt(
                    x,
                    (entry & 0xff) as u8,
                    level,
                    receipt,
                )
            } else {
                receipt is Dropped
            },
        }
}

/// Whether VP `x` may take the VMM's interrupt `kind` with `vector`, level-triggered if `level`, as
/// an event with `took`'s vector, with `took`'s receipt (`env::received`): a fixed or
/// lowest-priority interrupt as it takes `AssertInterrupt`'s (`env::fixed_receipt`), an NMI as its
/// pending NMI, and a pulse as `lint_receipt` says. An NMI or a pulse ignores `vector` and `level`.
pub open spec fn takes(
    x: Vp,
    kind: InterruptKind,
    vector: nat,
    level: bool,
    took: (nat, Receipt),
) -> bool {
    match kind {
        InterruptKind::Fixed | InterruptKind::LowestPriority => took.0 == vector && fixed_receipt(
            x,
            vector as u8,
            level,
            took.1,
        ),
        InterruptKind::Nmi => took == (NMI_VECTOR, Receipt::Pend),
        InterruptKind::Lint { pin } => lint_receipt(x, pin, took.0, took.1),
    }
}

/// Whether `took` is what the VMM's interrupt `kind` to destination `dest`, logical if `logical`,
/// with `vector`, level-triggered if `level`, gives partition `part`'s VPs: what each receiver
/// takes (`takes`), by index, and nothing for the others (`receivers`). It's opaque, since the
/// call's output would otherwise bring every VP's receipt into every proof that unfolds the calls'
/// outputs.
#[verifier::opaque]
pub open spec fn results(
    part: Partition,
    kind: InterruptKind,
    vector: nat,
    level: bool,
    logical: bool,
    dest: u64,
    took: Map<VpIndex, (nat, Receipt)>,
) -> bool {
    &&& took.dom() == receivers(part, kind, dest, logical)
    &&& forall|i: VpIndex| #[trigger]
        took.contains_key(i) ==> takes(part.vps[i], kind, vector, level, took[i])
}

/// Partition `part`, partition `p`, once each of its VPs that `took` names takes the VMM's event
/// with the vector and the receipt that `took` gives it (`env::received`). It's opaque, since it
/// rewrites every VP of the partition, which the calls' effect would otherwise bring into every
/// proof that unfolds it.
#[verifier::opaque]
pub open spec fn delivered(
    part: Partition,
    p: PartitionId,
    took: Map<VpIndex, (nat, Receipt)>,
) -> Partition {
    Partition {
        vps: Map::new(
            part.vps.dom(),
            |i: VpIndex|
                if took.contains_key(i) {
                    received(
                        part.vps[i],
                        VpRef { partition: p, index: i },
                        Event { source: IrqSource::Vmm, vector: took[i].0 },
                        took[i].1,
                    )
                } else {
                    part.vps[i]
                },
        ),
        ..part
    }
}

/// The wake set of the VMM's interrupt whose receivers took what `took` says, in partition `part`:
/// the receivers that are halted and didn't drop it, for `hvdrv` to wake, so that their next
/// dispatch takes what they got: an event that may run them, or a pulse's INIT, which sends them
/// to wait for a SIPI (docs/abi.md, "Stage B"). A VP that already waits for a SIPI isn't one:
/// nothing that the call delivers starts it, so its next dispatch would return `halted` at once.
pub open spec fn woken(part: Partition, took: Map<VpIndex, (nat, Receipt)>) -> Set<VpIndex> {
    took.dom().filter(
        |i: VpIndex|
            part.vps.contains_key(i) && part.vps[i].activity is Halted && !(took[i].1 is Dropped),
    )
}

} // verus!
