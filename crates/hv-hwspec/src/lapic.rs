// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! How a local APIC handles fixed interrupts (SDM Vol. 3A §13.5.2, §13.5.3, §13.8, and §13.9):
//! the 256-bit interrupt request (IRR), in-service (ISR), and trigger-mode (TMR) registers, the
//! task and processor priorities, which pending interrupt the APIC dispatches to the processor
//! core, and what an EOI does. Interrupts with the NMI, SMI, INIT, ExtINT, and start-up delivery
//! modes bypass these registers (§13.8.4; `apic::ipi_effect`).
//!
//! Left out: the spurious vector that the APIC delivers when software raises the task priority
//! above an interrupt that it was about to dispatch (§13.9), and the P6 family's two-slot queues
//! (§13.8.2).

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;

pub mod access;
pub mod ipi;
pub mod local;
pub mod mode;
#[cfg(verus_keep_ghost)]
pub mod proofs;
pub mod regs;
pub mod timer;

verus! {

/// The state of a local APIC that its fixed interrupts involve.
pub struct Lapic {
    /// The IRR: for each vector, 0 to 255, whether the APIC holds an interrupt with it that it
    /// accepted but hasn't dispatched (Figure 13-20).
    pub irr: Seq<bool>,
    /// The ISR: for each vector, whether the APIC dispatched an interrupt with it that no EOI has
    /// ended yet.
    pub isr: Seq<bool>,
    /// The TMR: for each vector, whether the last interrupt that the APIC accepted with it was
    /// level-triggered.
    pub tmr: Seq<bool>,
    /// The task-priority register (TPR), bits 7:0 (Figure 13-18); its other bits are reserved.
    pub tpr: u8,
    /// The spurious-interrupt vector register (SVR, Figure 13-23): bits 7:0 hold the spurious
    /// vector, bit 8 is the APIC software enable, and bit 12 suppresses EOI broadcasts.
    pub svr: u32,
    /// The errors that the APIC detected since software last wrote the error status register
    /// (ESR), in the ESR's format (Figure 13-9).
    pub errors: u32,
}

/// Whether the APIC's vector registers hold one flag per vector.
pub open spec fn lapic_wf(l: Lapic) -> bool {
    &&& l.irr.len() == 256
    &&& l.isr.len() == 256
    &&& l.tmr.len() == 256
}

/// The interrupt-priority class of vector `v`: its bits 7:4. Within a class, a higher vector has
/// a higher priority (§13.8.3).
pub open spec fn class(v: u8) -> u8 {
    v >> 4u8
}

/// The highest vector below `n` whose flag in `s` is set.
pub open spec fn highest_below(s: Seq<bool>, n: nat) -> Option<u8>
    decreases n,
{
    if n == 0 {
        None
    } else if s[n - 1] {
        Some((n - 1) as u8)
    } else {
        highest_below(s, (n - 1) as nat)
    }
}

/// The highest vector whose flag in `s`, one flag per vector, is set: of the interrupts in a
/// vector register, the one with the highest priority (§13.8.3).
pub open spec fn highest(s: Seq<bool>) -> Option<u8> {
    highest_below(s, 256)
}

/// ISRV: the highest vector in service, or 0 if none is (§13.8.3.1).
pub open spec fn isrv(l: Lapic) -> u8 {
    match highest(l.isr) {
        Some(v) => v,
        None => 0,
    }
}

/// The processor-priority class, bits 7:4 of the processor-priority register (PPR): the higher
/// of the task-priority class and ISRV's class (§13.8.3.1).
pub open spec fn ppr_class(l: Lapic) -> u8 {
    if class(l.tpr) >= class(isrv(l)) {
        class(l.tpr)
    } else {
        class(isrv(l))
    }
}

/// Whether the PPR may read `ppr`: its class is `ppr_class`, and its sub-class, bits 3:0, is
/// the TPR's sub-class when the task-priority class is the higher one, 0 when ISRV's class is,
/// and either, depending on the model, when they're equal (§13.8.3.1). Only the class decides
/// which interrupts the APIC dispatches.
pub open spec fn ppr_allows(l: Lapic, ppr: u8) -> bool {
    &&& class(ppr) == ppr_class(l)
    &&& if class(l.tpr) > class(isrv(l)) {
        ppr & 0xf == l.tpr & 0xf
    } else if class(l.tpr) < class(isrv(l)) {
        ppr & 0xf == 0
    } else {
        ppr & 0xf == l.tpr & 0xf || ppr & 0xf == 0
    }
}

/// Whether the APIC is software-enabled: SVR bit 8 (§13.4.3).
pub open spec fn software_enabled(l: Lapic) -> bool {
    bit(l.svr as u64, 8)
}

/// ESR bit 6, "receive illegal vector" (§13.5.3).
pub spec const RECEIVE_ILLEGAL_VECTOR: u32 = 0x40;

/// Whether the APIC may go from `pre` to `post` as it receives a fixed interrupt with `vector`,
/// level-triggered if `level` holds and edge-triggered otherwise (§13.5.2, §13.5.3, §13.8.4):
/// - Vectors 0 to 15 are illegal: the APIC records a receive-illegal-vector error and sets no
///   IRR bit.
/// - Otherwise the APIC sets the vector's IRR bit, and its TMR bit for a level-triggered
///   interrupt or clears it for an edge-triggered one.
/// A software-disabled APIC (SVR bit 8 clear) responds normally to INIT, NMI, SMI, and SIPI
/// messages (§13.4.7.2); the SDM doesn't say whether it accepts a fixed interrupt, so it may
/// accept it or drop it.
pub open spec fn receive_fixed(pre: Lapic, post: Lapic, vector: u8, level: bool) -> bool {
    let accepted = Lapic {
        irr: pre.irr.update(vector as int, true),
        tmr: pre.tmr.update(vector as int, level),
        ..pre
    };
    if vector < 16 {
        post == Lapic { errors: pre.errors | RECEIVE_ILLEGAL_VECTOR, ..pre }
    } else if software_enabled(pre) {
        post == accepted
    } else {
        post == accepted || post == pre
    }
}

/// The interrupt that the APIC dispatches to the processor core next, once the core can take
/// one: the highest vector in the IRR, if its class is higher than the processor-priority class.
/// A lower vector's class is no higher, so nothing else qualifies (§13.8.3.1, §13.8.4).
pub open spec fn pending(l: Lapic) -> Option<u8> {
    match highest(l.irr) {
        Some(v) => if class(v) > ppr_class(l) {
            Some(v)
        } else {
            None
        },
        None => None,
    }
}

/// The APIC's state after it dispatches vector `v` to the processor core: the vector moves from
/// the IRR to the ISR (§13.8.4). A software-disabled APIC holds the interrupts in its IRR and
/// ISR (§13.4.7.2) and may still dispatch them.
pub open spec fn dispatch(l: Lapic, v: u8) -> Lapic {
    Lapic { irr: l.irr.update(v as int, false), isr: l.isr.update(v as int, true), ..l }
}

/// The APIC's state after an EOI, and the vector of the EOI message that it broadcasts to the
/// I/O APICs, if any (§13.8.5): the EOI ends the interrupt in service with the highest priority,
/// clearing its ISR bit, and if the TMR says that it was level-triggered, the APIC broadcasts an
/// EOI message for its vector unless SVR bit 12 suppresses EOI broadcasts. With no interrupt in
/// service, an EOI changes nothing.
pub open spec fn eoi(l: Lapic) -> (Lapic, Option<u8>) {
    match highest(l.isr) {
        Some(v) => (
            Lapic { isr: l.isr.update(v as int, false), ..l },
            if l.tmr[v as int] && !bit(l.svr as u64, 12) {
                Some(v)
            } else {
                None
            },
        ),
        None => (l, None),
    }
}

/// The TPR after a MOV to CR8 of `value` in 64-bit mode: TPR bits 7:4 take CR8 bits 3:0, and
/// TPR bits 3:0 become 0 (§13.8.6.1). A MOV that sets one of CR8 bits 63:4, which are reserved,
/// raises #GP instead (§13.8.6).
pub open spec fn tpr_from_cr8(value: u64) -> u8 {
    ((value & 0xf) << 4u64) as u8
}

/// What a MOV from CR8 reads: TPR bits 7:4, zero-extended (§13.8.6.1).
pub open spec fn cr8_from_tpr(tpr: u8) -> u64 {
    (tpr >> 4u8) as u64
}

} // verus!
