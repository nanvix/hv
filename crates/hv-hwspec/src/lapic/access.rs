// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the local APIC's registers read, and what writes to them do, in either mode (SDM Vol.
//! 3A §13.4.6, §13.4.7.2, §13.4.8, §13.5.1, §13.5.3, §13.6.2.2, §13.8, §13.9, §13.12.10.2,
//! §13.12.11; Tables 13-1 and 13-6), for the accesses that `regs` lets through. In xAPIC mode,
//! writes to read-only registers and to reserved bits are ignored.
//!
//! The timer registers belong to the timer model: a write to one is an effect for it to handle.
//! A write to the ICR, or to the ICR's low half in xAPIC mode, sends the IPI that the ICR
//! describes, which `apic` and the destination models deliver. The error interrupt that a
//! recorded error raises through the LVT error entry belongs to the model of local interrupts.

use vstd::prelude::*;

use crate::lapic::Lapic;
use crate::lapic::regs::Reg;

#[cfg(verus_only)]
use crate::apic::logical_id;
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::lapic::regs::*;
#[cfg(verus_only)]
use crate::lapic::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A local APIC's registers, as software reads and writes them, but the timer's.
pub struct Apic {
    /// The x2APIC ID, which the ID register reads in x2APIC mode (§13.12.5.1).
    pub x2apic_id: u32,
    /// The xAPIC ID, which bits 31:24 of the ID register hold in xAPIC mode (§13.4.6).
    pub xapic_id: u8,
    /// The version register, which the hardware fixes (§13.4.8).
    pub version: u32,
    /// The fixed-interrupt state: IRR, ISR, TMR, TPR, SVR, and the errors detected since the last
    /// ESR write.
    pub ints: Lapic,
    /// The ESR, as its last write updated it (§13.5.3).
    pub esr: u32,
    /// The LDR in xAPIC mode; x2APIC mode derives it from the x2APIC ID (§13.12.10.2).
    pub ldr: u32,
    /// The DFR's model field, bits 31:28 (xAPIC mode, Figure 13-14).
    pub dfr: u32,
    pub icr: u64,
    /// The LVT entries, one per `Lvt` variant, in its order.
    pub lvt: Seq<u32>,
}

/// What a register write does besides changing the registers.
pub enum Effect {
    None,
    /// An EOI message for this vector, broadcast to the I/O APICs (§13.8.5).
    EoiBroadcast(u8),
    /// The IPI that this ICR value describes, sent (§13.6.1, §13.12.9).
    Ipi(u64),
    /// A write of this value to a timer register, for the timer model.
    Timer(Reg, u32),
}

/// The index of LVT entry `e` in `Apic::lvt`.
pub open spec fn lvt_index(e: Lvt) -> int {
    match e {
        Lvt::Cmci => 0,
        Lvt::Timer => 1,
        Lvt::Thermal => 2,
        Lvt::Perf => 3,
        Lvt::Lint0 => 4,
        Lvt::Lint1 => 5,
        Lvt::Error => 6,
    }
}

/// ESR bit 5, "send illegal vector" (§13.5.3).
pub spec const SEND_ILLEGAL_VECTOR: u32 = 0x20;

/// The LVT mask bit (bit 16, Figure 13-8).
pub spec const LVT_MASK: u32 = 0x1_0000;

/// Whether `value`, a 32-bit register read, holds `s`'s flags for vectors 32k to 32k + 31: the
/// ISR, TMR, or IRR word `k` (Table 13-1).
pub open spec fn vector_word(s: Seq<bool>, k: u8, value: u64) -> bool {
    &&& value >> 32u64 == 0
    &&& forall|j: u64| j < 32 ==> #[trigger] bit(value, j) == s[32 * k + j]
}

/// Whether reading `r` in x2APIC mode (if `x2apic`) or in xAPIC mode may return `value`:
/// - The ID register, the x2APIC ID or the xAPIC ID in bits 31:24; the LDR, the logical x2APIC
///   ID that the x2APIC ID gives or the xAPIC LDR; the DFR, its model with bits 27:0 all ones.
/// - The PPR, a value that `lapic::ppr_allows`.
/// - An LVT entry, as last written, but its read-only status bits, which the APIC sets.
/// - The ICR: in x2APIC mode, any value, since software shouldn't assume that it reads the value
///   last written (§13.12.9); in xAPIC mode, the low half as last written but its delivery
///   status (bit 12, read-only), and the high half as last written.
/// - A timer register, any value: the timer model says which.
/// - The write-only EOI register in xAPIC mode, any value, since the SDM doesn't say what it
///   reads. In x2APIC mode, RDMSR of a write-only register raises #GP (`regs::rdmsr_faults`).
pub open spec fn read_allows(a: Apic, r: Reg, x2apic: bool, value: u64) -> bool {
    match r {
        Reg::Id => value == if x2apic {
            a.x2apic_id as u64
        } else {
            (a.xapic_id as u64) << 24u64
        },
        Reg::Version => value == a.version as u64,
        Reg::Tpr => value == a.ints.tpr as u64,
        Reg::Ppr => value < 0x100 && ppr_allows(a.ints, value as u8),
        Reg::Ldr => value == if x2apic {
            logical_id(a.x2apic_id)
        } else {
            a.ldr as u64
        },
        Reg::Dfr => value == (a.dfr | 0x0fff_ffff) as u64,
        Reg::Svr => value == a.ints.svr as u64,
        Reg::Isr(k) => vector_word(a.ints.isr, k, value),
        Reg::Tmr(k) => vector_word(a.ints.tmr, k, value),
        Reg::Irr(k) => vector_word(a.ints.irr, k, value),
        Reg::Esr => value == a.esr as u64,
        Reg::Lvt(e) => value & !lvt_status_bits(e) == a.lvt[lvt_index(e)] as u64 & !lvt_status_bits(
            e,
        ) && value >> 32u64 == 0,
        Reg::Icr => !x2apic ==> value & !mask(12, 12) == a.icr & mask(31, 0) & !mask(12, 12),
        Reg::IcrHigh => value == a.icr >> 32u64,
        Reg::InitialCount | Reg::CurrentCount | Reg::Dcr | Reg::Eoi | Reg::SelfIpi => true,
    }
}

/// The LVT after the APIC is software-disabled: every entry masked (§13.4.7.2).
pub open spec fn masked_lvt(lvt: Seq<u32>) -> Seq<u32> {
    Seq::new(lvt.len(), |i: int| lvt[i] | LVT_MASK)
}

/// Whether writing `value` to `r` in x2APIC mode (if `x2apic`) or in xAPIC mode may take the
/// APIC from `pre` to `post` with effect `e`, for a write that doesn't fault (`regs`):
/// - TPR: bits 7:0. EOI: `lapic::eoi`, with its broadcast. ESR: latches the errors detected
///   since the last ESR write and clears them (§13.5.3).
/// - SVR: its writable bits; clearing the APIC software enable masks every LVT entry
///   (§13.4.7.2).
/// - An LVT entry: its writable bits, keeping its status bits; while the APIC is
///   software-disabled, its mask stays set (§13.4.7.2).
/// - xAPIC mode only: the LDR (bits 31:24), the DFR's model (bits 31:28), and the ICR's halves;
///   whether a write to the ID register changes the xAPIC ID is model-specific (§13.4.6).
/// - The ICR in x2APIC mode, or its low half in xAPIC mode: sends the IPI that the ICR describes.
/// - SELF IPI: a self-targeted, edge-triggered fixed interrupt with vector bits 7:0, accepted
///   into the IRR as `lapic::receive_fixed` says; an illegal vector also records a
///   send-illegal-vector error (§13.5.3, §13.12.11).
/// - A timer register: no change here; the timer model takes the write, of its bits that aren't
///   reserved.
/// - A read-only register in xAPIC mode: ignored.
pub open spec fn write_allows(
    pre: Apic,
    post: Apic,
    r: Reg,
    x2apic: bool,
    value: u64,
    e: Effect,
) -> bool {
    let v = (value & mask(31, 0)) as u32;
    let kept = (v as u64 & !reserved_bits(r, pre.version)) as u32;
    match r {
        Reg::Tpr => post == Apic { ints: Lapic { tpr: (v & 0xff) as u8, ..pre.ints }, ..pre }
            && e is None,
        Reg::Eoi => post == Apic { ints: eoi(pre.ints).0, ..pre } && e == match eoi(pre.ints).1 {
            Some(vector) => Effect::EoiBroadcast(vector),
            None => Effect::None,
        },
        Reg::Esr => post == Apic {
            esr: pre.ints.errors,
            ints: Lapic { errors: 0, ..pre.ints },
            ..pre
        } && e is None,
        Reg::Svr => post == Apic {
            ints: Lapic { svr: kept, ..pre.ints },
            lvt: if bit(kept as u64, 8) {
                pre.lvt
            } else {
                masked_lvt(pre.lvt)
            },
            ..pre
        } && e is None,
        Reg::Lvt(entry) => {
            let status = pre.lvt[lvt_index(entry)] as u64 & lvt_status_bits(entry);
            let written = ((v as u64 & lvt_writable_bits(entry)) | status) as u32;
            post == Apic {
                lvt: pre.lvt.update(
                    lvt_index(entry),
                    if software_enabled(pre.ints) {
                        written
                    } else {
                        written | LVT_MASK
                    },
                ),
                ..pre
            } && e is None
        },
        Reg::Id => !x2apic && e is None && (post == pre || post == Apic {
            xapic_id: (v >> 24u32) as u8,
            ..pre
        }),
        Reg::Ldr => !x2apic && post == Apic { ldr: v & 0xff00_0000, ..pre } && e is None,
        Reg::Dfr => !x2apic && post == Apic { dfr: v & 0xf000_0000, ..pre } && e is None,
        Reg::Icr => {
            let icr = if x2apic {
                value
            } else {
                (pre.icr & mask(63, 32)) | (kept as u64 & !mask(12, 12))
            };
            post == Apic { icr, ..pre } && e == Effect::Ipi(icr)
        },
        Reg::IcrHigh => !x2apic && post == Apic {
            icr: (pre.icr & mask(31, 0)) | ((v & 0xff00_0000) as u64) << 32u64,
            ..pre
        } && e is None,
        Reg::SelfIpi => {
            let vector = (v & 0xff) as u8;
            let sent = if vector < 16 {
                Lapic { errors: pre.ints.errors | SEND_ILLEGAL_VECTOR, ..pre.ints }
            } else {
                pre.ints
            };
            x2apic && receive_fixed(sent, post.ints, vector, false) && post == Apic {
                ints: post.ints,
                ..pre
            } && e is None
        },
        Reg::InitialCount | Reg::Dcr => post == pre && e == Effect::Timer(r, kept),
        _ => !x2apic && post == pre && e is None,
    }
}

/// ESR bit 7, "illegal register address" (§13.5.3).
pub spec const ILLEGAL_REGISTER_ADDRESS: u32 = 0x80;

/// Whether an access to a reserved offset of the xAPIC page may take the APIC from `pre` to
/// `post`: a write is ignored and a read returns an unspecified value, and either may record an
/// illegal-register-address error, as the Intel Core, Pentium 4, and later processors do
/// (§13.5.3).
pub open spec fn reserved_access_allows(pre: Apic, post: Apic) -> bool {
    ||| post == pre
    ||| post == Apic {
        ints: Lapic { errors: pre.ints.errors | ILLEGAL_REGISTER_ADDRESS, ..pre.ints },
        ..pre
    }
}

} // verus!
