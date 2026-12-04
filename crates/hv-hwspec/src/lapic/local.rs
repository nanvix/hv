// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The local interrupts that the LVT's LINT0, LINT1, and error entries deliver (SDM Vol. 3A
//! §13.4.3, §13.5.1 to §13.5.3, §13.8.4, and Figure 13-8): an interrupt signaled at the LINT0 or
//! LINT1 pin, and the error interrupt that the APIC raises when it detects an error. The timer's
//! interrupts belong to `timer`, and the performance-monitoring, thermal-sensor, and CMCI
//! interrupts are left out.
//!
//! A local interrupt leaves the LVT as it is: the model leaves out the entries' delivery-status
//! and remote IRR flags, which the APIC sets, as `access` lets them read any value.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::lapic::access::{Apic, LVT_MASK, lvt_index};
#[cfg(verus_only)]
use crate::lapic::receive_fixed;
#[cfg(verus_only)]
use crate::lapic::regs::Lvt;
#[cfg(verus_only)]
use crate::msr::ApicMode;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// A local interrupt pin.
pub enum Pin {
    Lint0,
    Lint1,
}

/// What a local interrupt delivers to the processor core directly, bypassing the IRR and ISR
/// (§13.8.4).
pub enum Signal {
    Smi,
    Nmi,
    Init,
    /// An external interrupt: the processor responds as if an externally connected
    /// 8259A-compatible interrupt controller raised it, and that controller supplies the vector.
    ExtInt,
}

/// The delivery mode of a LINT0 or LINT1 entry, bits 10:8 (Figure 13-8).
pub enum LintDelivery {
    /// The entry's vector, as a fixed interrupt.
    Fixed,
    /// A signal to the processor core.
    Signal(Signal),
    /// 001b, 011b, and 110b, which are reserved.
    Reserved,
}

/// The LVT entry of pin `pin`.
pub open spec fn pin_lvt(pin: Pin) -> Lvt {
    match pin {
        Pin::Lint0 => Lvt::Lint0,
        Pin::Lint1 => Lvt::Lint1,
    }
}

/// The delivery mode that LINT0 or LINT1 entry `entry` names.
pub open spec fn lint_delivery(entry: u32) -> LintDelivery {
    match bits(entry as u64, 10, 8) {
        0 => LintDelivery::Fixed,
        2 => LintDelivery::Signal(Signal::Smi),
        4 => LintDelivery::Signal(Signal::Nmi),
        5 => LintDelivery::Signal(Signal::Init),
        7 => LintDelivery::Signal(Signal::ExtInt),
        _ => LintDelivery::Reserved,
    }
}

/// Whether an interrupt signaled at `pin` may take the APIC, in mode `mode`, from `pre` to `post`
/// and deliver `signal` to the processor core (§13.4.3, §13.5.1):
/// - With the APIC globally disabled, the processor is functionally equivalent to one without an
///   on-chip APIC, whose LINT0 and LINT1 pins are its INTR and NMI inputs: LINT0 delivers an
///   external interrupt and LINT1 an NMI, and the registers stay.
/// - Otherwise, a masked entry inhibits the interrupt, which delivers nothing. Every entry of a
///   software-disabled APIC is masked (`access`).
/// - A fixed entry delivers its vector as a fixed interrupt (`lapic::receive_fixed`),
///   level-triggered if its trigger mode, bit 15, is 1, as on a platform with an I/O APIC. LINT1
///   doesn't support level-sensitive interrupts, so a fixed LINT1 entry with bit 15 set may
///   deliver it either way.
/// - The SMI, NMI, INIT, and ExtINT delivery modes deliver that signal, and the registers stay.
/// - The SDM doesn't say what a reserved delivery mode does; the model takes it to deliver
///   nothing.
pub open spec fn lint_allows(
    pre: Apic,
    mode: ApicMode,
    pin: Pin,
    post: Apic,
    signal: Option<Signal>,
) -> bool {
    let entry = pre.lvt[lvt_index(pin_lvt(pin))];
    if !(mode is XApic || mode is X2Apic) {
        post == pre && signal == Some(
            match pin {
                Pin::Lint0 => Signal::ExtInt,
                Pin::Lint1 => Signal::Nmi,
            },
        )
    } else if entry & LVT_MASK != 0 {
        post == pre && signal is None
    } else {
        match lint_delivery(entry) {
            LintDelivery::Fixed => {
                let vector = (entry & 0xff) as u8;
                let level = bit(entry as u64, 15);
                &&& signal is None
                &&& post == Apic { ints: post.ints, ..pre }
                &&& {
                    ||| receive_fixed(pre.ints, post.ints, vector, level)
                    ||| pin is Lint1 && level && receive_fixed(pre.ints, post.ints, vector, false)
                }
            },
            LintDelivery::Signal(s) => post == pre && signal == Some(s),
            LintDelivery::Reserved => post == pre && signal is None,
        }
    }
}

/// Whether the APIC may go from `mid` to `post` once an operation has taken it to `mid` from
/// registers that held `before`, the errors detected since the last ESR write (§13.5.3): if
/// `before` is 0 and `mid` holds an error, the operation detected the first error since the last
/// ESR write, and the APIC raises its error interrupt. That delivers the LVT error entry's vector
/// as an edge-triggered fixed interrupt (`lapic::receive_fixed`), unless the entry is masked,
/// which doesn't stop the APIC from recording errors. An ESR write rearms this mechanism as it
/// clears the errors (`access`), so until then, later errors raise none.
pub open spec fn error_allows(before: u32, mid: Apic, post: Apic) -> bool {
    let entry = mid.lvt[lvt_index(Lvt::Error)];
    if before == 0 && mid.ints.errors != 0 && entry & LVT_MASK == 0 {
        &&& receive_fixed(mid.ints, post.ints, (entry & 0xff) as u8, false)
        &&& post == Apic { ints: post.ints, ..mid }
    } else {
        post == mid
    }
}

} // verus!
