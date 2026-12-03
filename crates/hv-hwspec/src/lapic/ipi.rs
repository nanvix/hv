// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! IPIs in either mode (SDM Vol. 3A §13.5.3, §13.6.1, §13.6.2, §13.12.9, §13.12.10, and Table
//! 13-3): the delivery modes, with lowest priority, which only xAPIC mode has; which local APICs
//! an IPI addresses in xAPIC mode, x2APIC mode's being `apic::ipi_addresses`; which of the
//! addressed APICs receive it; the errors that sending it records; and what receiving it does to
//! an APIC's registers. `apic::ipi_effect` says what an accepted IPI does to the processor.
//!
//! The system's local APICs are a sequence of `access::Apic`s, in the sender's mode, and an IPI's
//! sender and receivers are indexes into it. The platform arbitrates among the addressed APICs
//! for a lowest-priority IPI, so the model lets any one of them receive it.

use vstd::prelude::*;

#[cfg(verus_only)]
use crate::apic::{icr_logical, icr_shorthand, icr_vector, ipi_addresses};
#[cfg(verus_only)]
use crate::bits::*;
#[cfg(verus_only)]
use crate::lapic::access::{Apic, SEND_ILLEGAL_VECTOR};
#[cfg(verus_only)]
use crate::lapic::receive_fixed;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// The delivery mode of an IPI (ICR bits 10:8, Figure 13-12).
pub enum Delivery {
    Fixed,
    /// Lowest priority: one of the addressed APICs receives the interrupt (§13.6.2.4).
    LowestPriority,
    Smi,
    Nmi,
    Init,
    StartUp,
}

/// The delivery mode that ICR value `icr` names in x2APIC mode (if `x2apic`) or in xAPIC mode,
/// or `None` for a reserved value: 011b and 111b, and 001b in x2APIC mode, which doesn't have
/// lowest-priority delivery (`apic::icr_delivery_mode`).
pub open spec fn delivery(icr: u64, x2apic: bool) -> Option<Delivery> {
    match bits(icr, 10, 8) {
        0 => Some(Delivery::Fixed),
        1 => if x2apic {
            None
        } else {
            Some(Delivery::LowestPriority)
        },
        2 => Some(Delivery::Smi),
        4 => Some(Delivery::Nmi),
        5 => Some(Delivery::Init),
        6 => Some(Delivery::StartUp),
        _ => None,
    }
}

/// The destination of an xAPIC-mode IPI, ICR bits 63:56: an xAPIC ID in physical mode, and a
/// message destination address (MDA) in logical mode (§13.6.1).
pub open spec fn xapic_destination(icr: u64) -> u64 {
    bits(icr, 63, 56)
}

/// Whether an xAPIC-mode IPI with ICR value `icr` and no shorthand may address `target`,
/// `addressed` saying whether it does (§13.6.2.1, §13.6.2.2):
/// - Physical mode: the destination is the target's xAPIC ID, or FFH, which addresses every APIC.
/// - Logical mode, with the target's logical ID, LDR bits 31:24, and its DFR's model: the flat
///   model (1111b) takes an MDA that shares a set bit with the logical ID, and the cluster model
///   (0000b) one whose bits 7:4 equal the logical ID's, the cluster, and whose bits 3:0 share a
///   set bit with the logical ID's. An MDA of FFH broadcasts: it addresses every APIC whose
///   logical ID isn't 0, and may address one whose logical ID is 0, where the flat model's rule
///   and the broadcast disagree. The SDM doesn't define the DFR's other models, so an APIC with
///   one may or may not be addressed.
pub open spec fn xapic_addresses(icr: u64, target: Apic, addressed: bool) -> bool {
    let mda = xapic_destination(icr);
    let id = (target.ldr >> 24u32) as u64;
    let model = target.dfr >> 28u32;
    if !icr_logical(icr) {
        addressed == (mda == 0xff || mda == target.xapic_id as u64)
    } else if mda == 0xff {
        id != 0 ==> addressed
    } else if model == 0xf {
        addressed == (mda & id != 0)
    } else if model == 0 {
        addressed == (mda >> 4u64 == id >> 4u64 && mda & id & 0xf != 0)
    } else {
        true
    }
}

/// Whether the IPI that APIC `s` of `apics` sends with ICR value `icr`, in x2APIC mode (if
/// `x2apic`) or in xAPIC mode, may address APIC `t`, `addressed` saying whether it does. x2APIC
/// mode addresses as `apic::ipi_addresses` says. In xAPIC mode, a shorthand (ICR bits 19:18)
/// overrides the destination: self, all including self, or all excluding self, which may come
/// back to the sender with lowest-priority delivery (§13.6.2.3, Table 13-3).
pub open spec fn addresses(
    apics: Seq<Apic>,
    s: int,
    icr: u64,
    x2apic: bool,
    t: int,
    addressed: bool,
) -> bool {
    if x2apic {
        addressed == ipi_addresses(apics[s].x2apic_id, icr, apics[t].x2apic_id)
    } else {
        match icr_shorthand(icr) {
            0 => xapic_addresses(icr, apics[t], addressed),
            1 => addressed == (t == s),
            2 => addressed,
            _ => if delivery(icr, false) == Some(Delivery::LowestPriority) {
                t != s ==> addressed
            } else {
                addressed == (t != s)
            },
        }
    }
}

/// ESR bit 4, "redirectable IPI" (§13.5.3).
pub spec const REDIRECTABLE_IPI: u32 = 0x10;

/// Whether, in xAPIC mode, ICR value `icr` is a combination that Table 13-3 marks invalid, a self
/// or all-including-self shorthand with any delivery mode but fixed, or a lowest-priority
/// broadcast, to destination FFH, which software must not configure (§13.6.2.1, §13.6.2.2.2).
pub open spec fn xapic_invalid(icr: u64) -> bool {
    let shorthand = icr_shorthand(icr);
    let mode = delivery(icr, false);
    ||| (shorthand == 1 || shorthand == 2) && mode != Some(Delivery::Fixed)
    ||| shorthand == 0 && mode == Some(Delivery::LowestPriority) && xapic_destination(icr) == 0xff
}

/// Whether sending the IPI with ICR value `icr` may change the sender's errors from `pre` to
/// `post`, `sent` saying whether the IPI goes out (§13.5.3, §13.6.2): the ability to send
/// lowest-priority IPIs is model-specific, and a sender without it records only a
/// redirectable-IPI error and sends nothing; otherwise a fixed or lowest-priority IPI with an
/// illegal vector, 0 to 15, records a send-illegal-vector error.
pub open spec fn send_allows(pre: u32, icr: u64, x2apic: bool, sent: bool, post: u32) -> bool {
    let checked = if icr_vector(icr) < 16 {
        pre | SEND_ILLEGAL_VECTOR
    } else {
        pre
    };
    match delivery(icr, x2apic) {
        Some(Delivery::Fixed) => sent && post == checked,
        Some(Delivery::LowestPriority) => (sent && post == checked) || (!sent && post == (pre
            | REDIRECTABLE_IPI)),
        _ => sent && post == pre,
    }
}

/// Whether the APICs that `received` flags may receive the IPI with ICR value `icr`, of those
/// that `addressed` flags, one flag per APIC, `sent` saying whether it went out (§13.6.2.4,
/// Table 13-3): none if it didn't; for lowest priority, one of the addressed APICs, if any; for
/// the combinations that `xapic_invalid` gives, any of them; and otherwise every one.
pub open spec fn receivers(
    icr: u64,
    x2apic: bool,
    sent: bool,
    addressed: Seq<bool>,
    received: Seq<bool>,
) -> bool {
    &&& received.len() == addressed.len()
    &&& forall|t: int| 0 <= t < received.len() && #[trigger] received[t] ==> sent && addressed[t]
    &&& sent && !(!x2apic && xapic_invalid(icr)) ==> if delivery(icr, x2apic) == Some(
        Delivery::LowestPriority,
    ) {
        (exists|t: int| 0 <= t < addressed.len() && #[trigger] addressed[t]) ==> exists|t: int|
            0 <= t < received.len() && #[trigger] received[t] && forall|u: int|
                0 <= u < received.len() && #[trigger] received[u] ==> u == t
    } else {
        received == addressed
    }
}

/// Whether an APIC may go from `pre` to `post` as it receives the IPI with ICR value `icr`. A
/// fixed or lowest-priority IPI is an edge-triggered fixed interrupt with the ICR's vector, as
/// `lapic::receive_fixed` takes it, whatever the trigger-mode flag: the Pentium 4 and later
/// processors send level-triggered IPIs as edge-triggered (Table 13-3). The other delivery
/// modes bypass the APIC's registers (§13.8.4), and `apic::ipi_effect` says what they do. The
/// SDM doesn't say what a reserved delivery mode does; the model takes it to change no register.
pub open spec fn receive_allows(pre: Apic, post: Apic, icr: u64, x2apic: bool) -> bool {
    match delivery(icr, x2apic) {
        Some(Delivery::Fixed) | Some(Delivery::LowestPriority) => {
            &&& receive_fixed(pre.ints, post.ints, icr_vector(icr) as u8, false)
            &&& post == Apic { ints: post.ints, ..pre }
        },
        _ => post == pre,
    }
}

} // verus!
