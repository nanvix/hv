// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The vLAPIC's IPI send path: the delivery mode of an ICR write's IPI, which of the partition's
//! VPs it addresses and which of them receive it, verified against hv-hwspec's model of IPIs in
//! either mode (`hv_hwspec::lapic::ipi`). The receivers are VPs of the sender's partition by
//! construction, so a child's IPIs stay within its partition (T5, hv-spec's `ipi` step).

use vstd::prelude::*;

use crate::registers::logical_id;
use crate::vectors::VectorSet;
// The ghost parameters hold hv-hwspec's states, which plain builds keep only as types.
use hv_hwspec::lapic::access::Apic;

#[cfg(verus_only)]
use crate::vectors::proofs::lemma_view_len;
#[cfg(verus_only)]
use hv_hwspec::lapic::ipi::{addresses, delivery, receivers};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use proofs::*;
#[cfg(verus_only)]
use spec::*;

verus! {

/// The delivery mode of an IPI. Its view is hv-hwspec's `lapic::ipi::Delivery`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Delivery {
    Fixed,
    LowestPriority,
    Smi,
    Nmi,
    Init,
    StartUp,
}

/// What the send path needs of a VP's vLAPIC to tell whether an IPI addresses it: its IDs, its
/// LDR and DFR, and whether it's software-enabled.
#[derive(Clone, Copy)]
pub struct Dest {
    pub x2apic_id: u32,
    pub xapic_id: u8,
    pub ldr: u32,
    pub dfr: u32,
    pub enabled: bool,
}

/// The delivery mode that ICR value `icr` names in x2APIC mode (if `x2apic`) or in xAPIC mode,
/// or `None` for a reserved one.
pub fn delivery_mode(icr: u64, x2apic: bool) -> (r: Option<Delivery>)
    ensures
        view_delivery(r) == delivery(icr, x2apic),
{
    proof {
        lemma_icr_fields(icr);
    }
    let mode = (icr >> 8u64) & 7;
    match mode {
        0 => Some(Delivery::Fixed),
        1 if !x2apic => Some(Delivery::LowestPriority),
        2 => Some(Delivery::Smi),
        4 => Some(Delivery::Nmi),
        5 => Some(Delivery::Init),
        6 => Some(Delivery::StartUp),
        _ => None,
    }
}

/// Match an explicit destination using the supplied APIC mode: the sender's for an IPI,
/// the receiver's for a VMM interrupt.
pub(crate) fn matches_explicit(
    target: &Dest,
    dest: u64,
    logical: bool,
    x2apic: bool,
    Ghost(a): Ghost<Apic>,
) -> (r: bool)
    requires
        dest_matches(*target, a),
    ensures
        r == explicit_match(a, dest, logical, x2apic),
{
    if x2apic {
        if dest > u32::MAX as u64 {
            return false;
        }
        let ldr = logical_id(target.x2apic_id) as u64;
        dest == 0xffff_ffff || (!logical && dest == target.x2apic_id as u64) || (logical && dest
            >> 16u64 == ldr >> 16u64 && dest & ldr & 0xffff != 0)
    } else {
        let id = (target.ldr >> 24u32) as u64;
        let model = target.dfr >> 28u32;
        if dest > 0xff {
            false
        } else if dest == 0xff {
            true
        } else if !logical {
            dest == target.xapic_id as u64
        } else if model == 0xf {
            dest & id != 0
        } else {
            model == 0 && dest >> 4u64 == id >> 4u64 && dest & id & 0xf != 0
        }
    }
}

/// Whether the IPI that VP `s`, `sender`, sends with ICR value `icr` in x2APIC mode (if
/// `x2apic`) or in xAPIC mode addresses VP `t`, `target`. Where the model leaves it open, a
/// logical MDA of FFH addresses every VP, a DFR model other than flat and cluster none, and a
/// lowest-priority IPI to all but the sender doesn't come back to it.
fn addresses_vp(
    sender: &Dest,
    s: usize,
    icr: u64,
    x2apic: bool,
    target: &Dest,
    t: usize,
    Ghost(apics): Ghost<Seq<Apic>>,
) -> (r: bool)
    requires
        s < apics.len(),
        t < apics.len(),
        dest_matches(*sender, apics[s as int]),
        dest_matches(*target, apics[t as int]),
    ensures
        addresses(apics, s as int, icr, x2apic, t as int, r),
{
    proof {
        lemma_icr_fields(icr);
    }
    let shorthand = (icr >> 18u64) & 3;
    let logical = icr & 0x800 != 0;
    if shorthand == 0 {
        let dest = if x2apic {
            icr >> 32u64
        } else {
            icr >> 56u64
        };
        matches_explicit(target, dest, logical, x2apic, Ghost(apics[t as int]))
    } else if x2apic {
        match shorthand {
            1 => target.x2apic_id == sender.x2apic_id,
            2 => true,
            _ => target.x2apic_id != sender.x2apic_id,
        }
    } else {
        match shorthand {
            1 => t == s,
            2 => true,
            _ => t != s,
        }
    }
}

/// hv's v0 receiver of a lowest-priority IPI: the lowest-index addressed VP that's
/// software-enabled, or else the lowest-index addressed VP.
fn lowest_priority(vps: &[Option<Dest>], addressed: &VectorSet) -> (r: Option<u8>)
    requires
        vps.len() <= 256,
        forall|u: int| 0 <= u < 256 && addressed@[u] ==> u < vps.len(),
    ensures
        r matches Some(t) ==> addressed@[t as int],
        r is None ==> forall|u: int| 0 <= u < 256 ==> !addressed@[u],
{
    let mut first: Option<u8> = None;
    let mut t: usize = 0;
    while t < vps.len()
        invariant
            t <= vps.len() <= 256,
            first matches Some(f) ==> addressed@[f as int],
            first is None ==> forall|u: int| 0 <= u < t ==> !addressed@[u],
        decreases vps.len() - t,
    {
        if addressed.contains(t as u8) {
            let entry = vps[t];
            if matches!(entry, Some(d) if d.enabled) {
                return Some(t as u8);
            }
            if first.is_none() {
                first = Some(t as u8);
            }
        }
        t += 1;
    }
    first
}

/// The VPs, by index, that the IPI that VP `s` sends with ICR value `icr` addresses among the
/// partition's VPs `vps`, where an index without a VP holds `None`, and those that receive it:
/// every addressed VP, but for a lowest-priority IPI, the VP that `lowest_priority` picks. The
/// model's `apics` are the VPs' vLAPICs, which `vps` describe.
pub fn resolve(
    vps: &[Option<Dest>],
    s: usize,
    icr: u64,
    x2apic: bool,
    Ghost(apics): Ghost<Seq<Apic>>,
) -> (r: (VectorSet, VectorSet))
    requires
        vps.len() <= 256,
        s < vps.len(),
        vps@[s as int] is Some,
        apics.len() == vps.len(),
        forall|t: int|
            #![trigger vps@[t]]
            0 <= t < vps.len() && vps@[t] is Some ==> dest_matches(vps@[t].unwrap(), apics[t]),
    ensures
        forall|t: int|
            #![trigger r.0@[t]]
            0 <= t < vps.len() && vps@[t] is Some ==> addresses(
                apics,
                s as int,
                icr,
                x2apic,
                t,
                r.0@[t],
            ),
        forall|t: int|
            #![trigger r.0@[t]]
            0 <= t < 256 && !(t < vps.len() && vps@[t] is Some) ==> !r.0@[t],
        receivers(icr, x2apic, true, r.0@, r.1@),
{
    let sender = vps[s].unwrap();
    let mut addressed = VectorSet::empty();
    let mut t: usize = 0;
    while t < vps.len()
        invariant
            t <= vps.len() <= 256,
            s < vps.len(),
            vps@[s as int] == Some(sender),
            apics.len() == vps.len(),
            addressed@.len() == 256,
            forall|u: int|
                #![trigger vps@[u]]
                0 <= u < vps.len() && vps@[u] is Some ==> dest_matches(vps@[u].unwrap(), apics[u]),
            forall|u: int|
                #![trigger addressed@[u]]
                0 <= u < t && vps@[u] is Some ==> addresses(
                    apics,
                    s as int,
                    icr,
                    x2apic,
                    u,
                    addressed@[u],
                ),
            forall|u: int|
                #![trigger addressed@[u]]
                0 <= u < 256 && !(u < t && vps@[u] is Some) ==> !addressed@[u],
        decreases vps.len() - t,
    {
        let hit = match vps[t] {
            Some(target) => addresses_vp(&sender, s, icr, x2apic, &target, t, Ghost(apics)),
            None => false,
        };
        if hit {
            addressed.insert(t as u8);
        }
        t += 1;
    }
    if matches!(delivery_mode(icr, x2apic), Some(Delivery::LowestPriority)) {
        let mut received = VectorSet::empty();
        if let Some(t) = lowest_priority(vps, &addressed) {
            received.insert(t);
            assert(received@[t as int]);
            assert(forall|u: int| 0 <= u < 256 && received@[u] ==> u == t as int);
        }
        proof {
            lemma_view_len(addressed);
            lemma_view_len(received);
        }
        (addressed, received)
    } else {
        (addressed, addressed)
    }
}

} // verus!
