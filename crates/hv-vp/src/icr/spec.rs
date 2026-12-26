// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's emulation of the root's ICR writes does, over hv-hwspec's model of x2APIC IPIs.

use vstd::prelude::*;

use hv_hwspec::apic::*;
use hv_hwspec::bits::*;

verus! {

/// Something that hv does for a write to the root's ICR.
pub enum Effect {
    /// A write of this value to the physical ICR, on the CPU of the root vCPU that wrote its ICR.
    Send(u64),
    /// INIT, signalled to the root vCPU of CPU `cpu`.
    Init { cpu: nat },
    /// A SIPI with `vector`, signalled to the root vCPU of CPU `cpu`.
    Sipi { cpu: nat, vector: u8 },
}

/// `cpus` holds, for each CPU index, the x2APIC ID of the root vCPU that runs there (root vCPU i
/// runs on CPU i), or `None` for a CPU without one, such as a parked SMT sibling. The IDs are
/// distinct, and none is FFFF_FFFFH, which is never an x2APIC ID.
pub open spec fn cpus_wf(cpus: Seq<Option<u32>>) -> bool {
    &&& forall|i: int| 0 <= i < cpus.len() ==> cpus[i] != Some(0xffff_ffffu32)
    &&& forall|i: int, j: int|
        0 <= i < cpus.len() && 0 <= j < cpus.len() && i != j && cpus[i] is Some ==> cpus[i]
            != cpus[j]
}

/// Whether CPU `cpu` has a root vCPU that the IPI of ICR value `icr` from x2APIC ID `sender`
/// addresses.
pub open spec fn addressed(cpus: Seq<Option<u32>>, sender: u32, icr: u64, cpu: int) -> bool {
    &&& 0 <= cpu < cpus.len()
    &&& match cpus[cpu] {
        Some(id) => ipi_addresses(sender, icr, id),
        None => false,
    }
}

/// Whether ICR value `icr` sets none of the bits that a WRMSR to the x2APIC ICR checks: an AMD
/// processor's if `amd` (hv-hwspec's `svm::ipi::icr_reserved_clear`, which adds bit 12, xAPIC's
/// delivery status), else an Intel processor's (`apic::icr_reserved_clear`).
pub open spec fn reserved_clear(amd: bool, icr: u64) -> bool {
    if amd {
        hv_hwspec::svm::ipi::icr_reserved_clear(icr)
    } else {
        icr_reserved_clear(icr)
    }
}

/// Whether ICR value `icr` is an INIT level de-assert: an INIT with level 0 (bit 14) and the level
/// trigger mode (bit 15), which Linux sends right after each INIT. Pentium 4 and later processors
/// send it as one more INIT, which changes nothing at a CPU that an INIT has just reset; hv
/// ignores it, as KVM and Xen do.
pub open spec fn init_deassert(icr: u64) -> bool {
    &&& icr_delivery_mode(icr) == Some(DeliveryMode::Init)
    &&& !bit(icr, 14)
    &&& bit(icr, 15)
}

/// Whether hv does nothing for the IPI of ICR value `icr`: its delivery mode is reserved, or it's an
/// SMI, for which the firmware's handler could change the registers of a CPU that runs hv
/// (docs/threat-model.md), or an INIT level de-assert.
pub open spec fn dropped(icr: u64) -> bool {
    icr_delivery_mode(icr) is None || icr_delivery_mode(icr) == Some(DeliveryMode::Smi)
        || init_deassert(icr)
}

/// The ICR value with which hv sends the IPI of ICR value `icr` to x2APIC ID `id` alone: the same
/// vector, delivery mode, level, and trigger mode (bits 15:14 and 10:0), in physical destination
/// mode (bit 11 clear), without a shorthand, and with destination `id`.
pub open spec fn physical(icr: u64, id: u32) -> u64 {
    (icr & 0xc7ff) | ((id as u64) << 32u64)
}

/// What hv does for the root vCPU of CPU `cpu`, with x2APIC ID `id`, that the IPI of ICR value
/// `icr` addresses.
pub open spec fn delivery(icr: u64, cpu: nat, id: u32) -> Effect {
    match icr_delivery_mode(icr) {
        Some(DeliveryMode::Init) => Effect::Init { cpu },
        Some(DeliveryMode::StartUp) => Effect::Sipi { cpu, vector: icr_vector(icr) as u8 },
        _ => Effect::Send(physical(icr, id)),
    }
}

/// What hv does, in CPU order, for the root vCPUs of CPUs 0 to `n - 1` that the IPI of ICR value
/// `icr` from x2APIC ID `sender` addresses.
pub open spec fn deliveries(cpus: Seq<Option<u32>>, sender: u32, icr: u64, n: nat) -> Seq<Effect>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let done = deliveries(cpus, sender, icr, (n - 1) as nat);
        if addressed(cpus, sender, icr, n - 1) {
            done.push(delivery(icr, (n - 1) as nat, cpus[n - 1]->0))
        } else {
            done
        }
    }
}

/// What hv does when the root vCPU of CPU `sender` writes `icr` to its ICR: nothing if WRMSR
/// refuses the value (a reserved bit is set, so the root gets #GP), or if hv drops the IPI
/// (`dropped`); otherwise a delivery to every root vCPU that the IPI addresses. So no CPU without a
/// root vCPU ever gets the root's IPIs.
pub open spec fn effects(cpus: Seq<Option<u32>>, sender: nat, icr: u64) -> Seq<Effect> {
    if icr_reserved_clear(icr) && !dropped(icr) {
        deliveries(cpus, cpus[sender as int]->0, icr, cpus.len())
    } else {
        Seq::empty()
    }
}

/// Whether a root vCPU in `cpus` has x2APIC ID `id`.
pub open spec fn root_id(cpus: Seq<Option<u32>>, id: u32) -> bool {
    exists|i: int| 0 <= i < cpus.len() && cpus[i] == Some(id)
}

/// The delivery modes that hv sends to the physical ICR: fixed IPIs and NMIs. INIT and SIPI are
/// hv-level signals instead, and hv drops an SMI (`dropped`).
pub open spec fn forwarded(mode: DeliveryMode) -> bool {
    mode is Fixed || mode is Nmi
}

/// Whether hv may do `e` for the IPI of ICR value `icr`: signal INIT for an INIT, signal a SIPI
/// with its vector for a SIPI, or send a physical IPI with its delivery mode and vector and no
/// reserved bit set for a fixed IPI or an NMI.
pub open spec fn of_kind(icr: u64, e: Effect) -> bool {
    match e {
        Effect::Init { .. } => icr_delivery_mode(icr) == Some(DeliveryMode::Init),
        Effect::Sipi { vector, .. } => {
            &&& icr_delivery_mode(icr) == Some(DeliveryMode::StartUp)
            &&& vector == icr_vector(icr) as u8
        },
        Effect::Send(x) => {
            &&& icr_delivery_mode(icr) matches Some(m) && forwarded(m)
            &&& icr_reserved_clear(x)
            &&& icr_delivery_mode(x) == icr_delivery_mode(icr)
            &&& icr_vector(x) == icr_vector(icr)
        },
    }
}

/// How many of the physical IPIs in `es`, sent from x2APIC ID `sender`, address x2APIC ID `t`.
pub open spec fn reached(es: Seq<Effect>, sender: u32, t: u32) -> nat
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        let n = reached(es.drop_last(), sender, t);
        match es.last() {
            Effect::Send(icr) => if ipi_addresses(sender, icr, t) {
                n + 1
            } else {
                n
            },
            _ => n,
        }
    }
}

/// How many of the signals in `es` go to the root vCPU of CPU `cpu`.
pub open spec fn signalled(es: Seq<Effect>, cpu: nat) -> nat
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        let n = signalled(es.drop_last(), cpu);
        match es.last() {
            Effect::Init { cpu: c } | Effect::Sipi { cpu: c, .. } => if c == cpu {
                n + 1
            } else {
                n
            },
            Effect::Send(_) => n,
        }
    }
}

} // verus!
