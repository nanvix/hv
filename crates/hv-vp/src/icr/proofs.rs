// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Proofs that hv's emulation of the root's ICR writes delivers the root's IPIs to exactly the root
//! vCPUs that they address, once each, and never sends INIT or SIPI to the physical ICR. So it
//! meets hv-spec's `ipi_confined`, what T3 needs of the ICR's emulation (`lemma_confined`).

use vstd::prelude::*;

use hv_hwspec::apic::*;
use hv_hwspec::bits::*;
use hv_spec::intercepts::{IpiMode, PhysicalIpi, ipi_confined};

use super::spec::*;

verus! {

/// The ICR fields in the form that the executable code reads them.
pub(super) proof fn lemma_fields(icr: u64)
    ensures
        icr_reserved_clear(icr) == (icr & 0xfff3_2000 == 0),
        bits(icr, 10, 8) == (icr >> 8u64) & 7,
        (icr >> 8u64) & 7 <= 7,
        icr_vector(icr) == icr & 0xff,
        icr & 0xff <= 0xff,
        icr_logical(icr) == (icr & 0x800 != 0),
        icr_shorthand(icr) == (icr >> 18u64) & 3,
        bit(icr, 14) == (icr & 0x4000 != 0),
        bit(icr, 15) == (icr & 0x8000 != 0),
        (icr & 0xc000 == 0x8000) == (icr & 0x4000 == 0 && icr & 0x8000 != 0),
{
    assert(mask(31, 20) == (u64::MAX >> 32u64) & (u64::MAX << 20u64));
    assert(mask(17, 16) == (u64::MAX >> 46u64) & (u64::MAX << 16u64));
    assert(mask(13, 13) == (u64::MAX >> 50u64) & (u64::MAX << 13u64));
    assert(mask(10, 8) == (u64::MAX >> 53u64) & (u64::MAX << 8u64));
    assert(mask(7, 0) == (u64::MAX >> 56u64) & (u64::MAX << 0u64));
    assert(mask(19, 18) == (u64::MAX >> 44u64) & (u64::MAX << 18u64));
    assert(((u64::MAX >> 32u64) & (u64::MAX << 20u64)) | ((u64::MAX >> 46u64) & (u64::MAX << 16u64))
        | ((u64::MAX >> 50u64) & (u64::MAX << 13u64)) == 0xfff3_2000u64) by (bit_vector);
    assert((icr & ((u64::MAX >> 53u64) & (u64::MAX << 8u64))) >> 8u64 == (icr >> 8u64) & 7u64)
        by (bit_vector);
    assert((icr >> 8u64) & 7u64 <= 7u64) by (bit_vector);
    assert((icr & ((u64::MAX >> 56u64) & (u64::MAX << 0u64))) >> 0u64 == icr & 0xffu64)
        by (bit_vector);
    assert(icr & 0xffu64 <= 0xffu64) by (bit_vector);
    assert((icr & ((u64::MAX >> 44u64) & (u64::MAX << 18u64))) >> 18u64 == (icr >> 18u64) & 3u64)
        by (bit_vector);
    assert((icr & (1u64 << 11u64) != 0) == (icr & 0x800u64 != 0)) by (bit_vector);
    assert((icr & (1u64 << 14u64) != 0) == (icr & 0x4000u64 != 0)) by (bit_vector);
    assert((icr & (1u64 << 15u64) != 0) == (icr & 0x8000u64 != 0)) by (bit_vector);
    assert((icr & 0xc000u64 == 0x8000u64) == (icr & 0x4000u64 == 0 && icr & 0x8000u64 != 0))
        by (bit_vector);
}

/// The bits that a WRMSR to the ICR checks (`reserved_clear`), in the form that the executable
/// code reads them; AMD's include Intel's.
pub(super) proof fn lemma_reserved(amd: bool, icr: u64)
    ensures
        amd ==> reserved_clear(amd, icr) == (icr & 0xfff3_3000 == 0),
        !amd ==> reserved_clear(amd, icr) == (icr & 0xfff3_2000 == 0),
        reserved_clear(amd, icr) ==> icr_reserved_clear(icr),
{
    lemma_fields(icr);
    hv_hwspec::svm::ipi::proofs::lemma_icr_reserved(icr);
    assert((icr & 0xfff3_3000u64 == 0) == (icr & 0xfff3_2000u64 == 0 && icr & (1u64 << 12u64) == 0))
        by (bit_vector);
}

/// The logical x2APIC ID in the form that the executable code computes it.
pub(super) proof fn lemma_logical_id(id: u32)
    ensures
        (id as u64) & 0xf < 16,
        logical_id(id) == ((((id as u64) >> 4u64) & 0xffff) << 16u64) | (1u64 << ((id as u64)
            & 0xf)),
{
    let v = id as u64;
    assert(mask(19, 4) == (u64::MAX >> 44u64) & (u64::MAX << 4u64));
    assert(mask(3, 0) == (u64::MAX >> 60u64) & (u64::MAX << 0u64));
    assert((v & ((u64::MAX >> 44u64) & (u64::MAX << 4u64))) >> 4u64 == (v >> 4u64) & 0xffffu64)
        by (bit_vector);
    assert((v & ((u64::MAX >> 60u64) & (u64::MAX << 0u64))) >> 0u64 == v & 0xfu64) by (bit_vector);
    assert(v & 0xfu64 < 16u64) by (bit_vector);
}

pub(super) proof fn lemma_append(a: Seq<Effect>, b: Seq<Effect>, e: Effect)
    ensures
        (a + b).push(e) == a + b.push(e),
        a + Seq::<Effect>::empty() == a,
{
    assert((a + b).push(e) =~= a + b.push(e));
    assert(a + Seq::<Effect>::empty() =~= a);
}

/// The physical IPI with which hv sends the IPI of ICR value `icr` to x2APIC ID `id` keeps its
/// delivery mode, vector, level, and trigger mode, sets no reserved bit, and addresses `id` alone,
/// whichever CPU sends it.
pub proof fn lemma_physical(icr: u64, id: u32, sender: u32, t: u32)
    requires
        id != 0xffff_ffff,
    ensures
        icr_reserved_clear(physical(icr, id)),
        icr_delivery_mode(physical(icr, id)) == icr_delivery_mode(icr),
        icr_vector(physical(icr, id)) == icr_vector(icr),
        bit(physical(icr, id), 14) == bit(icr, 14),
        bit(physical(icr, id), 15) == bit(icr, 15),
        ipi_addresses(sender, physical(icr, id), t) == (t == id),
{
    let p = physical(icr, id);
    let d = id as u64;
    lemma_fields(icr);
    lemma_fields(p);
    assert(d <= 0xffff_ffff);
    assert(((icr & 0xc7ffu64) | (d << 32u64)) & 0xfff3_2000u64 == 0) by (bit_vector)
        requires
            d <= 0xffff_ffffu64,
    ;
    assert((((icr & 0xc7ffu64) | (d << 32u64)) >> 8u64) & 7u64 == (icr >> 8u64) & 7u64)
        by (bit_vector)
        requires
            d <= 0xffff_ffffu64,
    ;
    assert(((icr & 0xc7ffu64) | (d << 32u64)) & 0xffu64 == icr & 0xffu64) by (bit_vector)
        requires
            d <= 0xffff_ffffu64,
    ;
    assert((((icr & 0xc7ffu64) | (d << 32u64)) & 0x4000u64 != 0) == (icr & 0x4000u64 != 0))
        by (bit_vector)
        requires
            d <= 0xffff_ffffu64,
    ;
    assert((((icr & 0xc7ffu64) | (d << 32u64)) & 0x8000u64 != 0) == (icr & 0x8000u64 != 0))
        by (bit_vector)
        requires
            d <= 0xffff_ffffu64,
    ;
    assert(((icr & 0xc7ffu64) | (d << 32u64)) & 0x800u64 == 0) by (bit_vector)
        requires
            d <= 0xffff_ffffu64,
    ;
    assert((((icr & 0xc7ffu64) | (d << 32u64)) >> 18u64) & 3u64 == 0) by (bit_vector)
        requires
            d <= 0xffff_ffffu64,
    ;
    assert(((icr & 0xc7ffu64) | (d << 32u64)) >> 32u64 == d) by (bit_vector)
        requires
            d <= 0xffff_ffffu64,
    ;
}

proof fn lemma_deliveries_kind(cpus: Seq<Option<u32>>, sender: u32, icr: u64, n: nat)
    requires
        cpus_wf(cpus),
        n <= cpus.len(),
        icr_delivery_mode(icr) is Some,
    ensures
        forall|k: int|
            0 <= k < deliveries(cpus, sender, icr, n).len() ==> of_kind(
                icr,
                #[trigger] deliveries(cpus, sender, icr, n)[k],
            ),
    decreases n,
{
    if n > 0 {
        let done = deliveries(cpus, sender, icr, (n - 1) as nat);
        lemma_deliveries_kind(cpus, sender, icr, (n - 1) as nat);
        if addressed(cpus, sender, icr, n - 1) {
            let id = cpus[n - 1]->0;
            let e = delivery(icr, (n - 1) as nat, id);
            lemma_fields(icr);
            lemma_physical(icr, id, sender, sender);
            match icr_delivery_mode(icr) {
                Some(DeliveryMode::Init) => assert(e == Effect::Init { cpu: (n - 1) as nat }),
                Some(DeliveryMode::StartUp) => assert(e == Effect::Sipi {
                    cpu: (n - 1) as nat,
                    vector: icr_vector(icr) as u8,
                }),
                _ => assert(e == Effect::Send(physical(icr, id))),
            }
            assert(of_kind(icr, e));
            assert forall|k: int| 0 <= k < done.push(e).len() implies of_kind(
                icr,
                #[trigger] done.push(e)[k],
            ) by {
                if k < done.len() {
                    assert(done.push(e)[k] == done[k]);
                }
            }
        }
    }
}

/// Everything that hv does for a write to the root's ICR is of the IPI's kind: INIT signals for
/// an INIT, SIPI signals with its vector for a SIPI, and physical IPIs with the root's delivery
/// mode and vector, and no reserved bit set, for a fixed IPI, an SMI, or an NMI. So the root never
/// sends INIT or SIPI to a CPU itself.
pub proof fn lemma_kind(cpus: Seq<Option<u32>>, sender: nat, icr: u64)
    requires
        cpus_wf(cpus),
        sender < cpus.len(),
    ensures
        forall|k: int|
            0 <= k < effects(cpus, sender, icr).len() ==> of_kind(
                icr,
                #[trigger] effects(cpus, sender, icr)[k],
            ),
{
    if icr_reserved_clear(icr) && icr_delivery_mode(icr) is Some && !init_deassert(icr) {
        lemma_deliveries_kind(cpus, cpus[sender as int]->0, icr, cpus.len());
    }
}

proof fn lemma_reached_push(es: Seq<Effect>, e: Effect, sender: u32, t: u32)
    ensures
        reached(es.push(e), sender, t) == reached(es, sender, t) + match e {
            Effect::Send(icr) => if ipi_addresses(sender, icr, t) {
                1nat
            } else {
                0nat
            },
            _ => 0nat,
        },
{
    assert(es.push(e).drop_last() =~= es);
}

proof fn lemma_deliveries_reached(cpus: Seq<Option<u32>>, sender: u32, icr: u64, n: nat, t: u32)
    requires
        cpus_wf(cpus),
        n <= cpus.len(),
        icr_delivery_mode(icr) matches Some(m) && forwarded(m),
    ensures
        reached(deliveries(cpus, sender, icr, n), sender, t) == if (exists|i: int|
            0 <= i < n && cpus[i] == Some(t)) && ipi_addresses(sender, icr, t) {
            1nat
        } else {
            0nat
        },
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        let done = deliveries(cpus, sender, icr, i as nat);
        lemma_deliveries_reached(cpus, sender, icr, i as nat, t);
        let before = exists|j: int| 0 <= j < i && cpus[j] == Some(t);
        let now = exists|j: int| 0 <= j < n && cpus[j] == Some(t);
        if before {
            let j = choose|j: int| 0 <= j < i && cpus[j] == Some(t);
            assert(0 <= j < n && cpus[j] == Some(t));
        }
        if cpus[i] == Some(t) {
            assert(0 <= i < n && cpus[i] == Some(t));
        }
        if now && cpus[i] != Some(t) {
            let j = choose|j: int| 0 <= j < n && cpus[j] == Some(t);
            assert(0 <= j < i && cpus[j] == Some(t));
        }
        if addressed(cpus, sender, icr, i) {
            let id = cpus[i]->0;
            lemma_physical(icr, id, sender, t);
            lemma_reached_push(done, delivery(icr, i as nat, id), sender, t);
            if t == id && before {
                let j = choose|j: int| 0 <= j < i && cpus[j] == Some(t);
                assert(cpus[j] == cpus[i]);
            }
        }
    }
}

/// The physical IPIs that hv sends for the root's fixed IPI, SMI, or NMI address x2APIC ID `t`
/// once if a root vCPU has ID `t` and the root's IPI addresses it, and never otherwise: in
/// particular, never a CPU without a root vCPU, such as a parked SMT sibling. This holds for every
/// destination form: physical, x2APIC cluster logical, the shorthands, and broadcasts.
pub proof fn lemma_reached(cpus: Seq<Option<u32>>, sender: nat, icr: u64, t: u32)
    requires
        cpus_wf(cpus),
        sender < cpus.len(),
        cpus[sender as int] is Some,
        icr_reserved_clear(icr),
        icr_delivery_mode(icr) matches Some(m) && forwarded(m),
    ensures
        reached(effects(cpus, sender, icr), cpus[sender as int]->0, t) == if root_id(cpus, t)
            && ipi_addresses(cpus[sender as int]->0, icr, t) {
            1nat
        } else {
            0nat
        },
{
    lemma_deliveries_reached(cpus, cpus[sender as int]->0, icr, cpus.len(), t);
}

proof fn lemma_signalled_push(es: Seq<Effect>, e: Effect, cpu: nat)
    ensures
        signalled(es.push(e), cpu) == signalled(es, cpu) + match e {
            Effect::Init { cpu: c } | Effect::Sipi { cpu: c, .. } => if c == cpu {
                1nat
            } else {
                0nat
            },
            Effect::Send(_) => 0nat,
        },
{
    assert(es.push(e).drop_last() =~= es);
}

proof fn lemma_deliveries_signalled(cpus: Seq<Option<u32>>, sender: u32, icr: u64, n: nat, cpu: nat)
    requires
        n <= cpus.len(),
        icr_delivery_mode(icr) == Some(DeliveryMode::Init) || icr_delivery_mode(icr) == Some(
            DeliveryMode::StartUp,
        ),
    ensures
        signalled(deliveries(cpus, sender, icr, n), cpu) == if cpu < n && addressed(
            cpus,
            sender,
            icr,
            cpu as int,
        ) {
            1nat
        } else {
            0nat
        },
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        lemma_deliveries_signalled(cpus, sender, icr, i as nat, cpu);
        if addressed(cpus, sender, icr, i) {
            lemma_signalled_push(
                deliveries(cpus, sender, icr, i as nat),
                delivery(icr, i as nat, cpus[i]->0),
                cpu,
            );
        }
    }
}

/// For the root's INIT, other than a level de-assert, or its SIPI, hv signals the root vCPU of
/// each CPU once if the IPI addresses it, and never otherwise.
pub proof fn lemma_signalled(cpus: Seq<Option<u32>>, sender: nat, icr: u64, cpu: nat)
    requires
        sender < cpus.len(),
        icr_reserved_clear(icr),
        icr_delivery_mode(icr) == Some(DeliveryMode::Init) && !init_deassert(icr)
            || icr_delivery_mode(icr) == Some(DeliveryMode::StartUp),
    ensures
        signalled(effects(cpus, sender, icr), cpu) == if addressed(
            cpus,
            cpus[sender as int]->0,
            icr,
            cpu as int,
        ) {
            1nat
        } else {
            0nat
        },
{
    lemma_deliveries_signalled(cpus, cpus[sender as int]->0, icr, cpus.len(), cpu);
}

/// hv-spec's name for the delivery mode of ICR value `icr`. A reserved mode, which hv never sends
/// (`of_kind`), counts as a SIPI, which `ipi_confined` rejects.
pub open spec fn ipi_mode(icr: u64) -> IpiMode {
    match icr_delivery_mode(icr) {
        Some(DeliveryMode::Fixed) => IpiMode::Fixed,
        Some(DeliveryMode::Smi) => IpiMode::Smi,
        Some(DeliveryMode::Nmi) => IpiMode::Nmi,
        Some(DeliveryMode::Init) => IpiMode::Init,
        _ => IpiMode::StartUp,
    }
}

/// The physical IPIs among `es`, the effects of an ICR write of the root vCPU with x2APIC ID
/// `sender`, as hv-spec's `PhysicalIpi`s: each with its delivery mode, reaching the x2APIC IDs
/// that it addresses.
pub open spec fn sent(es: Seq<Effect>, sender: u32) -> Seq<PhysicalIpi>
    decreases es.len(),
{
    if es.len() == 0 {
        Seq::empty()
    } else {
        let rest = sent(es.drop_last(), sender);
        match es.last() {
            Effect::Send(x) => rest.push(
                PhysicalIpi {
                    mode: ipi_mode(x),
                    reaches: |id: nat| id < 0x1_0000_0000 && ipi_addresses(sender, x, id as u32),
                },
            ),
            _ => rest,
        }
    }
}

/// Whether the physical IPI of ICR value `x`, sent from x2APIC ID `sender`, meets `ipi_confined`'s
/// conditions, where `root` holds the x2APIC IDs of the root vCPUs.
pub open spec fn send_confined(x: u64, sender: u32, root: spec_fn(nat) -> bool) -> bool {
    &&& !(ipi_mode(x) is Init)
    &&& !(ipi_mode(x) is StartUp)
    &&& forall|id: u32| #[trigger] ipi_addresses(sender, x, id) ==> root(id as nat)
}

/// The physical IPIs of effects `es` meet `ipi_confined` if each one does.
proof fn lemma_sent_confined(es: Seq<Effect>, sender: u32, root: spec_fn(nat) -> bool)
    requires
        forall|j: int|
            0 <= j < es.len() ==> (#[trigger] es[j] matches Effect::Send(x) ==> send_confined(
                x,
                sender,
                root,
            )),
    ensures
        ipi_confined(sent(es, sender), root),
    decreases es.len(),
{
    if es.len() > 0 {
        let rest = es.drop_last();
        assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j] matches Effect::Send(
            x,
        ) ==> send_confined(x, sender, root)) by {
            assert(rest[j] == es[j]);
        }
        lemma_sent_confined(rest, sender, root);
        if let Effect::Send(x) = es.last() {
            assert(es.last() == es[es.len() - 1]);
            let ipi = sent(es, sender).last();
            assert forall|id: nat| #[trigger] (ipi.reaches)(id) implies root(id) by {
                assert(ipi_addresses(sender, x, id as u32));
            }
        }
    }
}

/// A physical IPI of `es` that addresses x2APIC ID `t` counts in `reached`.
proof fn lemma_reached_at(es: Seq<Effect>, sender: u32, j: int, t: u32)
    requires
        0 <= j < es.len(),
        es[j] matches Effect::Send(x) && ipi_addresses(sender, x, t),
    ensures
        reached(es, sender, t) >= 1,
    decreases es.len(),
{
    if j < es.len() - 1 {
        assert(es.drop_last()[j] == es[j]);
        lemma_reached_at(es.drop_last(), sender, j, t);
    } else {
        assert(es.last() == es[j]);
    }
}

/// The IPIs that hv sends for a root ICR write meet hv-spec's `ipi_confined` (T3): only fixed IPIs,
/// SMIs, and NMIs, and only to the x2APIC IDs of root vCPUs, never to a parked SMT sibling.
pub proof fn lemma_confined(cpus: Seq<Option<u32>>, sender: nat, icr: u64)
    requires
        cpus_wf(cpus),
        sender < cpus.len(),
        cpus[sender as int] is Some,
    ensures
        ipi_confined(
            sent(effects(cpus, sender, icr), cpus[sender as int]->0),
            |id: nat| id < 0x1_0000_0000 && root_id(cpus, id as u32),
        ),
{
    let es = effects(cpus, sender, icr);
    let s = cpus[sender as int]->0;
    let root = |id: nat| id < 0x1_0000_0000 && root_id(cpus, id as u32);
    lemma_kind(cpus, sender, icr);
    assert forall|j: int| 0 <= j < es.len() implies (#[trigger] es[j] matches Effect::Send(x)
        ==> send_confined(x, s, root)) by {
        if let Effect::Send(x) = es[j] {
            assert(of_kind(icr, es[j]));
            assert forall|id: u32| #[trigger] ipi_addresses(s, x, id) implies root(id as nat) by {
                lemma_reached_at(es, s, j, id);
                lemma_reached(cpus, sender, icr, id);
            }
        }
    }
    lemma_sent_confined(es, s, root);
}

} // verus!
