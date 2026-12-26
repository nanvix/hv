// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's writes to its x2APIC interrupt command register (ICR, MSR 830H), which hv
//! intercepts. INIT and SIPI become hv-level signals for the root vCPUs that the IPI addresses:
//! hv parks application processors itself, since nested VMX drops INIT and lacks the
//! wait-for-SIPI state (docs/nested-probe.md). A fixed IPI or an NMI goes to the physical ICR once for
//! each root vCPU that it addresses, in physical destination mode, so shorthands, broadcasts, and
//! logical destinations are expanded over the root's vCPUs. The root's IPIs thus never reach a
//! CPU without a root vCPU, such as a parked SMT sibling, and the root never sends INIT or SIPI to
//! a CPU itself. hv drops an SMI, as it does a reserved delivery mode: the firmware's handler might
//! take the root's last command for a new one, while a CPU runs hv (docs/threat-model.md, #3217). A
//! logical destination names the logical x2APIC IDs that x2APIC mode derives from
//! the x2APIC IDs (`ldr_of`). hv checks each root CPU's LDR against them at boot, and where one
//! differs, it refuses the root's IPIs to logical IDs (`logical_ids`) with #GP instead.

use vstd::prelude::*;

#[cfg(verus_only)]
use hv_hwspec::apic::*;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

#[cfg(verus_only)]
use spec::*;

verus! {

/// The ICR bits that x2APIC mode reserves on Intel's processors: 31:20, 17:16, and 13. Bit 12,
/// xAPIC mode's delivery status, is ignored on writes there, and hv never forwards it.
const RESERVED: u64 = 0xfff3_2000;

/// The ICR bits that x2APIC mode reserves on AMD's processors: Intel's and bit 12, which is MBZ
/// there (hv-hwspec's `svm::ipi`).
const RESERVED_AMD: u64 = 0xfff3_3000;

/// The root wrote a value that sets a reserved ICR bit, for which WRMSR raises #GP.
#[derive(Debug, PartialEq, Eq)]
pub struct Reserved;

/// Where hv's emulation of the root's ICR writes sends IPIs and signals.
pub trait Sink {
    /// What the sink did so far, oldest first.
    spec fn log(&self) -> Seq<Effect>;

    /// Writes `icr` to the physical ICR of this CPU.
    fn send(&mut self, icr: u64)
        ensures
            final(self).log() == old(self).log().push(Effect::Send(icr)),
    ;

    /// Signals INIT to the root vCPU of CPU `cpu`.
    fn init(&mut self, cpu: usize)
        ensures
            final(self).log() == old(self).log().push(Effect::Init { cpu: cpu as nat }),
    ;

    /// Signals a SIPI with `vector` to the root vCPU of CPU `cpu`.
    fn sipi(&mut self, cpu: usize, vector: u8)
        ensures
            final(self).log() == old(self).log().push(Effect::Sipi { cpu: cpu as nat, vector }),
    ;
}

/// Emulates the write of `icr` to the ICR of the root vCPU of CPU `sender`, on an AMD processor if
/// `amd`, whose WRMSR checks one more reserved bit (`spec::reserved_clear`). `cpus` holds, for each
/// CPU index, the x2APIC ID of the root vCPU that runs there, or `None` for a CPU without one.
pub fn write<S: Sink>(cpus: &[Option<u32>], sender: usize, icr: u64, amd: bool, sink: &mut S) -> (r:
    Result<(), Reserved>)
    requires
        cpus_wf(cpus@),
        sender < cpus.len(),
        cpus@[sender as int] is Some,
    ensures
        (r is Ok) == reserved_clear(amd, icr),
        r is Ok ==> final(sink).log() == old(sink).log() + effects(cpus@, sender as nat, icr),
        r is Err ==> final(sink).log() == old(sink).log(),
{
    proof {
        proofs::lemma_fields(icr);
        proofs::lemma_reserved(amd, icr);
        proofs::lemma_append(sink.log(), Seq::empty(), Effect::Send(icr));
    }
    let reserved = if amd {
        RESERVED_AMD
    } else {
        RESERVED
    };
    if icr & reserved != 0 {
        return Err(Reserved);
    }
    let mode = (icr >> 8u64) & 7;
    if mode == 1 || mode == 2 || mode == 3 || mode == 7 || (mode == 5 && icr & 0xc000 == 0x8000) {
        return Ok(());
    }
    let source = cpus[sender].unwrap();
    let ghost start = sink.log();
    let mut i = 0;
    while i < cpus.len()
        invariant
            cpus_wf(cpus@),
            sender < cpus.len(),
            cpus@[sender as int] == Some(source),
            icr_reserved_clear(icr),
            icr_delivery_mode(icr) is Some,
            !dropped(icr),
            mode == (icr >> 8u64) & 7,
            mode != 1 && mode != 2 && mode != 3 && mode != 7,
            i <= cpus.len(),
            sink.log() == start + deliveries(cpus@, source, icr, i as nat),
        decreases cpus.len() - i,
    {
        proof {
            proofs::lemma_fields(icr);
        }
        if addresses(cpus, source, icr, i) {
            let id = cpus[i].unwrap();
            proof {
                proofs::lemma_append(
                    start,
                    deliveries(cpus@, source, icr, i as nat),
                    delivery(icr, i as nat, id),
                );
            }
            if mode == 5 {
                sink.init(i);
            } else if mode == 6 {
                sink.sipi(i, (icr & 0xff) as u8);
            } else {
                sink.send((icr & 0xc7ff) | ((id as u64) << 32u64));
            }
        }
        i += 1;
    }
    Ok(())
}

/// Whether CPU `cpu` has a root vCPU that the IPI of ICR value `icr` from x2APIC ID `sender`
/// addresses.
fn addresses(cpus: &[Option<u32>], sender: u32, icr: u64, cpu: usize) -> (r: bool)
    requires
        cpu < cpus.len(),
    ensures
        r == addressed(cpus@, sender, icr, cpu as int),
{
    let target = match cpus[cpu] {
        Some(id) => id,
        None => return false,
    };
    proof {
        proofs::lemma_fields(icr);
    }
    let dest = icr >> 32u64;
    match (icr >> 18u64) & 3 {
        0 => {
            let (id, ldr) = (target as u64, ldr_of(target));
            if dest == 0xffff_ffff {
                true
            } else if icr & 0x800 == 0 {
                dest == id
            } else {
                dest >> 16u64 == ldr >> 16u64 && dest & ldr & 0xffff != 0
            }
        },
        1 => target == sender,
        2 => true,
        _ => target != sender,
    }
}

/// Whether the IPI of ICR value `icr` addresses logical x2APIC IDs: a logical-mode destination
/// without a shorthand, other than the broadcast FFFF_FFFFH, which addresses every local APIC in
/// either mode (hv-hwspec's `apic::ipi_addresses`).
pub fn logical_ids(icr: u64) -> (r: bool)
    ensures
        r == (icr_shorthand(icr) == 0 && icr_logical(icr) && icr_destination(icr) != 0xffff_ffff),
{
    proof {
        proofs::lemma_fields(icr);
    }
    (icr >> 18u64) & 3 == 0 && icr & 0x800 != 0 && icr >> 32u64 != 0xffff_ffff
}

/// The logical x2APIC ID that x2APIC mode derives from x2APIC ID `id`, as its LDR reads
/// (hv-hwspec's `apic::logical_id`): the one by which the emulation decodes logical destinations.
/// hv checks at boot that each root CPU's LDR reads it.
pub fn ldr_of(id: u32) -> (r: u64)
    ensures
        r == logical_id(id),
{
    proof {
        proofs::lemma_logical_id(id);
    }
    let id = id as u64;
    (((id >> 4u64) & 0xffff) << 16u64) | (1u64 << (id & 0xf))
}

} // verus!
