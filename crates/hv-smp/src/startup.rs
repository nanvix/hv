// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What keeps the root and its devices from running code of their own on a processor outside hv,
//! with all of memory in reach (T2, docs/architecture/boot.md, "Starting hv's CPUs"). The firmware
//! leaves the processors that it started in a loop, in memory that they can write, so hv sends
//! every other processor an INIT first ([`init_others`]). A processor then waits for a start-up
//! IPI, which a device of the root's may send, so hv starts the root only once every processor
//! runs hv: with an [`AllInHv`], which only [`check`] gives.

use vstd::prelude::*;

use crate::x2apic::Icr;

#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// That hv sent every processor but the bootstrap processor an INIT, which ends the firmware's
/// loop. Only [`init_others`] gives one. hv starts no AP without it (`Icr::startup`), and no root
/// ([`check`]), so it goes out even where hv has no AP to start. Nor do hv's IOMMUs come up without
/// it.
#[derive(Clone, Copy)]
pub struct InitSent(());

/// Sends every processor but this one, the bootstrap processor, an INIT, listed or not, with
/// `send`, which writes the ICR (SDM Vol. 3A §11.4.4.1). hv does so once, before any AP runs hv,
/// which a later INIT would reach, too.
pub fn init_others<S: FnOnce(Icr)>(send: S) -> (sent: InitSent)
    requires
        forall|icr: Icr| #[trigger] icr.is_init_to_others() ==> call_requires(send, (icr,)),
    ensures
        exists|icr: Icr| #[trigger] icr.is_init_to_others() && call_ensures(send, (icr,), ()),
{
    send(Icr::init_others());
    InitSent(())
}

/// A CPU on hv's list, as the bootstrap processor finds it once it has started the APs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cpu {
    /// Its x2APIC ID.
    pub id: u32,
    /// Whether it came online: it runs hv.
    pub online: bool,
    /// Whether an INIT that a device sends leaves the CPU in hv, parked or not. In VMX operation,
    /// an INIT is blocked or causes a VM exit (SDM Vol. 3C §26.8, §28.2), and with SVM on, as hv
    /// turns it on, VM_CR.R_INIT turns it into #SX (APM Vol. 2 §15.28), unless a hypervisor that
    /// doesn't model the bit runs hv. Outside both, the CPU would wait for a start-up IPI.
    pub guarded: bool,
}

/// Why hv doesn't start: a processor that is outside hv, or that a device could take out of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outside {
    /// The firmware can turn on a processor later, which would come up outside hv.
    Later,
    /// The enabled processor with this x2APIC ID, which the firmware lists, isn't on hv's list.
    Processor(u32),
    /// The CPU with this index didn't come online.
    Offline(usize),
    /// The CPU with this index isn't guarded, though the bootstrap processor is.
    Unguarded(usize),
}

/// That every processor that the firmware lists runs hv, guarded, that none comes later
/// (`spec::all_in_hv`), and that hv sent any other an INIT. Only [`check`] gives one. What the root's
/// vCPUs share holds one, so hv runs no root without it. It stays true: a CPU that came online
/// leaves neither hv nor VMX operation, and keeps SVM on and VM_CR.R_INIT set.
#[derive(Clone, Copy)]
pub struct AllInHv {
    // Nothing reads it: it's here so that there's no `AllInHv` without it.
    #[allow(dead_code)]
    sent: InitSent,
}

/// Checks that hv, which `sent` every other processor its INIT, may start the root: that each of
/// `processors`, the x2APIC IDs of the processors that the MADT lists as enabled, is one of `cpus`,
/// hv's CPUs by index with the bootstrap processor first, that all of these are online and guarded,
/// and that the MADT lists none that the firmware can turn on later (`later`). The SMT siblings
/// that hv parks count, too. If the bootstrap processor isn't guarded, it runs no guest, so hv
/// runs no root: then the others needn't be, and there's no `AllInHv`.
pub fn check(sent: InitSent, processors: &[u32], later: bool, cpus: &[Cpu]) -> (r: Result<
    Option<AllInHv>,
    Outside,
>)
    ensures
        r is Ok ==> spec::all_online(processors@, later, cpus@),
        match r {
            Ok(Some(_)) => spec::all_in_hv(processors@, later, cpus@),
            Ok(None) => cpus@.len() == 0 || !cpus@[0].guarded,
            Err(Outside::Later) => later,
            Err(Outside::Processor(id)) => processors@.contains(id) && !spec::on_list(cpus@, id),
            Err(Outside::Offline(i)) => i < cpus@.len() && !cpus@[i as int].online,
            Err(Outside::Unguarded(i)) => i < cpus@.len() && cpus@[0].guarded
                && !cpus@[i as int].guarded,
        },
{
    if later {
        return Err(Outside::Later);
    }
    let root = !cpus.is_empty() && cpus[0].guarded;
    let mut i = 0;
    while i < cpus.len()
        invariant
            i <= cpus@.len(),
            root == (cpus@.len() > 0 && cpus@[0].guarded),
            forall|j: int|
                #![trigger cpus@[j]]
                0 <= j < i ==> cpus@[j].online && (root ==> cpus@[j].guarded),
        decreases cpus@.len() - i,
    {
        if !cpus[i].online {
            return Err(Outside::Offline(i));
        }
        if root && !cpus[i].guarded {
            return Err(Outside::Unguarded(i));
        }
        i += 1;
    }
    let mut p = 0;
    while p < processors.len()
        invariant
            p <= processors@.len(),
            forall|q: int| 0 <= q < p ==> spec::on_list(cpus@, #[trigger] processors@[q]),
        decreases processors@.len() - p,
    {
        let id = processors[p];
        if !on_list(cpus, id) {
            assert(processors@[p as int] == id);
            return Err(Outside::Processor(id));
        }
        p += 1;
    }
    if root {
        Ok(Some(AllInHv { sent }))
    } else {
        Ok(None)
    }
}

/// Whether one of `cpus` has x2APIC ID `id`.
fn on_list(cpus: &[Cpu], id: u32) -> (r: bool)
    ensures
        r == spec::on_list(cpus@, id),
{
    let mut i = 0;
    while i < cpus.len()
        invariant
            i <= cpus@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] cpus@[j]).id != id,
        decreases cpus@.len() - i,
    {
        if cpus[i].id == id {
            return true;
        }
        i += 1;
    }
    false
}

} // verus!
