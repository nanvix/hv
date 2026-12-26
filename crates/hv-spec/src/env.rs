// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Steps outside hv's hypercall and exit handlers: guest execution, TLB and IOTLB caching,
//! device interrupts, platform NMIs, and IPIs, plus hv's housekeeping: eager flushes,
//! invalidations, and the use of its pool. Also the relations that T7 allows after a hypercall
//! step: pool moves, and the caches settling while the other CPUs run.
use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;
use hv_hwspec::lapic::local::error_allows;
use hv_hwspec::lapic::{receive_fixed, software_enabled};

use crate::abi::apic::{apic_of, base, count, deadline, enabled, vlapic_names, written_regs};
use crate::exit::{NMI_VECTOR, init_event, is_signal, is_sipi, sipi_event, written_events};
use crate::invariant::{inv, inv_tlbs};
use crate::prim::*;
use crate::state::*;
use crate::system::IpiKind;

pub mod proofs;

verus! {

/// The VP that CPU `cpu` runs executes, changing its own state (and guest memory, which this
/// model leaves out).
pub open spec fn run(pre: State, post: State, cpu: CpuId, regs: Regs) -> bool {
    let v = pre.running(cpu);
    &&& pre.cpus.contains_key(cpu)
    &&& pre.vp(v).activity is Active
    &&& post == pre.with_vp(v, Vp { regs, ..pre.vp(v) })
}

/// CPU `cpu` caches a translation of the partition it runs.
pub open spec fn tlb_fill(pre: State, post: State, cpu: CpuId, gfn: Gfn) -> bool {
    let p = pre.running(cpu).partition;
    let e = TlbEntry { partition: p, gfn, mapping: pre.aspace(p)[gfn] };
    &&& pre.cpus.contains_key(cpu)
    &&& pre.aspace(p).contains_key(gfn)
    &&& post == State {
        cpus: pre.cpus.insert(cpu, Cpu { tlb: pre.cpus[cpu].tlb.insert(e), ..pre.cpus[cpu] }),
        ..pre
    }
}

/// CPU `cpu` drops a cached translation.
pub open spec fn tlb_evict(pre: State, post: State, cpu: CpuId, e: TlbEntry) -> bool {
    &&& pre.cpus.contains_key(cpu)
    &&& post == State {
        cpus: pre.cpus.insert(cpu, Cpu { tlb: pre.cpus[cpu].tlb.remove(e), ..pre.cpus[cpu] }),
        ..pre
    }
}

/// hv flushes the translations that CPU `cpu` caches under partition `p` ahead of time, as on an
/// NMI kick.
pub open spec fn flush(pre: State, post: State, cpu: CpuId, p: PartitionId) -> bool {
    let generation = if pre.partitions.contains_key(p) {
        pre.partitions[p].ept_gen
    } else {
        pre.last_gen
    };
    &&& pre.cpus.contains_key(cpu)
    &&& post == State { cpus: pre.cpus.insert(cpu, pre.cpus[cpu].flush(p, generation)), ..pre }
}

/// An IOMMU caches a translation of device domain `d`.
pub open spec fn iotlb_fill(pre: State, post: State, d: DomainId, gfn: Gfn) -> bool {
    let e = IotlbEntry { domain: d, gfn, mapping: pre.domains[d].map[gfn] };
    &&& pre.domains.contains_key(d)
    &&& pre.domains[d].map.contains_key(gfn)
    &&& post == State { iotlb: pre.iotlb.insert(e), ..pre }
}

/// An IOMMU drops a cached translation.
pub open spec fn iotlb_evict(pre: State, post: State, e: IotlbEntry) -> bool {
    post == State { iotlb: pre.iotlb.remove(e), ..pre }
}

/// VP `v` gets pending event `e`.
pub open spec fn pend(s: State, v: VpRef, e: Event) -> State {
    s.with_vp(v, Vp { events: s.vp(v).events.insert(e), ..s.vp(v) })
}

/// A device raises an interrupt through route `r`: it becomes pending at the route's target.
pub open spec fn device_interrupt(pre: State, post: State, r: IrqRoute) -> bool {
    let e = Event { source: IrqSource::Device { device: r.device }, vector: r.vector };
    &&& pre.routes.contains(r)
    &&& pre.has_vp(r.target)
    &&& post == pend(pre, r.target, e)
}

/// An NMI that no hv mailbox explains reaches CPU `cpu`: hv re-injects it into the CPU's root
/// VP as a virtual NMI (§4.3).
pub open spec fn platform_nmi(pre: State, post: State, cpu: CpuId) -> bool {
    let r = VpRef { partition: ROOT, index: cpu };
    &&& pre.cpus.contains_key(cpu)
    &&& post == pend(pre, r, Event { source: IrqSource::Platform, vector: 2 })
}

/// A fixed receive first checks global enable. A software-disabled vLAPIC drops legal vectors
/// (even one already in the IRR), but still records an illegal vector. Its error LVT can raise
/// another fixed interrupt, which cannot change IRR or TMR while software-disabled.
#[verifier::opaque]
pub open spec fn fixed_receipt(x: Vp, vector: u8, level: bool, receipt: Receipt) -> bool {
    let a = apic_of(x);
    if !enabled(x.regs) || (vector >= 16 && !software_enabled(a.ints)) {
        receipt is Dropped
    } else {
        receipt matches Receipt::Fixed { apic } && {
            &&& !software_enabled(a.ints) ==> apic.ints.irr == a.ints.irr && apic.ints.tmr
                == a.ints.tmr
            &&& exists|mid: Apic|
                #![trigger error_allows(a.ints.errors, mid, apic)]
                {
                    &&& receive_fixed(a.ints, mid.ints, vector, level)
                    &&& mid == (Apic { ints: mid.ints, ..a })
                    &&& error_allows(a.ints.errors, mid, apic)
                }
        }
    }
}

pub open spec fn ipi_event(from: VpRef, kind: IpiKind) -> Event {
    let source = IrqSource::Vp { from };
    match kind {
        IpiKind::Fixed { vector } => Event { source, vector: vector as nat },
        IpiKind::Nmi => Event { source, vector: NMI_VECTOR },
        IpiKind::Init => init_event(from),
        IpiKind::Sipi { vector } => sipi_event(from, vector as nat),
    }
}

/// One receiver of an IPI within the running VP's partition. In stage B, a fixed IPI is always
/// edge-triggered and an NMI reaches only targets on the APIC bus. Only stage B sends INIT/SIPI.
pub open spec fn ipi(
    pre: State,
    post: State,
    cpu: CpuId,
    target: VpRef,
    kind: IpiKind,
    receipt: Receipt,
) -> bool {
    let from = pre.running(cpu);
    let x = pre.vp(target);
    &&& pre.cpus.contains_key(cpu)
    &&& target.partition == from.partition
    &&& pre.has_vp(target)
    &&& if pre.partitions[target.partition].apic {
        match kind {
            IpiKind::Fixed { vector } => fixed_receipt(x, vector, false, receipt),
            IpiKind::Nmi if !enabled(x.regs) => receipt is Dropped,
            _ => receipt is Pend,
        }
    } else {
        !(kind is Init || kind is Sipi) && receipt is Pend
    }
    &&& post == pre.with_vp(target, received(x, target, ipi_event(from, kind), receipt))
}

/// Apply the same receipt for an IPI or a VMM assertion. A legal fixed vector acquires the
/// sender's source; any new vector from the error LVT gets the receiver as its source instead.
pub open spec fn received(x: Vp, v: VpRef, e: Event, receipt: Receipt) -> Vp {
    match receipt {
        Receipt::Dropped => x,
        Receipt::Pend => Vp {
            events: if is_signal(e) {
                latch(x.events, e)
            } else {
                x.events.insert(e)
            },
            ..x
        },
        Receipt::Fixed { apic } => {
            let arrived = if 16 <= e.vector <= 255 {
                x.events.insert(e)
            } else {
                x.events
            };
            Vp {
                regs: written_regs(x.regs, apic, base(x.regs), deadline(x.regs), count(x.regs)),
                events: written_events(arrived, apic, v),
                ..x
            }
        },
    }
}

/// Pending events `events` once signal `e` latches, as a processor would take them in order: an
/// INIT drops a latched SIPI, which it would have overtaken, and latches unless one is latched;
/// a SIPI latches unless one is latched, since the first would have started the VP. The VP's
/// next dispatch applies the INIT, then the SIPI if the VP waits for one (docs/abi.md).
pub open spec fn latch(events: Set<Event>, e: Event) -> Set<Event> {
    if crate::exit::is_init(e) {
        let kept = events.filter(|f: Event| !crate::exit::is_sipi(f));
        if exists|f: Event| #[trigger] kept.contains(f) && crate::exit::is_init(f) {
            kept
        } else {
            kept.insert(e)
        }
    } else if exists|f: Event| #[trigger] events.contains(f) && crate::exit::is_sipi(f) {
        events
    } else {
        events.insert(e)
    }
}

/// hv takes free pool frame `f` for metadata of partition `p`, as a hypercall on `p` needs it.
pub open spec fn pool_take(pre: State, post: State, p: PartitionId, f: Frame) -> bool {
    &&& pre.partitions.contains_key(p)
    &&& pre.frames.contains_key(f)
    &&& pre.frames[f] == (FrameState::HvPool { user: None })
    &&& post == State { frames: pre.frames.insert(f, FrameState::HvPool { user: Some(p) }), ..pre }
}

/// hv returns metadata frame `f` to the free pool.
pub open spec fn pool_release(pre: State, post: State, f: Frame) -> bool {
    &&& pre.frames.contains_key(f)
    &&& pre.frames[f] is HvPool
    &&& post == State { frames: pre.frames.insert(f, FrameState::HvPool { user: None }), ..pre }
}

/// hv gives partition `p` its next generation and has the CPUs running it flush, as after it
/// retypes the root's identity EPT on the root's MTRR writes. Nothing else changes, so the
/// invalidation is superfluous but harmless when no translation changed.
pub open spec fn invalidate(pre: State, post: State, p: PartitionId) -> bool {
    &&& pre.partitions.contains_key(p)
    &&& post == pre.shrunk(p, pre.aspace(p))
}

/// `post` is `pre` once hv has taken pool frames for metadata and returned some, as its handlers
/// do while they run: only pool frames change, between free and holding the metadata of a live
/// partition. Such moves are runs of `pool_take` and `pool_release` steps
/// (`proofs::lemma_pool_moves_run`).
pub open spec fn pool_moves(pre: State, post: State) -> bool {
    &&& post == State { frames: post.frames, ..pre }
    &&& post.frames.dom() == pre.frames.dom()
    &&& forall|f: Frame| #[trigger]
        post.frames.contains_key(f) && post.frames[f] != pre.frames[f] ==> {
            &&& pre.frames[f] is HvPool
            &&& match post.frames[f] {
                FrameState::HvPool { user: Some(p) } => pre.partitions.contains_key(p),
                FrameState::HvPool { user: None } => true,
                _ => false,
            }
        }
}

/// The frames that pool moves from `pre` to `post` change.
pub open spec fn moved(pre: State, post: State) -> Set<Frame> {
    pre.frames.dom().filter(|f: Frame| post.frames[f] != pre.frames[f])
}

/// `post` is `pre` once the CPUs' and IOMMUs' caches have settled, as they do while a call runs
/// on one CPU and the others keep running: they cache and drop translations, and they flush when
/// hv kicks them or before they enter a partition whose generation they're behind on (§4.5).
/// Only the TLBs, the flushed generations, and the IOTLBs change, every CPU keeps its mode, and
/// the caches are as safe as the invariant requires (`inv_tlbs`, T4). hv's shootdown protocol
/// proves that of the caches it returns with; the model's own effects are one such state
/// (`proofs::lemma_caches_settle_refl`).
pub open spec fn caches_settle(pre: State, post: State) -> bool {
    &&& post == State { cpus: post.cpus, iotlb: post.iotlb, ..pre }
    &&& post.cpus.dom() == pre.cpus.dom()
    &&& forall|c: CpuId| #[trigger]
        post.cpus.contains_key(c) ==> post.cpus[c].mode == pre.cpus[c].mode
    &&& inv_tlbs(post)
}

/// `actual` is `view` once the other CPUs have run while CPU `cpu` makes a call under hv's lock,
/// which serializes every partition, memory, and VP call but DispatchVp (v0's one lock, an owner
/// decision). Meanwhile they dispatch idle child VPs, run them and their root VPs, take exits,
/// inject events, and cache and flush translations, and devices and IPIs make interrupts
/// pending. So only the VPs' run states, registers, activities, and pending events, the CPUs,
/// and the IOTLBs change, and only for VPs that can run (`vps_run`). If `cpu` is one of the
/// state's CPUs, as a hypercall's is (`hypercall::hypercall`), it keeps its mode, and no other CPU
/// runs its root VP, which is in the call, or the VP that it runs (after DispatchVp, the child VP
/// that it entered). So both keep their run states, registers, activities, and window requests,
/// and their pending events, though IPIs and devices can add more: the child keeps the VMM's
/// inputs, and the event that DispatchVp queued. The invariant holds of `actual`, as the implementation's protocols
/// prove of the state at the call's linearization point. Settling caches is a special case
/// (`proofs::lemma_caches_settle_runs`).
pub open spec fn runs_settle(view: State, actual: State, cpu: CpuId) -> bool {
    let r = VpRef { partition: ROOT, index: cpu };
    &&& actual == State {
        partitions: actual.partitions,
        cpus: actual.cpus,
        iotlb: actual.iotlb,
        ..view
    }
    &&& actual.partitions.dom() == view.partitions.dom()
    &&& forall|p: PartitionId|
        #![trigger actual.partitions[p]]
        actual.partitions.contains_key(p) ==> vps_run(view.partitions[p], actual.partitions[p])
    &&& actual.cpus.dom() == view.cpus.dom()
    &&& view.cpus.contains_key(cpu) ==> {
        &&& actual.cpus[cpu].mode == view.cpus[cpu].mode
        &&& vp_kept(view, actual, r)
        &&& vp_kept(view, actual, view.running(cpu))
    }
    &&& inv(actual)
}

/// `actual` is `view` once the other CPUs have run (`runs_settle`), where they changed only the VPs
/// that CPUs other than `cpu` run in `actual`, and `view` keeps the invariant: `view` lags behind
/// `actual` only in those VPs, as the components' view of a call that found its VP running on
/// another CPU lags behind the state that the call took effect in. Such runs reverse: `view` is
/// `actual` once the other CPUs have run too (`proofs::reverse::lemma_runs_lag`), the direction of
/// T7's last step (`theorems::t7_hypercall_correctness`). It's opaque, so that the contracts that
/// carry it don't unfold `runs_settle` or the invariant.
#[verifier::opaque]
pub open spec fn runs_lag(view: State, actual: State, cpu: CpuId) -> bool {
    &&& runs_settle(view, actual, cpu)
    &&& inv(view)
    &&& forall|p: PartitionId, i: VpIndex|
        #![trigger actual.partitions[p].vps[i]]
        actual.partitions.contains_key(p) && actual.partitions[p].vps.contains_key(i)
            && actual.partitions[p].vps[i] != view.partitions[p].vps[i] ==> {
            let run = actual.partitions[p].vps[i].run;
            run is Running && run->cpu != cpu
        }
}

/// VP `v` keeps its run state, registers, activity, and window request from `view` to `actual`,
/// and its pending events, though more can become pending.
pub open spec fn vp_kept(view: State, actual: State, v: VpRef) -> bool {
    &&& actual.vp(v).run == view.vp(v).run
    &&& actual.vp(v).regs == view.vp(v).regs
    &&& actual.vp(v).activity == view.vp(v).activity
    &&& actual.vp(v).window == view.vp(v).window
    &&& view.vp(v).events.subset_of(actual.vp(v).events)
}

/// Partition `b` is `a` with only its VPs' run states, registers, activities, window requests, and
/// pending events changed, and only as far as they can run (the other CPUs' dispatches set a VP's
/// window request, and its returns clear it), and, where hv keeps the partition's hypercall page
/// (`exit::keeps_page`), the page's MSRs, which a running VP's WRMSR writes (`exit::page_access`),
/// and where it keeps the reference TSC page (`exit::time::keeps_tsc_page`), that page's MSR
/// (`exit::time::time_access`). The partition's MSR policy stays, so whether hv keeps them does
/// too. In a partition being set up, no VP runs, since DispatchVp needs a finalized partition and
/// the calls that change its VPs take hv's lock, so its VPs stay as they are. (v0 assigns no
/// devices to children, so no device interrupt reaches them either.) Likewise, an idle VP that a
/// triple fault shut down can't be dispatched, and only the model's `Call::SetVpState` that sets
/// its activity, as SET_VP_REGISTERS writing the internal activity state decodes, revives it, under
/// the lock (SET_VP_STATE keeps the activity). Until then, only IPIs from its partition's running
/// VPs reach it (`shut_run`). hv's VP directory keeps such a VP in a status of its own, which
/// DispatchVp refuses without touching the VP.
pub open spec fn vps_run(a: Partition, b: Partition) -> bool {
    &&& b == Partition { vps: b.vps, hypercall_page: b.hypercall_page, ..a }
    &&& !crate::exit::keeps_page(a) ==> b.hypercall_page == (HypercallPage {
        reference_tsc: b.hypercall_page.reference_tsc,
        ..a.hypercall_page
    })
    &&& !crate::exit::time::keeps_tsc_page(a) ==> b.hypercall_page.reference_tsc
        == a.hypercall_page.reference_tsc
    &&& b.vps.dom() == a.vps.dom()
    &&& forall|i: VpIndex|
        #![trigger b.vps[i]]
        b.vps.contains_key(i) ==> b.vps[i] == Vp {
            run: b.vps[i].run,
            regs: b.vps[i].regs,
            activity: b.vps[i].activity,
            events: b.vps[i].events,
            window: b.vps[i].window,
            ..a.vps[i]
        }
    &&& a.phase is Setup ==> b.vps == a.vps
    &&& forall|i: VpIndex|
        #![trigger b.vps[i]]
        b.vps.contains_key(i) && a.vps[i].run is Idle && a.vps[i].activity is Shutdown ==> shut_run(
            a.apic,
            a.vps[i],
            b.vps[i],
        )
}

/// Idle VP `x`, which a triple fault shut down, is `y` once the other CPUs have run, in a stage B
/// partition if `apic`: it keeps its run state, its activity, and its window request, and only the
/// IPIs of its partition's running VPs reach it. In a stage A partition, they only add pending
/// events, so it keeps its registers too. In a stage B one, they reach its vLAPIC, whose
/// registers (`abi::apic::vlapic_names`) they may change, while its other registers stay. They
/// add pending events there too, since a receipt sets IRR bits and clears none
/// (`proofs::lemma_fixed_irr`), and one event may go: an INIT that latches drops a latched SIPI,
/// which it would have overtaken (`latch`). None that they add is the PIC's: only DispatchVp's input
/// makes one pending, which a shut-down VP doesn't take (`hypercall::vp::input_events`), and only
/// an `Untake` puts one back, at the VP that a CPU runs (`exit::untake`), which an idle VP isn't.
pub open spec fn shut_run(apic: bool, x: Vp, y: Vp) -> bool {
    if apic {
        &&& y == Vp { regs: y.regs, events: y.events, ..x }
        &&& y.regs.remove_keys(vlapic_names()) == x.regs.remove_keys(vlapic_names())
        &&& forall|e: Event| #[trigger] x.events.contains(e) && !is_sipi(e) ==> y.events.contains(e)
        &&& forall|e: Event| #[trigger]
            y.events.contains(e) && e.source is Pic ==> x.events.contains(e)
    } else {
        &&& y == Vp { events: y.events, ..x }
        &&& x.events.subset_of(y.events)
    }
}

} // verus!
