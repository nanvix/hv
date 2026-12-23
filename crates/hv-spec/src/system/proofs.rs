// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;
use crate::intercepts::*;
use crate::invariant::*;

pub mod elsewhere;

verus! {

/// The initial states satisfy the invariant.
pub proof fn lemma_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
    // The boot preconditions are part of `init`.
    assert(inv_platform(s));
    // The root's VPs, one per CPU, run on their CPUs.
    assert(inv_root(s));
    // The root, the only partition, is stage A.
    assert(inv_stages(s));
    // No frame is shared or in the pool, and no VP has a run page.
    assert(inv_frames(s));
    // There are no children.
    assert(inv_children(s));
    assert(inv_policies(s));
    // The only domain is the root's identity domain, and every device uses it.
    assert(inv_domains(s));
    // Every CPU runs its root VP.
    assert(inv_vps(s));
    // There are no routes and no pending events.
    assert(inv_interrupts(s));
    assert(inv_pic(s)) by {
        reveal(pics_alone);
    }
    // Nothing is cached or flushed yet.
    assert(inv_tlbs(s));
}

/// Whatever the platform's topology, the CPUs that run guests can be one thread per core, as
/// `threads` requires while SMT is off: the first thread of each core (`first_threads`), with the
/// CPUs that run children among them. `cores` maps each core's other threads, the siblings that hv
/// parks, to their core too, and they stay CPUs of the model.
pub proof fn lemma_threads(p: Platform)
    requires
        p.child_cpus.subset_of(p.guest_cpus),
        p.guest_cpus.subset_of(first_threads(p.cores)),
    ensures
        threads(p),
{
    reveal(threads);
    assert forall|c1: CpuId, c2: CpuId|
        #![trigger p.cores[c1], p.cores[c2]]
        p.guest_cpus.contains(c1) && p.guest_cpus.contains(c2) && p.cores.contains_key(c1)
            && p.cores.contains_key(c2) && p.cores[c1] == p.cores[c2] implies c1 == c2 by {
        assert(first_threads(p.cores).contains(c1));
        assert(first_threads(p.cores).contains(c2));
    }
}

/// The model has initial states, so the invariant isn't vacuous: here, two CPUs, an hv frame, a
/// root frame, and a device, on a locked platform with SMT off, where the CPUs are the two threads
/// of one core, and only the first runs guests, as hv parks the other.
pub proof fn lemma_init_exists()
    ensures
        exists|s: State| init(s),
{
    let cpu: CpuId = 0;
    let sibling: CpuId = 1;
    let core: nat = 0;
    let hv_frame: Frame = 0;
    let root_frame: Frame = 1;
    let device: DeviceId = 0;
    let frames = map![hv_frame => FrameState::Hv, root_frame => FrameState::Root];
    let vp = Vp {
        run: RunState::Running { cpu },
        activity: Activity::Active,
        regs: Map::empty(),
        events: Set::empty(),
        cpuid: Map::empty(),
        run_page: Set::empty(),
        window: false,
    };
    let parked = Vp { run: RunState::Running { cpu: sibling }, ..vp };
    let root = Partition {
        phase: Phase::Finalized,
        props: crate::hypercall::partition::default_props(),
        policy: Policy { msrs: Set::empty() },
        hypercall_policy: Set::empty(),
        hypercall_page: HypercallPage { guest_os_id: 0, msr: 0, reference_tsc: 0 },
        stale: Set::empty(),
        flushes: Map::empty(),
        aspace: root_identity(frames, Perms::all()),
        large: Set::empty(),
        vps: map![cpu => vp, sibling => parked],
        ept_gen: 0,
        apic: false,
    };
    let domain = Domain { owner: ROOT, map: root_identity(frames, Perms::dma()) };
    // The strictest intercepts: hv contains every MSR access, and the platform has no sleep
    // register, no SMI command port, and no IOMMU that is a PCI function.
    let intercepts = RootIntercepts {
        msrs: Seq::empty(),
        msr_default: MsrHandling::Contained,
        cr4_owned: CR4_CONFINED,
        cr0_clear: CR0_CONFINED,
        efer_owned: EFER_CONFINED,
        vmx: Answer::Ud,
        getsec: Answer::Ud,
        svm: Answer::Ud,
        invd: Answer::Wbinvd,
        pm1: Seq::empty(),
        pm1_only: true,
        smi_cmd: 0,
        s4bios_req: 0,
        smi: None,
        iommus: Seq::empty(),
        hidden: Seq::empty(),
    };
    let idle = Cpu { mode: CpuMode::Root, flushed: Map::empty(), tlb: Set::empty() };
    let s = State {
        frames,
        partitions: map![ROOT => root],
        domains: map![ROOT_DOMAIN => domain],
        devices: map![device => ROOT_DOMAIN],
        routes: Set::empty(),
        cpus: map![cpu => idle, sibling => idle],
        iotlb: Set::empty(),
        last_gen: 0,
        platform: Platform {
            locked: true,
            smt: false,
            cores: map![cpu => core, sibling => core],
            guest_cpus: set![cpu],
            tsc_frequency: 1_000_000_000,
            partition_cap: 256,
            enterable: ISet::empty(),
            child_cpus: Set::empty(),
            backend: Backend::Vmx,
            root_intercepts: intercepts,
            ecam: None,
            ones: None,
            fast_paths: 0,
            apic: false,
        },
    };
    assert(first_threads(s.platform.cores).contains(cpu));
    lemma_threads(s.platform);
    assert(CR4_CONFINED & CR4_CONFINED == CR4_CONFINED) by (compute);
    assert(CR0_CONFINED & CR0_CONFINED == CR0_CONFINED) by (compute);
    reveal(confines);
    assert(confines(intercepts, Backend::Vmx));
    vstd::arithmetic::power2::lemma_pow2_pos(crate::hypercall::fast_path::count());
    assert(frames.dom().filter(|f: Frame| frames[f].root_accessible()) =~= set![root_frame]);
    assert(s.partitions.dom() =~= set![ROOT]);
    assert(s.domains.dom() =~= set![ROOT_DOMAIN]);
    assert(root.vps.dom() =~= s.cpus.dom());
    assert(init(s));
}

/// Every step preserves the invariant.
pub proof fn lemma_next(pre: State, post: State, step: Step)
    requires
        inv(pre),
        next(pre, post, step),
    ensures
        inv(post),
{
    match step {
        Step::Hypercall { cpu, call, outcome, len } => hypercall::proofs::lemma_hypercall(
            pre,
            post,
            cpu,
            call,
            outcome,
            len,
        ),
        Step::InterruptVisit { vp, take, .. } => {
            if let Some((vector, receipt)) = take {
                env::proofs::lemma_received(
                    pre,
                    vp,
                    Event { source: IrqSource::Vmm, vector },
                    receipt,
                );
            }
        },
        Step::InterruptReturn { cpu, outcome, len, .. } => {
            hypercall::proofs::lemma_returned(pre, cpu, outcome, len);
        },
        Step::Exit { cpu, exit, info } => exit::proofs::lemma_exit(pre, post, cpu, exit, info),
        Step::Inject { cpu, event } => exit::proofs::lemma_inject(pre, post, cpu, event),
        Step::Expire { vp, apic, deadline, count } => exit::proofs::lemma_expire(
            pre,
            post,
            vp,
            apic,
            deadline,
            count,
        ),
        Step::Untake { cpu, event } => exit::proofs::lemma_untake(pre, post, cpu, event),
        Step::Run { cpu, regs } => env::proofs::lemma_run(pre, post, cpu, regs),
        Step::TlbFill { cpu, gfn } => env::proofs::lemma_tlb_fill(pre, post, cpu, gfn),
        Step::TlbEvict { cpu, tlb_entry } => env::proofs::lemma_tlb_evict(
            pre,
            post,
            cpu,
            tlb_entry,
        ),
        Step::Flush { cpu, partition } => env::proofs::lemma_flush(pre, post, cpu, partition),
        Step::IotlbFill { domain, gfn } => env::proofs::lemma_iotlb_fill(pre, post, domain, gfn),
        Step::IotlbEvict { iotlb_entry } => env::proofs::lemma_iotlb_evict(pre, post, iotlb_entry),
        Step::DeviceInterrupt { route } => env::proofs::lemma_device_interrupt(pre, post, route),
        Step::PlatformNmi { cpu } => env::proofs::lemma_platform_nmi(pre, post, cpu),
        Step::Ipi { cpu, target, kind, receipt } => env::proofs::lemma_ipi(
            pre,
            post,
            cpu,
            target,
            kind,
            receipt,
        ),
        Step::PoolTake { partition, frame } => env::proofs::lemma_pool_take(
            pre,
            post,
            partition,
            frame,
        ),
        Step::PoolRelease { frame } => env::proofs::lemma_pool_release(pre, post, frame),
        Step::Invalidate { partition } => env::proofs::lemma_invalidate(pre, post, partition),
    }
}

/// Every run of steps preserves the invariant.
pub proof fn lemma_runs_inv(s: State, steps: Seq<Step>, t: State)
    requires
        inv(s),
        runs(s, steps, t),
    ensures
        inv(t),
    decreases steps.len(),
{
    if steps.len() > 0 {
        let mid = choose|mid: State| #[trigger]
            next(s, mid, steps[0]) && runs(mid, steps.drop_first(), t);
        lemma_next(s, mid, steps[0]);
        lemma_runs_inv(mid, steps.drop_first(), t);
    }
}

} // verus!
