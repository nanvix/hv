// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The top-level theorems (§6.2), stated over the abstract model.
//!
//! T1–T5 and T10 are predicates over a state, and the invariant implies them; T4's reuse rule
//! relates the states before and after a step. T6 relates two runs of the step relation. T7 and
//! T8 are obligations of the implementation crates, stated against this model and hv-hwspec. T9,
//! panic and UB freedom, is a property of hv's code rather than of any state, so it has no
//! predicate here: Verus proves the absence of arithmetic overflow, out-of-bounds accesses,
//! failed assertions, and reachable panics in every verified crate (a panic's specification
//! requires that it be unreachable), and trusted functions state whether they may unwind
//! (`no_unwind`). UB can come only from `unsafe` code: the trusted code listed in docs/TRUSTED.md,
//! and calls to `unsafe` functions, whose callers must meet the safety obligations that their
//! documentation states. Verus doesn't check those obligations, even for a function that it
//! verifies, such as hv-vmx's `run`, so review does. `cargo xtask verify` and the trust report
//! check the rest in CI.
//! docs/theorem-coverage.md says how far each theorem's proof reaches hv's code.
use vstd::prelude::*;

use crate::env::{caches_settle, pool_moves, runs_settle};
use crate::hypercall::*;
use crate::intercepts::confines;
use crate::invariant::*;
use crate::prim::*;
use crate::state::*;
use crate::system::*;

pub mod proofs;

verus! {

/// T1, child memory isolation: no frame is ever reachable by two different children, from a CPU
/// or by DMA.
pub open spec fn t1_child_memory_isolation(s: State) -> bool {
    forall|p: PartitionId, q: PartitionId, f: Frame|
        #![trigger s.reaches(p, f), s.reaches(q, f)]
        s.is_child(p) && s.is_child(q) && p != q && s.reaches(p, f) ==> !s.reaches(q, f)
}

/// T2, hv integrity: no address space (EPT) or device domain (IOMMU) translates to an
/// hv-owned frame.
pub open spec fn t2_hv_integrity(s: State) -> bool {
    &&& forall|p: PartitionId, g: Gfn|
        #![trigger s.aspace(p)[g]]
        s.partitions.contains_key(p) && s.aspace(p).contains_key(g) ==> !s.hv_owned(
            s.aspace(p)[g].frame,
        )
    &&& forall|d: DomainId, g: Gfn|
        #![trigger s.domains[d].map[g]]
        s.domains.contains_key(d) && s.domains[d].map.contains_key(g) ==> !s.hv_owned(
            s.domains[d].map[g].frame,
        )
}

/// The frames the root may reach (T3): root-owned or shared frames, and the `Reserved` ones,
/// which are the permitted MMIO and the firmware-reserved ranges designated root-accessible (ACPI
/// tables, RMRRs). Never hv's frames or its pool. The frame table makes the designation: hv passes
/// the permitted ranges through as `Reserved`, and the ranges and MMIO it keeps, such as the IOMMU
/// registers, are `Hv`.
pub open spec fn root_may_reach(s: State, f: Frame) -> bool {
    s.frames.contains_key(f) && match s.frames[f] {
        FrameState::Root | FrameState::Shared { .. } | FrameState::Reserved => true,
        FrameState::Hv | FrameState::HvPool { .. } => false,
    }
}

/// T3, root confinement, for the CPU view and the DMA view alike: every translation of the
/// root's address space (its identity EPT) and every translation of its device domains (VT-d)
/// reaches a frame the root may reach. Its devices may reach frames mapped into children, since
/// child RAM stays in the root's identity domain: children trust the root. The ECAM pages of the
/// PCI functions that hv hides, the IOMMUs' among them, are hv's, and the root's space maps their
/// addresses, if at all, only to the frame of all ones, read-only. And the root's intercepts keep
/// it from reaching past them through the processor and the platform (`intercepts::confines`): no
/// MSR, control register, instruction, configuration access, or sleep request of the root's moves
/// its APIC, changes memory types or how memory decodes, reaches the VMX, SMX, or SVM state that
/// hv owns or the configuration space of an IOMMU that hv owns, points the processor at memory
/// outside its address space, starts a processor outside hv's control, or resumes the platform
/// without hv.
pub open spec fn t3_root_confinement(s: State) -> bool {
    &&& forall|g: Gfn| #[trigger]
        s.aspace(ROOT).contains_key(g) ==> root_may_reach(s, s.aspace(ROOT)[g].frame)
    &&& forall|d: DomainId, g: Gfn|
        #![trigger s.domains[d].map.contains_key(g)]
        s.domains.contains_key(d) && s.domains[d].owner == ROOT && s.domains[d].map.contains_key(g)
            ==> root_may_reach(s, s.domains[d].map[g].frame)
    &&& forall|f: Frame| #[trigger]
        hidden_pages(s.platform).contains(f) ==> {
            &&& s.frames.contains_key(f)
            &&& s.frames[f] is Hv
            &&& s.aspace(ROOT).contains_key(f) ==> (s.platform.ones matches Some(o) && s.aspace(
                ROOT,
            )[f] == (Mapping { frame: o, perms: Perms::read_only() }))
        }
    &&& confines(s.platform.root_intercepts, s.platform.backend)
}

/// T4, unmap/TLB safety: once an unmap returns (or any call that removes translations or
/// rights), no CPU and no IOTLB can use a stale translation. A CPU uses the translations it caches
/// under the partition it runs, and those are current. It may still cache stale translations of a
/// partition it doesn't run, but only while its flushed generation is behind, so it flushes them
/// before it runs that partition again: the lazy flush of §4.5. Every transition is atomic, so
/// this holds whenever a call returns. `t4_tag_reuse` completes T4 with the rule for reusing tags.
pub open spec fn t4_tlb_safety(s: State) -> bool {
    &&& forall|c: CpuId, e: TlbEntry|
        s.cpus.contains_key(c) && #[trigger] s.cpus[c].tlb.contains(e) && e.partition == s.running(
            c,
        ).partition ==> s.tlb_current(e)
    &&& forall|c: CpuId, e: TlbEntry|
        s.cpus.contains_key(c) && #[trigger] s.cpus[c].tlb.contains(e) && !s.tlb_current(e)
            && s.partitions.contains_key(e.partition) ==> s.cpus[c].flushed_gen(e.partition)
            < s.partitions[e.partition].ept_gen
    &&& forall|e: IotlbEntry| #[trigger] s.iotlb.contains(e) ==> s.iotlb_current(e)
}

/// T4's tag reuse, over a step from `pre` to `post`: a partition that the step creates gets an
/// identifier under which no CPU caches translations. Identifiers stand for the hardware tags of
/// a partition's translations (`TlbEntry`), so hv reuses an EPT root or a VPID only after every
/// CPU has invalidated what it cached under it.
pub open spec fn t4_tag_reuse(pre: State, post: State) -> bool {
    forall|p: PartitionId, c: CpuId, e: TlbEntry|
        #![trigger post.partitions.contains_key(p), pre.cpus[c].tlb.contains(e)]
        {
            &&& !pre.partitions.contains_key(p)
            &&& post.partitions.contains_key(p)
            &&& pre.cpus.contains_key(c)
            &&& pre.cpus[c].tlb.contains(e)
        } ==> e.partition != p
}

/// T5, interrupt isolation: a VP only receives interrupts from its own partition, its VMM, or
/// its partition's devices (and the root also from the platform), and interrupt routes deliver
/// a device's interrupts only to its own partition's VPs.
pub open spec fn t5_interrupt_isolation(s: State) -> bool {
    &&& forall|v: VpRef, e: Event|
        s.has_vp(v) && #[trigger] s.vp(v).events.contains(e) ==> s.permitted_source(v, e.source)
    &&& forall|r: IrqRoute| #[trigger]
        s.routes.contains(r) ==> s.devices.contains_key(r.device) && s.device_owner(r.device)
            == r.target.partition
}

/// What child `p` can observe of a state, its view (T6). Its partition, if it exists: its VPs,
/// with their architectural state, activities, run states, pending events, CPUID tables, and run
/// pages; its address space, which maps the frames that it reaches; and its phase, properties,
/// and MSR policy. Its EPT generation is left out, since it's a counter of hv's that it can't
/// read. Also the CPUs that run its VPs, with their modes; its device domains, which map the
/// frames that its devices reach, and the devices that use them; the interrupt routes to its VPs;
/// and the platform. The model leaves memory contents out, and `p` reads only the frames that its
/// address space and domains map (T1, T10). Nor are the caches part of the view: T4 keeps current
/// every translation that a CPU running `p` or a device uses, so through them `p` reaches exactly
/// what its address space and domains map.
pub struct View {
    pub partition: Option<Partition>,
    pub cpus: Map<CpuId, CpuMode>,
    pub domains: Map<DomainId, Domain>,
    pub devices: Map<DeviceId, DomainId>,
    pub routes: Set<IrqRoute>,
    pub platform: Platform,
}

/// CPU `c` runs a VP of partition `p`.
pub open spec fn runs_vp_of(s: State, c: CpuId, p: PartitionId) -> bool {
    s.cpus.contains_key(c) && s.cpus[c].mode is Child && s.cpus[c].mode->vp.partition == p
}

/// Domain `d` is one of partition `p`'s device domains.
pub open spec fn domain_of(s: State, d: DomainId, p: PartitionId) -> bool {
    s.domains.contains_key(d) && s.domains[d].owner == p
}

/// Child `p`'s view of `s`.
pub open spec fn observe(s: State, p: PartitionId) -> View {
    View {
        partition: if s.partitions.contains_key(p) {
            Some(Partition { ept_gen: 0, ..s.partitions[p] })
        } else {
            None
        },
        cpus: Map::new(
            s.cpus.dom().filter(|c: CpuId| runs_vp_of(s, c, p)),
            |c: CpuId| s.cpus[c].mode,
        ),
        domains: Map::new(
            s.domains.dom().filter(|d: DomainId| domain_of(s, d, p)),
            |d: DomainId| s.domains[d],
        ),
        devices: Map::new(
            s.devices.dom().filter(|dev: DeviceId| domain_of(s, s.devices[dev], p)),
            |dev: DeviceId| s.devices[dev],
        ),
        routes: s.routes.filter(|r: IrqRoute| r.target.partition == p),
        platform: s.platform,
    }
}

/// Simple call `call` names partition `p` or one of its VPs.
pub open spec fn names(call: Call, p: PartitionId) -> bool {
    match call {
        Call::DeletePartition { partition } => partition == p,
        Call::GetProperty { partition, .. } => partition == p,
        Call::SetProperty { partition, .. } => partition == p,
        Call::SetMsrPolicy { partition, .. } => partition == p,
        Call::SetHypercallPolicy { partition, .. } => partition == p,
        Call::FinalizePartition { partition } => partition == p,
        Call::CreateVp { vp, .. } => vp.partition == p,
        Call::DeleteVp { vp } => vp.partition == p,
        Call::DispatchVp { vp, .. } => vp.partition == p,
        Call::GetVpState { vp, .. } => vp.partition == p,
        Call::SetVpState { vp, .. } => vp.partition == p,
        Call::SetVpCpuid { vp, .. } => vp.partition == p,
        Call::TranslateGva { vp, .. } => vp.partition == p,
        Call::AssertInterrupt { vp, .. } => vp.partition == p,
        Call::AssertVirtualInterrupt { partition, .. } => partition == p,
        Call::Stats { scope } => match scope {
            StatsScope::Hv => false,
            StatsScope::Partition { partition } => partition == p,
            StatsScope::Vp { vp } => vp.partition == p,
            StatsScope::Exits => false,
            StatsScope::Frames => false,
        },
        _ => false,
    }
}

/// Rep `r` names partition `p`.
pub open spec fn rep_names(r: Rep, p: PartitionId) -> bool {
    match r {
        Rep::MapGpa { partition, .. } => partition == p,
        Rep::UnmapGpa { partition, .. } => partition == p,
        Rep::ProtectGpa { partition, .. } => partition == p,
        Rep::QueryGpa { partition, .. } => partition == p,
        _ => false,
    }
}

/// Hypercall `call`, which returns `outcome`, acts on partition `p`'s behalf: it names `p` or one
/// of its VPs, or one of its reps names `p`, or it creates `p`.
pub open spec fn on_behalf(call: Hypercall, outcome: Outcome, p: PartitionId) -> bool {
    match call {
        Hypercall::Simple { call } => names(call, p) || (call is CreatePartition && outcome.out
            == seq![Output::Partition { id: p }]),
        Hypercall::Rep { reps, .. } => exists|i: int|
            0 <= i < reps.len() && #[trigger] rep_names(reps[i], p),
        Hypercall::Malformed { .. } => false,
    }
}

/// Step `step` from `s` is one that child `p` takes part in: one of its VPs runs, takes an exit,
/// has an event injected, made pending, or put back, or has its timer expire, or the root makes a
/// hypercall on its behalf. Every other step leaves `p`'s view as it is
/// (`proofs::t6::view::lemma_unobserved`): the steps of other partitions' VPs, hypercalls on their
/// behalf, the caches' steps, invalidations, and pool moves.
pub open spec fn observed(s: State, step: Step, p: PartitionId) -> bool {
    match step {
        Step::Hypercall { call, outcome, .. } => on_behalf(call, outcome, p),
        Step::Exit { cpu, .. } => s.running(cpu).partition == p,
        Step::Inject { cpu, .. } => s.running(cpu).partition == p,
        Step::Expire { vp, .. } | Step::InterruptVisit { vp, .. } => vp.partition == p,
        Step::Untake { cpu, .. } => s.running(cpu).partition == p,
        Step::Run { cpu, .. } => s.running(cpu).partition == p,
        Step::DeviceInterrupt { route } => route.target.partition == p,
        Step::Ipi { target, .. } => target.partition == p,
        _ => false,
    }
}

/// Partition `part` with its registers erased: its VPs', the synthetic MSRs that the TLFS keeps for
/// the partition as a whole (`HypercallPage`), and the remote flushes' marks and waits, which its
/// VPs' calls set from their registers.
pub open spec fn erase_regs(part: Partition) -> Partition {
    Partition {
        vps: Map::new(part.vps.dom(), |i: VpIndex| Vp { regs: Map::empty(), ..part.vps[i] }),
        hypercall_page: HypercallPage { guest_os_id: 0, msr: 0, reference_tsc: 0 },
        stale: Set::empty(),
        flushes: Map::empty(),
        ..part
    }
}

/// `s` with the registers of every partition other than `p` erased.
pub open spec fn erase_foreign_regs(s: State, p: PartitionId) -> State {
    State {
        partitions: Map::new(
            s.partitions.dom(),
            |q: PartitionId|
                if q == p {
                    s.partitions[q]
                } else {
                    erase_regs(s.partitions[q])
                },
        ),
        ..s
    }
}

/// T6, CPU-state isolation: a child can't observe another partition's register state, across
/// world switches or otherwise. What child `p` observes is its view (`observe`): its VPs'
/// architectural state, activities, run states, and pending events, the frames that it reaches,
/// the CPUs that run its VPs, and its interrupt routes; and its VMM, the root, gets what hv
/// returns for calls on its behalf (`t6_returned`, `t6_scan_returned`). Three facts make up T6.
/// - Every step acts alike on states that `p` can't tell apart: from two states with the same
///   view, the same step leads to states with the same view (this predicate).
/// - Every step that `p` doesn't take part in keeps its view (`t6_unobserved`, `observed`): the
///   steps of other partitions' VPs, the root's calls on their behalf, and the caches'. Their
///   choices may depend on anything, other partitions' registers included, without `p` seeing.
/// - What hv returns for a call on `p`'s behalf doesn't depend on other partitions' registers
///   (`t6_returned`), and what a finalized AssertVirtualInterrupt's return carries depends only on
///   `p`'s membership when the scan starts, and on its VPs as its visits hold them, one at a time
///   (`t6_scan_returned`).
///
/// Together: two runs from states that `p` can't tell apart, which take the same steps that `p`
/// takes part in, end in states that `p` can't tell apart, whatever other partitions do
/// meanwhile. Other partitions' registers reach `p` only through the root's deliberate actions,
/// as every child's VMM. The choices in the steps that `p` takes part in are the hardware's and
/// hv's, and that they depend only on `p`'s view and the step's inputs is the implementation's
/// part: world-switch's register split for guest execution (a VP runs on its own registers),
/// and, for hv's own choices (the event to inject, where a rep call stops, the identifier of a
/// new partition), lemmas in the crates that make them. The pool, the identifier table, the frame
/// table, and the frames of VPs' run pages are resource channels that the root's calls drive:
/// through them, its calls on one partition's behalf can change the outcomes of its calls on
/// another's. They carry only the root's decisions, never register state, and lie outside T6,
/// like timing. The model covers architectural state; against microarchitectural channels, SMT
/// stays off unless enabled explicitly (`Platform::smt`), so partitions never run at once on two
/// threads of one core, and with SMT on, the root's core scheduling separates them instead, with
/// a cookie for each partition's VMM, which leaves gaps (docs/threat-model.md).
pub open spec fn t6_cpu_state_isolation(
    p: PartitionId,
    s1: State,
    s2: State,
    step: Step,
    t1: State,
    t2: State,
) -> bool {
    p != ROOT && inv(s1) && inv(s2) && observe(s1, p) == observe(s2, p) && next(s1, t1, step)
        && next(s2, t2, step) ==> observe(t1, p) == observe(t2, p)
}

/// T6, for the steps that child `p` doesn't take part in: they keep its view.
pub open spec fn t6_unobserved(p: PartitionId, s: State, step: Step, t: State) -> bool {
    p != ROOT && inv(s) && next(s, t, step) && !observed(s, step, p) ==> observe(t, p) == observe(
        s,
        p,
    )
}

/// What hv returns for simple call `call` is alike in `s1` and `s2`: the call is valid in both or
/// in neither, a valid one with the same outputs, and the same statuses explain its failure, on
/// every CPU (`unavailable`).
pub open spec fn returns_alike(s1: State, s2: State, call: Call) -> bool {
    &&& valid(s1, call) == valid(s2, call)
    &&& valid(s1, call) ==> forall|out: Output| #[trigger]
        output(s1, call, out) == output(s2, call, out)
    &&& forall|code: nat| #[trigger] explains(s1, call, code) == explains(s2, call, code)
    &&& forall|cpu: CpuId, code: nat| #[trigger]
        unavailable(s1, cpu, call, code) == unavailable(s2, cpu, call, code)
}

/// What hv returns for rep `r` is alike in `s1` and `s2`.
pub open spec fn rep_returns_alike(s1: State, s2: State, r: Rep) -> bool {
    &&& crate::hypercall::rep::rep_valid(s1, r) == crate::hypercall::rep::rep_valid(s2, r)
    &&& crate::hypercall::rep::rep_valid(s1, r) ==> crate::hypercall::rep::rep_output(s1, r)
        == crate::hypercall::rep::rep_output(s2, r)
    &&& forall|code: nat| #[trigger] rep_explains(s1, r, code) == rep_explains(s2, r, code)
}

/// T6, for what hv returns to child `p`'s VMM: in states that differ only in other partitions'
/// registers (`erase_foreign_regs`), a simple call that names `p` or one of its VPs, or creates a
/// partition, returns alike, and so does every rep that names `p`. The root's registers carry only
/// the call itself. A finalized AssertVirtualInterrupt returns no single state's `output`; its
/// return is `t6_scan_returned`'s.
pub open spec fn t6_returned(p: PartitionId, s1: State, s2: State) -> bool {
    p != ROOT && erase_foreign_regs(s1, p) == erase_foreign_regs(s2, p) ==> {
        &&& forall|call: Call| #[trigger]
            returns_alike(s1, s2, call) || !(names(call, p) || call is CreatePartition)
        &&& forall|r: Rep| #[trigger] rep_returns_alike(s1, s2, r) || !rep_names(r, p)
    }
}

/// Visits `v1` and `v2` of two scans of a finalized AssertVirtualInterrupt (`interrupt::scan`)
/// find child `p`'s view alike, position by position, as far as both run.
pub open spec fn visits_alike(
    v1: Seq<interrupt::scan::Visit>,
    v2: Seq<interrupt::scan::Visit>,
    p: PartitionId,
) -> bool {
    forall|k: int|
        #![trigger v1[k], v2[k]]
        0 <= k < v1.len() && k < v2.len() ==> observe(v1[k].before, p) == observe(v2[k].before, p)
}

/// T6, for what hv returns to child `p`'s VMM for a finalized AssertVirtualInterrupt `q` on its
/// behalf. That call is a scan of `p`'s VPs rather than one step (`interrupt::scan`): its visits
/// each hold one VP, in index order, and may give it a receipt (`Request::steps`), and its return
/// carries what the holds and receipts give (`Request::outcome`): the wake set, which the output
/// page encodes, and whether hv counts an empty destination. T7's `execution` returns just that
/// (`interrupt::scan::reads::lemma_execution_scan`). Two scans that start in states that `p`
/// can't tell apart, and whose visits find `p`'s view alike as far as both run (`visits_alike`),
/// visit the same VPs in the same order and equally far, hold them alike, and return the same wake
/// set and empty-destination flag, whatever receipts each took. So which VPs the call visits, where
/// a lowest-priority call stops, and what it returns depend only on `p`'s view, as the scan's start
/// and its visits find it, never on other partitions' registers. Two runs that take the same steps
/// of `p`'s from states that it can't tell apart, which keep it so (`t6_cpu_state_isolation`,
/// `t6_unobserved`), get the same return.
pub open spec fn t6_scan_returned(p: PartitionId, q: InterruptRequest) -> bool {
    p != ROOT ==> forall|
        c1: CpuId,
        s1: State,
        e1: State,
        v1: Seq<interrupt::scan::Visit>,
        h1: Map<VpIndex, interrupt::scan::Hold>,
        t1: Map<VpIndex, (nat, Receipt)>,
        c2: CpuId,
        s2: State,
        e2: State,
        v2: Seq<interrupt::scan::Visit>,
        h2: Map<VpIndex, interrupt::scan::Hold>,
        t2: Map<VpIndex, (nat, Receipt)>,
    |
        #![trigger q.steps(s1, e1, c1, p, v1, h1, t1), q.steps(s2, e2, c2, p, v2, h2, t2)]
        q.steps(s1, e1, c1, p, v1, h1, t1) && q.steps(s2, e2, c2, p, v2, h2, t2) && observe(s1, p)
            == observe(s2, p) && visits_alike(v1, v2, p) ==> {
            let (o1, o2) = (q.outcome(h1, t1).out[0], q.outcome(h2, t2).out[0]);
            &&& v1.len() == v2.len()
            &&& forall|k: int|
                #![trigger v1[k], v2[k]]
                0 <= k < v1.len() ==> v1[k].index == v2[k].index
            &&& h1.dom() == h2.dom()
            &&& forall|i: VpIndex| #[trigger] h1.contains_key(i) ==> h1[i].before == h2[i].before
            &&& o1->wake == o2->wake
            &&& o1->empty_destination == o2->empty_destination
        }
}

/// T7, hypercall functional correctness: hv's hypercall handlers implement `hypercall`, the
/// semantics of the ABI (hv-abi-v0 adds its encoding as the `abi` module), up to the pool frames
/// that they take for metadata and return while they run, and up to what the other CPUs do
/// meanwhile. hypercall-core proves it by refinement: with `abs` mapping hv's concrete state to
/// this model, every VMCALL that hv handles (`handles`: on `cpu`, from concrete state `c1` to
/// `c2`, with `outcome`, for a VMCALL instruction `len` bytes long, as the VM exit reports) is a
/// `hypercall` transition, except for a successful finalized AssertVirtualInterrupt. That call
/// instead has one `InterruptVisit` per observed VP, in index order, with `runs_settle` between
/// holds, and an `InterruptReturn` with their accumulated wake set. For that call `handles` supplies
/// the actual receiver observations (`holds`), not ones chosen to explain the output. Calls on
/// the single-step path have an empty scan history. `lin` is the scan's start, not a common
/// observation point. Both forms are followed by
/// pool moves (a run of PoolTake and PoolRelease steps, `env::proofs::lemma_pool_moves_run`).
/// Before and after it, the other CPUs run (`env::runs_settle`): they dispatch, run, and stop
/// child VPs, their root VPs run, and the caches settle, while the call's lock keeps the
/// partitions' structure and the frames. So `handles` spans a call that holds hv's lock from `c1`
/// to `c2`. A call that doesn't hold it throughout, DispatchVp and a call that fails before taking
/// it, has `handles` span only its linearization point: `c2` is the state right after it, which
/// `abs` maps with the call's results already in the calling root VP's registers, since that VP
/// sees them only when hv returns to it. Another CPU's locked call is then a step of its own,
/// before or after. The model's step flushes exactly the CPUs that run a partition whose
/// translations it invalidates. hv's shootdown instead batches a call's invalidations and waits
/// for them once, so the caches that hv returns with needn't be the model's. They're as safe as T4
/// requires, though: hv's shootdown protocol proves that (`env::caches_settle` is the special case
/// where only the caches change).
pub open spec fn t7_hypercall_correctness<C>(
    abs: spec_fn(C) -> State,
    handles: spec_fn(
        C,
        CpuId,
        Hypercall,
        Outcome,
        nat,
        Map<VpIndex, interrupt::scan::Hold>,
        C,
    ) -> bool,
) -> bool {
    forall|
        c1: C,
        cpu: CpuId,
        call: Hypercall,
        outcome: Outcome,
        len: nat,
        holds: Map<VpIndex, interrupt::scan::Hold>,
        c2: C,
    | #[trigger]
        handles(c1, cpu, call, outcome, len, holds, c2) && inv(abs(c1)) ==> exists|
            lin: State,
            mid: State,
            settled: State,
        |
            #![trigger runs_settle(abs(c1), lin, cpu), pool_moves(mid, settled)]
            {
                &&& runs_settle(abs(c1), lin, cpu)
                &&& {
                    ||| holds.dom().is_empty() && hypercall(lin, mid, cpu, call, outcome, len)
                    ||| interrupt::scan::spec::execution(lin, mid, cpu, call, outcome, len, holds)
                }
                &&& pool_moves(mid, settled)
                &&& runs_settle(settled, abs(c2), cpu)
            }
}

/// T8, VM-entry validity: hv enters guests only with VMCS states that pass the modeled VM-entry
/// checks. It's a property of hv's VMCS handling rather than of this model: hv-vmx proves it for
/// its typed VMCS shadow (vmx-enable and root-vmx for the root's VMCSs, world-switch for the
/// children's), with hv-hwspec's VM-entry checks as `passes` and the VMCS states that hv executes
/// VMLAUNCH or VMRESUME with as `entered`. This model's part is that DispatchVp enters a VP only
/// when hv can enter its state (`hypercall::vp::state_valid`), as the platform's acceptance
/// (`Platform::enterable`) says, and checks the state that a stage B VP's latched INIT or SIPI
/// gives it as well (`hypercall::vp::latched_valid`); the refinement's abstraction gives that
/// acceptance as the backend's checks, so this model holds no VMX state.
pub open spec fn t8_vm_entry_validity<V>(
    entered: spec_fn(V) -> bool,
    passes: spec_fn(V) -> bool,
) -> bool {
    forall|v: V| #[trigger] entered(v) ==> passes(v)
}

/// T10, child confinement: a child reaches, from a CPU or by DMA, only frames it owns or that
/// are `Shared(Root, itself)`. §4.5's frame states give children no frames of their own, so
/// these are the frames shared with it.
pub open spec fn t10_child_confinement(s: State) -> bool {
    forall|p: PartitionId, f: Frame| #[trigger]
        s.reaches(p, f) && s.is_child(p) ==> s.frames.contains_key(f) && s.frames[f] == (
        FrameState::Shared { child: p })
}

/// hv's end-to-end obligation: its execution is a run of the model's steps from an initial
/// state. Each crate proves its own transitions against the model (T7 those of the hypercalls),
/// and hv's wiring, which is trusted, composes them; this is what the composition must give. `C`
/// is hv's concrete state, with every CPU's; `start` holds of the states in which hv's boot hands
/// every CPU to its root VP, `step` is one transition of hv or the hardware, and `abs` maps a
/// concrete state to the model's. Every start state abstracts to an initial state, and every
/// transition, from a state whose abstraction satisfies the invariant, is a run of steps, possibly
/// none, after which the caches may settle (`env::caches_settle`): hv's shootdown batches a
/// call's invalidations, so the caches that it returns with needn't be the model's, as T7 allows.
/// A transition may be coarse, such as a whole call under hv's lock, as the composition argues.
/// Nothing proves this obligation yet. What it gives is proved: T1–T5 and T10 hold of every state
/// that hv reaches (`proofs::lemma_end_to_end`), and every step of those runs follows T4's reuse
/// rule (`proofs::lemma_next_t4_tag_reuse`). T6 compares two executions, so it also needs hv's
/// choices to agree in both, as T6 says.
pub open spec fn refines<C>(
    start: spec_fn(C) -> bool,
    step: spec_fn(C, C) -> bool,
    abs: spec_fn(C) -> State,
) -> bool {
    &&& forall|c: C| #[trigger] start(c) ==> init(abs(c))
    &&& forall|c1: C, c2: C| #[trigger]
        step(c1, c2) && inv(abs(c1)) ==> exists|steps: Seq<Step>, t: State| #[trigger]
            runs(abs(c1), steps, t) && caches_settle(t, abs(c2))
}

/// `c` is a state that a concrete system, with start states `start` and transitions `step`,
/// reaches: the last of a sequence of states that begins in a start state, each one a transition
/// from the one before.
pub open spec fn reachable<C>(
    start: spec_fn(C) -> bool,
    step: spec_fn(C, C) -> bool,
    c: C,
) -> bool {
    exists|trace: Seq<C>| #[trigger] trace_from(start, step, trace) && trace.last() == c
}

/// `trace` begins in a start state of the concrete system with start states `start` and
/// transitions `step`, and goes by its transitions.
pub open spec fn trace_from<C>(
    start: spec_fn(C) -> bool,
    step: spec_fn(C, C) -> bool,
    trace: Seq<C>,
) -> bool {
    &&& trace.len() > 0
    &&& start(trace[0])
    &&& forall|i: int| #![trigger trace[i]] 0 < i < trace.len() ==> step(trace[i - 1], trace[i])
}

} // verus!
