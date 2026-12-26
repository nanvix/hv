// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Hypercalls (§4.8): the root's calls. A successful finalized AssertVirtualInterrupt has one
//! step per visited VP and a return (`interrupt::scan`); other VMCALLs use `hypercall`.
//!
//! The calling convention follows the TLFS (hv-abi-v0 defines the encoding). A simple call is
//! one operation. A rep call is a list of reps, which hv processes in order from the rep start
//! index on, each one a transition of its own that preserves the invariant. So hv may stop after
//! any rep: to bound its time, it returns with RIP still at the VMCALL and the start index
//! advanced, and the root re-executes the call to continue. Otherwise the call completes with a
//! status and the number of reps completed, and RIP moves past the VMCALL. The start index, in
//! the root's registers, is the whole continuation state: hv keeps nothing between executions.
use vstd::prelude::*;

use hv_hwspec::lapic::local::Pin;

use crate::prim::*;
use crate::state::*;

#[cfg(verus_keep_ghost)]
pub mod fast_path;
#[cfg(verus_keep_ghost)]
pub mod interrupt;
#[cfg(verus_keep_ghost)]
pub mod memory;
#[cfg(verus_keep_ghost)]
pub mod partition;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod rep;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(verus_keep_ghost)]
pub mod translate;
#[cfg(verus_keep_ghost)]
pub mod vp;

verus! {

/// A simple call and its inputs.
pub enum Call {
    /// A child, which hv keeps the APICs of (stage B) if `apic`.
    CreatePartition { apic: bool },
    DeletePartition { partition: PartitionId },
    GetProperty { partition: PartitionId, prop: nat },
    SetProperty { partition: PartitionId, prop: nat, value: int },
    SetMsrPolicy { partition: PartitionId, msrs: Set<nat> },
    /// Sets the TLFS hypercalls, by call code, that hv handles for the child's VPs
    /// (`fast_path`).
    SetHypercallPolicy { partition: PartitionId, codes: Set<nat> },
    FinalizePartition { partition: PartitionId },
    /// Creates VP `vp`, with the root frames `run_page` as its run page.
    CreateVp { vp: VpRef, run_page: Set<Frame> },
    DeleteVp { vp: VpRef },
    /// Hands the root VP's CPU to VP `vp`, with the inputs that the VMM left in its run page: the
    /// register-page fields that it changed, `dirty`, the vector of an event to inject, if any,
    /// and whether it asks for the interrupt window, `window`. `inputs_wf` says whether those
    /// inputs are well formed: a valid injection, windows of 0 or 1, a priority class up to 15,
    /// and no reserved dirty bit. hv reads them only once the partition, the VP, and the calling
    /// CPU pass its checks, so ill-formed inputs fail the call with INVALID_PARAMETER beside its
    /// other refusals (`abi::explain::vp_explains`), not before them.
    DispatchVp { vp: VpRef, dirty: Regs, event: Option<nat>, window: bool, inputs_wf: bool },
    /// Reads registers `ids` of VP `vp` as its register page shows them, with the fields that the
    /// VMM changed there, `dirty`.
    GetVpState { vp: VpRef, ids: Set<RegId>, dirty: Regs },
    /// Sets registers `regs` and the activity of VP `vp`. A TSC in `regs` sets its partition's
    /// TSC offset instead (`vp::set_state`).
    SetVpState { vp: VpRef, regs: Regs, activity: Activity },
    /// Merges `entries` into VP `vp`'s CPUID table, and resets the registers whose layout that
    /// changes (`vp::set_cpuid`).
    SetVpCpuid { vp: VpRef, entries: Map<CpuidKey, (nat, nat, nat, nat)> },
    /// Reads what hv can virtualize for each CPUID leaf and subleaf in `queries`.
    GetSupportedCpuid { queries: Seq<(nat, nat)> },
    /// Translates guest-virtual page `gva` of VP `vp` as an access with the checks `flags` would,
    /// with the register-page fields that the VMM changed, `dirty`, through the child's memory as
    /// the walk read it, `memory` (`translate::gva`).
    TranslateGva { vp: VpRef, gva: nat, flags: nat, dirty: Regs, memory: Map<nat, nat> },
    /// Vector 2 denotes the VMM's NMI. The per-VP wire call asserts fixed interrupts as edges.
    AssertInterrupt { vp: VpRef, vector: nat, level: bool },
    /// Asserts the VMM's interrupt `kind` at APIC destination `destination`, logical if `logical`,
    /// in stage B partition `partition`: level-triggered if `level`, with `vector` for a fixed or
    /// lowest-priority interrupt (`interrupt`).
    AssertVirtualInterrupt {
        partition: PartitionId,
        kind: InterruptKind,
        level: bool,
        logical: bool,
        destination: u64,
        vector: nat,
    },
    /// Reads hv's log ring from `position` on.
    LogRead { position: nat },
    /// Reads hv's counters for `scope`.
    Stats { scope: StatsScope },
}

/// What a Stats call reports on.
pub enum StatsScope {
    Hv,
    Partition { partition: PartitionId },
    Vp { vp: VpRef },
    /// hv's VM exits, by reason.
    Exits,
    /// The census of the frames that hv's frame table covers.
    Frames,
}

/// The type of an interrupt that a VMM asserts at an APIC destination in a stage B partition
/// (TLFS `HV_INTERRUPT_TYPE`, `interrupt`).
pub enum InterruptKind {
    Fixed,
    /// One of the VPs that the destination names takes it (`interrupt::lowest`).
    LowestPriority,
    Nmi,
    /// A pulse of local interrupt pin `pin`, which the pin's LVT entry delivers, or, at a globally
    /// disabled vLAPIC, the VP's INTR input (LINT0) or NMI input (LINT1).
    Lint { pin: Pin },
}

/// The destination and interrupt carried through all the holds of one finalized 0303h call.
pub struct InterruptRequest {
    pub kind: InterruptKind,
    pub vector: nat,
    pub level: bool,
    pub logical: bool,
    pub dest: u64,
}

/// One rep of a rep call: an element of the call's list, with the inputs that its header gives
/// every rep. With the header's large-page flag, `large`, a memory rep covers the aligned 2 MiB
/// large page at `gfn` rather than one 4 KiB page.
pub enum Rep {
    Deposit { frame: Frame },
    /// Withdraws a free pool frame, which hv picks: the rep's output names it.
    Withdraw,
    MapGpa { partition: PartitionId, gfn: Gfn, frame: Frame, perms: Perms, large: bool },
    UnmapGpa { partition: PartitionId, gfn: Gfn, large: bool },
    ProtectGpa { partition: PartitionId, gfn: Gfn, perms: Perms, large: bool },
    QueryGpa { partition: PartitionId, gfn: Gfn },
}

/// A hypercall, as hv decodes it from the root's registers and input page.
pub enum Hypercall {
    Simple { call: Call },
    /// A rep call: its reps, and the rep start index, which is at most the number of reps.
    Rep { reps: Seq<Rep>, start: nat },
    /// A VMCALL that doesn't decode, such as one with an unknown call code, a malformed control
    /// word, or an unusable input page. It fails with status `code`, and reports the rep start
    /// index `start` (zero for a simple call) as the reps completed.
    Malformed { start: nat, code: nat },
}

/// What a simple call or a rep returns besides the status.
pub enum Output {
    None,
    Partition { id: PartitionId },
    /// A WithdrawMemory rep's frame, which hv picks.
    Frame { frame: Frame },
    Value { value: int },
    /// A QueryGpa rep's guest frame translation, if any.
    Mapping { mapping: Option<Mapping> },
    State { regs: Regs },
    /// GetSupportedCpuid's results, one per query.
    Cpuid { results: Seq<(nat, nat, nat, nat)> },
    /// TranslateGva's result code (hv-abi's `TranslateResult`) and guest-physical page.
    Translation { result: nat, page: nat },
    Bytes { bytes: Seq<u8> },
    /// What DispatchVp does with a stage B VP that is halted or waits for a SIPI (`exit::Halt`):
    /// enter it, or return at once with the window's exit, `halted`, or `interrupted`.
    Halt { decision: crate::exit::Halt },
    /// Model-only result of a stage B fixed assertion. The wire call has no output page.
    Interrupt { receipt: Receipt },
    /// What each receiver of AssertVirtualInterrupt takes, by VP index: the vector of the VMM's
    /// event and its receipt (`interrupt::takes`). Only the wake set goes on the wire. The
    /// empty-destination flag records when to count the call, independently of dropped receipts.
    Interrupts { took: Map<VpIndex, (nat, Receipt)>, wake: Set<VpIndex>, empty_destination: bool },
}

/// How a call completes.
pub enum Status {
    Success,
    /// The call, or the rep that ends it, isn't valid in this state: bad inputs, or the wrong
    /// partition or VP state. `code` is the ABI's status code, which says why.
    Invalid { code: nat },
    /// The call, or the rep that ends it, is valid, but hv's pool can't hold the metadata it
    /// needs; the root deposits more and retries.
    InsufficientMemory,
}

/// What hv returns from one execution of VMCALL.
pub struct Outcome {
    /// How the call completed, and RIP moves past the VMCALL; or `None` if hv stopped a rep call
    /// to bound its time, and RIP stays at the VMCALL.
    pub status: Option<Status>,
    /// The number of reps completed, counted from the first rep: in the result value once the
    /// call completes (zero for a simple call), or the new rep start index if it continues.
    pub reps: nat,
    /// A successful simple call's output, or one output per rep that this execution completed.
    pub out: Seq<Output>,
}

/// The current privilege level of a VP with registers `regs`: its SS.DPL, as hv-hwspec's register
/// model reads it. Only CPL 0 may call hv. The ABI defines it (`abi::cpl`).
#[verifier::opaque]
pub open spec fn cpl(regs: Regs) -> nat {
    crate::abi::cpl(regs)
}

/// The TLFS call code of a child's VMCALL from a VP with registers `regs`: bits 15:0 of the
/// control word, which the TLFS's 64-bit form passes in RCX and its 32-bit form in EAX. The ABI
/// defines it (`abi::child::call_code`).
#[verifier::opaque]
pub open spec fn child_code(regs: Regs) -> nat {
    crate::abi::child::call_code(regs)
}

/// The root VP's registers once hv returns `outcome` from its VMCALL, which is `len` bytes long
/// (the VM exit reports the instruction's length, prefixes included); the ABI defines them
/// (`abi::vmcall_return`). When the call completes: the status and the reps completed in RAX, and RIP
/// past the VMCALL. When it continues: the new rep start index in RCX, and nothing else, so the root
/// re-executes the same call from there. The call's outputs go to the output page, root memory, which
/// the model leaves out. Only DispatchVp returns one in a register (`abi::dispatch_return`,
/// `abi::halted_return`).
#[verifier::opaque]
pub open spec fn vmcall_return(regs: Regs, outcome: Outcome, len: nat) -> Regs {
    crate::abi::vmcall_return(regs, outcome, len)
}

/// `s` once the root VP on `cpu` resumes from its VMCALL, `len` bytes long, with `outcome`.
pub open spec fn returned(s: State, cpu: CpuId, outcome: Outcome, len: nat) -> State {
    let r = VpRef { partition: ROOT, index: cpu };
    s.with_vp(r, Vp { regs: vmcall_return(s.vp(r).regs, outcome, len), ..s.vp(r) })
}

/// The root VP on `cpu`, at CPL 0, executes VMCALL with `call`, and hv returns `outcome`. The
/// VMCALL is `len` bytes long, since prefixes may precede it. Only the root's kernel calls hv: a
/// VMCALL from the root's user mode, and every child's, is an exit instead (`exit::Exit::Vmcall`).
pub open spec fn hypercall(
    pre: State,
    post: State,
    cpu: CpuId,
    call: Hypercall,
    outcome: Outcome,
    len: nat,
) -> bool {
    &&& root_caller(pre, cpu)
    &&& match call {
        Hypercall::Simple { call } => simple(pre, post, cpu, call, outcome, len),
        Hypercall::Rep { reps, start } => rep::rep_call(pre, post, cpu, reps, start, outcome, len),
        Hypercall::Malformed { start, code } => {
            &&& outcome.status == Some(Status::Invalid { code })
            &&& outcome.reps == start
            &&& outcome.out.len() == 0
            &&& post == returned(pre, cpu, outcome, len)
        },
    }
}

pub open spec fn root_caller(s: State, cpu: CpuId) -> bool {
    &&& s.cpus.contains_key(cpu)
    &&& s.cpus[cpu].mode is Root
    &&& cpl(s.vp(VpRef { partition: ROOT, index: cpu }).regs) == 0
}

/// A simple call completes. A valid call succeeds, with its effect and output, except that one
/// that needs hv metadata may fail with `InsufficientMemory`; an invalid one fails with
/// `Invalid`, and a status code that says why. DispatchVp runs a VP only on a CPU that can run
/// children, and fails with FEATURE_UNAVAILABLE on the others (`unavailable`). A failed call has
/// no effect. DispatchVp's root VP resumes only when the VP exits (`exit::to_root`), with the
/// exit message, or at once for a stage B VP that it doesn't enter (`vp::halt_now`).
pub open spec fn simple(
    pre: State,
    post: State,
    cpu: CpuId,
    call: Call,
    outcome: Outcome,
    len: nat,
) -> bool {
    let out = outcome.out;
    let failed = out.len() == 0 && post == returned(pre, cpu, outcome, len);
    &&& outcome.reps == 0
    &&& match outcome.status {
        Some(Status::Success) => {
            &&& valid(pre, call)
            &&& call is DispatchVp ==> pre.platform.child_cpus.contains(cpu)
            &&& out.len() == 1
            &&& output(pre, call, out[0])
            &&& post == if call is DispatchVp {
                effect(pre, cpu, call, out[0], len)
            } else {
                returned(effect(pre, cpu, call, out[0], len), cpu, outcome, len)
            }
        },
        Some(Status::Invalid { code }) => {
            &&& {
                ||| !valid(pre, call) && explains(pre, call, code)
                ||| unavailable(pre, cpu, call, code)
            }
            &&& failed
        },
        Some(Status::InsufficientMemory) => valid(pre, call) && needs_memory(call) && failed,
        None => false,
    }
}

/// The simple calls that may need hv metadata.
pub open spec fn needs_memory(call: Call) -> bool {
    call is CreatePartition || call is CreateVp || call is SetVpCpuid
}

/// Whether ABI status `code` says why simple call `call` isn't valid in `s`: the status of one
/// of the call's preconditions that fails (`abi::explain::call_explains`).
#[verifier::opaque]
pub open spec fn explains(s: State, call: Call, code: nat) -> bool {
    crate::abi::explain::call_explains(s, call, code)
}

/// Whether status `code` is DispatchVp's refusal of call `call` on CPU `cpu`, one that can't run
/// children (`Platform::child_cpus`): FEATURE_UNAVAILABLE, once hv has found the VP's partition a
/// finalized child and the VP's index in range, whether or not the call is otherwise valid.
#[verifier::opaque]
pub open spec fn unavailable(s: State, cpu: CpuId, call: Call, code: nat) -> bool {
    match call {
        Call::DispatchVp { vp, .. } => {
            &&& !s.platform.child_cpus.contains(cpu)
            &&& s.is_child(vp.partition)
            &&& s.partitions[vp.partition].phase is Finalized
            &&& vp.index < vp::max_vps()
            &&& crate::abi::explain::is(code, hv_abi_verus::hypercall::status::FEATURE_UNAVAILABLE)
        },
        _ => false,
    }
}

/// Whether ABI status `code` says why rep `r` isn't valid in `s`: the status of one of the rep's
/// preconditions that fails (`abi::explain::rep_call_explains`).
#[verifier::opaque]
pub open spec fn rep_explains(s: State, r: Rep, code: nat) -> bool {
    crate::abi::explain::rep_call_explains(s, r, code)
}

/// What hv can virtualize for CPUID leaf and subleaf `query`, from which the VMM builds its VPs'
/// CPUID tables: nothing in the hypervisor range, which is the VMM's, and elsewhere what the CPU
/// supports and hv can isolate (`abi::cpu_support`).
#[verifier::opaque]
pub open spec fn supported_cpuid(query: (nat, nat)) -> (nat, nat, nat, nat) {
    if crate::exit::hypervisor_leaf(query.0) {
        (0, 0, 0, 0)
    } else {
        crate::abi::cpu_support(query)
    }
}

/// When simple call `call` is valid in `s`.
pub open spec fn valid(s: State, call: Call) -> bool {
    match call {
        Call::CreatePartition { apic } => partition::has_room(s) && (apic ==> s.platform.apic),
        Call::DeletePartition { partition } => partition::deletable(s, partition),
        Call::GetProperty { partition, prop } => {
            s.partitions.contains_key(partition) && s.partitions[partition].props.contains_key(prop)
        },
        Call::SetProperty { partition, prop, value } => {
            partition::in_setup(s, partition) && partition::property_valid(
                s,
                partition,
                prop,
                value,
            )
        },
        Call::SetMsrPolicy { partition, msrs } => {
            &&& partition::in_setup(s, partition)
            &&& msrs.subset_of(partition::handleable_msrs())
            &&& fast_path::msr_policy_valid(s, partition, msrs)
        },
        Call::SetHypercallPolicy { partition, codes } => {
            partition::in_setup(s, partition) && fast_path::hypercall_policy_valid(
                s,
                partition,
                codes,
            )
        },
        Call::FinalizePartition { partition } => {
            &&& partition::in_setup(s, partition)
            &&& fast_path::needs_met(s.partitions[partition])
            &&& crate::abi::apic::ids_unique(s.partitions[partition])
        },
        Call::CreateVp { vp, run_page } => {
            &&& partition::in_setup(s, vp.partition)
            &&& vp.index < vp::max_vps()
            &&& !s.has_vp(vp)
            &&& vp::run_page_valid(s, run_page)
        },
        Call::DeleteVp { vp } => vp::idle_child_vp(s, vp),
        Call::DispatchVp { vp, dirty, event, window, inputs_wf } => {
            &&& inputs_wf
            &&& vp::idle_child_vp(s, vp)
            &&& s.partitions[vp.partition].phase is Finalized
            &&& !(s.vp(vp).activity is Shutdown)
            &&& vp::values_valid(s.vp(vp), dirty)
            &&& match event {
                Some(vector) => vector == 2 || 16 <= vector <= 255,
                None => true,
            }
            &&& vp::state_valid(
                s.platform,
                s.vp(vp).regs.union_prefer_right(dirty),
                vp::entry_activity(s.partitions[vp.partition], s.vp(vp)),
            )
            &&& vp::latched_valid(s, vp, dirty, event, window)
        },
        Call::GetVpState { vp, ids: _, dirty: _ } => vp::idle_child_vp(s, vp),
        Call::SetVpState { vp, regs, activity: _ } => {
            &&& vp::idle_child_vp(s, vp)
            &&& vp::values_valid(
                s.vp(vp),
                crate::abi::apic::checked(s.partitions[vp.partition].apic, regs),
            )
            &&& vp::page_regs_valid(s.partitions[vp.partition], regs)
        },
        Call::SetVpCpuid { vp, entries } => {
            &&& partition::in_setup(s, vp.partition)
            &&& s.has_vp(vp)
            &&& forall|k: CpuidKey| #[trigger]
                entries.contains_key(k) ==> vp::cpuid_allowed_in(
                    s.partitions[vp.partition].apic,
                    k,
                    entries[k],
                )
            &&& vp::pkru_saved(s.vp(vp).cpuid.union_prefer_right(entries))
        },
        Call::GetSupportedCpuid { queries: _ } => true,
        Call::TranslateGva { vp, .. } => vp::idle_child_vp(s, vp),
        Call::AssertInterrupt { vp, vector, .. } => {
            &&& s.is_child(vp.partition)
            &&& s.has_vp(vp)
            &&& (vector == 2 || 16 <= vector <= 255)
        },
        Call::AssertVirtualInterrupt { partition, kind, logical, vector, .. } => {
            &&& s.is_child(partition)
            &&& s.partitions[partition].apic
            &&& interrupt::input_valid(kind, logical, vector)
        },
        Call::LogRead { position: _ } => true,
        Call::Stats { scope } => match scope {
            StatsScope::Hv => true,
            StatsScope::Partition { partition } => s.is_child(partition),
            StatsScope::Vp { vp } => s.is_child(vp.partition) && s.has_vp(vp),
            StatsScope::Exits => true,
            StatsScope::Frames => true,
        },
    }
}

/// The effect of valid simple call `call` on `s`, by the root VP on `cpu`, with output `out`.
/// DispatchVp hands the CPU to the VP, and the CPU keeps the length of the VMCALL, `len`, unless
/// the VP sleeps in stage B and the call returns at once (`out`'s `Halt`, `vp::halt_now`).
pub open spec fn effect(s: State, cpu: CpuId, call: Call, out: Output, len: nat) -> State {
    match call {
        Call::CreatePartition { apic } => partition::create(s, out->id, apic),
        Call::DeletePartition { partition } => partition::delete(s, partition),
        Call::SetProperty { partition, prop, value } => partition::set_property(
            s,
            partition,
            prop,
            value,
        ),
        Call::SetMsrPolicy { partition, msrs } => partition::set_msr_policy(s, partition, msrs),
        Call::SetHypercallPolicy { partition, codes } => partition::set_hypercall_policy(
            s,
            partition,
            codes,
        ),
        Call::FinalizePartition { partition } => partition::finalize(s, partition),
        Call::CreateVp { vp, run_page } => vp::create(s, vp, run_page),
        Call::DeleteVp { vp } => vp::delete(s, vp),
        Call::DispatchVp { vp, dirty, event, window, .. } => {
            let t = vp::apply_latches(vp::take_inputs(s, vp, dirty, event, window), vp);
            match out {
                Output::Halt { decision } => vp::halt_now(t, cpu, vp, decision, len),
                _ => vp::dispatch(t, cpu, vp, len),
            }
        },
        Call::SetVpState { vp, regs, activity } => vp::set_state(s, vp, regs, activity, out->value),
        Call::SetVpCpuid { vp, entries } => vp::set_cpuid(s, vp, entries),
        Call::AssertInterrupt { vp, vector, .. } => vp::assert_interrupt(s, vp, vector, out),
        Call::AssertVirtualInterrupt { partition, .. } => s.with_partition(
            partition,
            interrupt::delivered(s.partitions[partition], partition, out->took),
        ),
        _ => s,
    }
}

/// Whether `out` is what valid simple call `call` returns in `s`. TranslateGva's result is the
/// walk's, through the memory that the call read (`translate::gva`). LogRead's and Stats' depend on
/// hv's log and counters, which the model leaves out. A VP's TSC is the host's TSC plus its
/// partition's offset, so GetVpState may read any TSC, and SetVpState reports the offset it sets.
/// GetVpState reads the hypercall page's registers from the VP's partition (`vp::read_regs`).
/// DispatchVp of a stage B VP that is halted or waits for a SIPI reports what hv does with it,
/// once it took the VMM's inputs and applied the VP's latches (`vp::apply_latches`,
/// `exit::halt_decision`). Only setup admits a single-state AssertVirtualInterrupt output;
/// the finalized call relates its output to the visits instead (`interrupt::scan`).
pub open spec fn output(s: State, call: Call, out: Output) -> bool {
    match call {
        Call::DispatchVp { vp, dirty, event, window, .. } => {
            let u = vp::apply_latches(vp::take_inputs(s, vp, dirty, event, window), vp).vp(vp);
            if vp::sleeps(s.partitions[vp.partition], u) {
                out == (Output::Halt { decision: crate::exit::halt_decision(u) })
            } else {
                out is None
            }
        },
        Call::AssertInterrupt { vp, vector, level } => if s.partitions[vp.partition].apic && vector
            != crate::exit::NMI_VECTOR {
            out matches Output::Interrupt { receipt } && crate::env::fixed_receipt(
                s.vp(vp),
                vector as u8,
                level,
                receipt,
            )
        } else {
            out is None
        },
        Call::AssertVirtualInterrupt { partition, kind, level, logical, destination, vector } => {
            let part = s.partitions[partition];
            &&& part.phase is Setup
            &&& out matches Output::Interrupts { took, wake, empty_destination } && {
                &&& interrupt::results(part, kind, vector, level, logical, destination, took)
                &&& wake == interrupt::woken(part, took)
                &&& empty_destination == interrupt::named(
                    part,
                    kind,
                    destination,
                    logical,
                ).is_empty()
            }
        },
        Call::CreatePartition { .. } => out is Partition && partition::unused(s, out->id),
        Call::GetProperty { partition, prop } => {
            out == (Output::Value { value: s.partitions[partition].props[prop] })
        },
        Call::GetVpState { vp, ids, dirty } => {
            let tsc = vp::tsc_register();
            &&& out is State
            &&& out->regs.remove(tsc) == vp::read_regs(s, vp, ids, dirty).remove(tsc)
            &&& out->regs.contains_key(tsc) == ids.contains(tsc)
        },
        Call::SetVpState { vp: _, regs, activity: _ } => if regs.contains_key(vp::tsc_register()) {
            out is Value
        } else {
            out is None
        },
        Call::GetSupportedCpuid { queries } => {
            out == (Output::Cpuid {
                results: Seq::new(queries.len(), |i: int| supported_cpuid(queries[i])),
            })
        },
        Call::TranslateGva { vp, gva, flags, dirty, memory } => {
            let (result, page) = translate::gva(s, vp, gva, flags, dirty, memory);
            out == (Output::Translation { result, page })
        },
        Call::LogRead { position: _ } => out is Bytes,
        Call::Stats { scope: _ } => out is Bytes,
        _ => out is None,
    }
}

} // verus!
