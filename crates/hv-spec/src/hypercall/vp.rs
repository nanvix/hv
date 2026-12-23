// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VP hypercalls (§4.4, §4.8): create and delete VPs, DispatchVp, VP state and CPUID tables,
//! and asserted interrupts.
use vstd::prelude::*;

use crate::exit::{
    CHILD_CODE_ATTRIBUTES, Halt, SIPI_SIGNAL, child_init_state, cpuid_result, is_init, is_sipi,
    sipi_state,
};
use crate::hypercall::Output;
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// Whether hv can enter a VP with `regs` and `activity` on `platform`: the VM-entry checks pass
/// (T8), and so do DispatchVp's other checks of the registers, as the platform's CPUs and hv's
/// controls decide (`Platform::enterable`). DispatchVp requires it.
pub open spec fn state_valid(platform: Platform, regs: Regs, activity: Activity) -> bool {
    platform.enterable.contains((regs, activity))
}

/// Whether hv accepts each value in `regs` for VP `v` on its own: no reserved bits set, and only
/// features that its CPUID table reports (`abi::value_valid`). SetVpState sets all of `regs` or
/// none; the checks across registers wait for DispatchVp (`state_valid`), since the VMM may
/// restore a VP's state in several calls.
#[verifier::opaque]
pub open spec fn values_valid(v: Vp, regs: Regs) -> bool {
    forall|id: RegId| #[trigger] regs.contains_key(id) ==> crate::abi::value_valid(v, id, regs[id])
}

/// The most VPs a partition can have: VP indices are below it. hv reports it in the limits
/// discovery leaf (`abi::discovery`): hv-abi's `discovery::MAX_VPS`, 256 in v0, above every root
/// VP index, since the root's VPs are its CPUs, whose x2APIC IDs are below 255.
#[verifier::opaque]
pub open spec fn max_vps() -> nat {
    hv_abi_verus::discovery::MAX_VPS as nat
}

/// The TSC's register. Writing it sets the partition's TSC offset, which all its VPs share, as in
/// Hyper-V (an owner decision), so a VP keeps no TSC of its own. The ABI names it by its TLFS
/// number (`abi::reg`).
#[verifier::opaque]
pub open spec fn tsc_register() -> RegId {
    crate::abi::reg(hv_abi_verus::register::register_name::TSC)
}

/// Whether hv accepts `result` for `key` in a child VP's CPUID table, whatever the partition's
/// stage: any results in the hypervisor leaves, which the VMM emulates, and elsewhere only what hv
/// can virtualize, such as the XSAVE components that hv switches and the features of its own local
/// APIC (`abi::features_supported`). The VP port checks this; SetVpCpuid also checks the stage
/// (`cpuid_allowed_in`).
#[verifier::opaque]
pub open spec fn cpuid_allowed(key: CpuidKey, result: (nat, nat, nat, nat)) -> bool {
    crate::exit::hypervisor_leaf(key.leaf) || crate::abi::features_supported(key, result)
}

/// Whether hv accepts `result` for `key` in the CPUID table of a VP of a stage B partition if
/// `apic`, else of a stage A one (docs/abi.md, "Stage B"): what `cpuid_allowed` accepts, but in
/// stage A no feature of hv's own local APIC (`abi::has_apic_features`), TSC-deadline mode, since
/// a stage A VP's APIC is the VMM's. SetVpCpuid requires it of each entry.
#[verifier::opaque]
pub open spec fn cpuid_allowed_in(apic: bool, key: CpuidKey, result: (nat, nat, nat, nat)) -> bool {
    cpuid_allowed(key, result) && (apic || !crate::abi::has_apic_features(key, result))
}

/// Whether CPUID table `table` keeps a VP's PKRU: it reports protection keys
/// (CPUID.(07H,0):ECX.PKU) only with XSAVE's PKRU component, component 9, among those that it
/// enables (`abi::xsave::features`). hv's world switch saves the components that a VP's table
/// enables, whatever the VP's XCR0, so a VP that had protection keys without the component would
/// read its PKRU back as 0 after each run.
pub open spec fn pkru_saved(table: Map<CpuidKey, (nat, nat, nat, nat)>) -> bool {
    crate::abi::registers::reports(table, 7, 0, crate::abi::registers::ECX, 3)
        ==> crate::abi::xsave::has(crate::abi::xsave::features(table), 9)
}

/// The registers that a SetVpCpuid from CPUID table `old` to table `new` resets: the VP state
/// whose layout or validity the table sets, which the old values don't fit once it changes. That's
/// the XSAVE area but its XMM registers, whose layout the XSAVE components that the table enables
/// fix (`abi::xsave`), and XCR0 (XFEM), which may enable only those components: its reset value,
/// x87 alone, is valid under every table.
#[verifier::opaque]
pub open spec fn cpuid_reset_regs(
    old: Map<CpuidKey, (nat, nat, nat, nat)>,
    new: Map<CpuidKey, (nat, nat, nat, nat)>,
) -> Set<RegId> {
    if crate::abi::xsave::features(old) == crate::abi::xsave::features(new) {
        Set::empty()
    } else {
        set![
            crate::abi::xsave::XSAVE_REST,
            crate::abi::reg(hv_abi_verus::register::register_name::XFEM)
        ]
    }
}

/// `v` is an idle VP of a child.
pub open spec fn idle_child_vp(s: State, v: VpRef) -> bool {
    s.is_child(v.partition) && s.has_vp(v) && s.vp(v).run is Idle
}

/// The frames of `run_page` can be a new VP's run page: they're root-owned RAM, and no VP's run
/// page yet.
pub open spec fn run_page_valid(s: State, run_page: Set<Frame>) -> bool {
    forall|f: Frame| #[trigger]
        run_page.contains(f) ==> s.frames.contains_key(f) && s.frames[f] is Root && !s.in_run_page(
            f,
        )
}

/// Creating VP `v` of a child, with run page `run_page`: idle, active, in its reset state, with
/// an empty CPUID table, and with nothing pending. In a stage B partition, its APIC starts in
/// xAPIC mode, with its index as its ID (`abi::apic::defaults`).
pub open spec fn create(s: State, v: VpRef, run_page: Set<Frame>) -> State {
    s.with_vp(
        v,
        Vp {
            run: RunState::Idle,
            activity: Activity::Active,
            regs: if s.partitions[v.partition].apic {
                crate::abi::apic::defaults(v.index)
            } else {
                Map::empty()
            },
            events: Set::empty(),
            cpuid: Map::empty(),
            run_page,
            window: false,
        },
    )
}

/// Deleting an idle VP, and the routes to it.
pub open spec fn delete(s: State, v: VpRef) -> State {
    let part = s.partitions[v.partition];
    State {
        routes: s.routes.filter(|r: IrqRoute| r.target != v),
        ..s.with_partition(v.partition, Partition { vps: part.vps.remove(v.index), ..part })
    }
}

/// DispatchVp (§4.4): the root VP on `cpu` hands the CPU to child VP `v`, which runs there
/// until an exit returns the CPU to the root. The CPU keeps the length of the root VP's VMCALL,
/// `len`, so that the root resumes past it then. Entering (`enter`), the CPU flushes `v`'s
/// partition if its flushed generation is behind (§4.5), and drops `v`'s cached guest
/// translations if a remote flush marked it (`exit::flush::fresh`).
pub open spec fn dispatch(s: State, cpu: CpuId, v: VpRef, len: nat) -> State {
    enter(crate::exit::flush::fresh(s, v), cpu, v, len)
}

/// CPU `cpu` enters VP `v` for a DispatchVp whose VMCALL is `len` bytes long, flushing `v`'s
/// partition if its flushed generation is behind.
pub open spec fn enter(s: State, cpu: CpuId, v: VpRef, len: nat) -> State {
    let entered = Cpu { mode: CpuMode::Child { vp: v, vmcall_len: len }, ..s.cpus[cpu] };
    State {
        cpus: s.cpus.insert(cpu, entered.catch_up(v.partition, s.partitions[v.partition].ept_gen)),
        ..s.with_vp(v, Vp { run: RunState::Running { cpu }, ..s.vp(v) })
    }
}

/// VP `v` once DispatchVp takes the VMM's inputs from its run page: the register-page fields
/// that the VMM changed, `dirty`, the event that the VMM asks hv to inject, if any
/// (`input_events`), and whether it asks for the interrupt window, `window`.
pub open spec fn take_inputs(
    s: State,
    v: VpRef,
    dirty: Regs,
    event: Option<nat>,
    window: bool,
) -> State {
    let events = input_events(s.partitions[v.partition].apic, s.vp(v).events, event);
    s.with_vp(v, Vp { regs: s.vp(v).regs.union_prefer_right(dirty), events, window, ..s.vp(v) })
}

/// State `s` once DispatchVp applies VP `v`'s latched INIT and SIPI, after it took the VMM's
/// inputs and its checks passed, and before it decides what to do with the VP (stage B,
/// docs/abi.md): the INIT first (`init_applied`), then the SIPI (`sipi_applied`). A stage A VP
/// latches nothing.
pub open spec fn apply_latches(s: State, v: VpRef) -> State {
    if s.partitions[v.partition].apic {
        s.with_vp(v, sipi_applied(init_applied(s, v)))
    } else {
        s
    }
}

/// Whether DispatchVp can enter VP `v` of `s` in the state that its latches give, once it took the
/// VMM's inputs (`take_inputs`, `apply_latches`): DispatchVp checks that state too, before it
/// applies the latches, and fails as for the VP's other registers if it can't (`state_valid`). A
/// SIPI that starts a VP that waits for one changes only CS and RIP (`exit::sipi_state`), and the
/// VMM may have left the VP waiting with registers that no INIT gave it, so that state isn't
/// enterable by construction. A VP without latches, and every stage A VP, has the state that
/// `state_valid` checks anyway. It's opaque, as the latches are, so that DispatchVp's validity
/// doesn't bring them into every proof that unfolds the calls' validity.
#[verifier::opaque]
pub open spec fn latched_valid(
    s: State,
    v: VpRef,
    dirty: Regs,
    event: Option<nat>,
    window: bool,
) -> bool {
    let u = apply_latches(take_inputs(s, v, dirty, event, window), v).vp(v);
    state_valid(s.platform, u.regs, entry_activity(s.partitions[v.partition], u))
}

/// VP `v` of `s` once its latched INIT, if any, applies: the VP gets the INIT state
/// (`exit::child_init_state`, with the signature that its CPUID reports) and its vLAPIC the state
/// after INIT (`apic::init_regs`), and it waits for a SIPI. That holds of the BSP too
/// (IA32_APIC_BASE.BSP), which a processor would resume at F000:FFF0 instead (hv-hwspec's
/// `init::waits_for_sipi`, docs/abi.md). Of its events, it keeps only its PIC event, which the
/// VMM's PIC holds, and a latched SIPI, which came after the INIT, since an INIT drops an earlier
/// one as it latches (`env::latch`): INIT drops the pending NMI and the vLAPIC's interrupts. It's
/// opaque, as `sipi_applied` is, since it reads the whole vLAPIC, which DispatchVp's effect would
/// otherwise bring into every proof that unfolds the calls' effects.
#[verifier::opaque]
pub open spec fn init_applied(s: State, v: VpRef) -> Vp {
    let vp = s.vp(v);
    if exists|e: Event| #[trigger] vp.events.contains(e) && is_init(e) {
        Vp {
            regs: child_init_state(vp.regs, cpuid_result(s, v, 1, 0).0).union_prefer_right(
                crate::abi::apic::init_regs(vp),
            ),
            activity: Activity::WaitForSipi,
            events: vp.events.filter(|e: Event| e.source is Pic || is_sipi(e)),
            ..vp
        }
    } else {
        vp
    }
}

/// VP `vp` once its latched SIPI, if any, applies: a VP that waits for a SIPI starts, in real mode
/// at the SIPI's vector's page (`exit::sipi_state`), and another ignores it. The latch goes either
/// way.
#[verifier::opaque]
pub open spec fn sipi_applied(vp: Vp) -> Vp {
    if exists|e: Event| #[trigger] vp.events.contains(e) && is_sipi(e) {
        let events = vp.events.filter(|e: Event| !is_sipi(e));
        if vp.activity is WaitForSipi {
            Vp {
                regs: sipi_state(vp.regs, sipi_vector(vp.events), CHILD_CODE_ATTRIBUTES),
                activity: Activity::Active,
                events,
                ..vp
            }
        } else {
            Vp { events, ..vp }
        }
    } else {
        vp
    }
}

/// The vector of a SIPI that events `events` latch (`sipi_applied`): a VP latches one at most
/// (`env::latch`).
pub open spec fn sipi_vector(events: Set<Event>) -> nat {
    ((choose|e: Event| #[trigger] events.contains(e) && is_sipi(e)).vector - SIPI_SIGNAL) as nat
}

/// The activity in which DispatchVp checks that it can enter VP `vp` of partition `part`
/// (`state_valid`): its own in stage A, and in stage B active, since hv enters a VP only to run
/// it, waking it as it injects (docs/abi.md, "Stage B", halts).
pub open spec fn entry_activity(part: Partition, vp: Vp) -> Activity {
    if part.apic {
        Activity::Active
    } else {
        vp.activity
    }
}

/// VP `vp` of partition `part` sleeps until something wakes it: it's halted, or waits for a SIPI,
/// in stage B, so DispatchVp decides what to do with it (`exit::halt_decision`).
pub open spec fn sleeps(part: Partition, vp: Vp) -> bool {
    part.apic && (vp.activity is Halted || vp.activity is WaitForSipi)
}

/// DispatchVp, once it took the VMM's inputs in `s` and applied the VP's latches, does with stage
/// B VP `v` what `decision` says (`exit::Halt`): it enters the VP active, since the delivery or the
/// injection that wakes it is VM entry's, or returns at once, past the VMCALL, `len` bytes long,
/// with the window's exit (`EXIT`, whose message is in the run page), `halted`, or `interrupted`
/// for a latch, which a dispatch never finds, since it applied them (`apply_latches`). Every return
/// clears the VP's window request.
pub open spec fn halt_now(s: State, cpu: CpuId, v: VpRef, decision: Halt, len: nat) -> State {
    let r = VpRef { partition: ROOT, index: cpu };
    let root = s.vp(r).regs;
    let kept = s.with_vp(v, Vp { window: false, ..s.vp(v) });
    match decision {
        Halt::Interrupt => kept.with_vp(
            r,
            Vp {
                regs: crate::abi::dispatch_return(root, crate::exit::Exit::Yield, len),
                ..s.vp(r)
            },
        ),
        Halt::Wake => dispatch(
            s.with_vp(v, Vp { activity: Activity::Active, ..s.vp(v) }),
            cpu,
            v,
            len,
        ),
        Halt::Window => kept.with_vp(
            r,
            Vp {
                regs: crate::abi::dispatch_return(root, crate::exit::Exit::Deliverable, len),
                ..s.vp(r)
            },
        ),
        Halt::Sleep => kept.with_vp(
            r,
            Vp { regs: crate::exit::halted_return(root, len), ..s.vp(r) },
        ),
    }
}

/// The pending events `events` of a VP once DispatchVp takes the run page's injection, `event`. In
/// stage A, the event becomes pending with the VMM as its source, as `AssertInterrupt` would. In
/// stage B (`apic`, the partition's `Partition::apic`), an NMI does the same, but an external
/// interrupt is the VMM's PIC's: hv leaves it in the run page until it injects it, and the VMM may
/// change it meanwhile, so the VP's PIC event is the run page's current one, or none.
pub open spec fn input_events(apic: bool, events: Set<Event>, event: Option<nat>) -> Set<Event> {
    if apic {
        let others = events.filter(|e: Event| !(e.source is Pic));
        match event {
            Some(vector) => if vector == crate::exit::NMI_VECTOR {
                others.insert(Event { source: IrqSource::Vmm, vector })
            } else {
                others.insert(Event { source: IrqSource::Pic, vector })
            },
            None => others,
        }
    } else {
        match event {
            Some(vector) => events.insert(Event { source: IrqSource::Vmm, vector }),
            None => events,
        }
    }
}

/// The VMM sets the state of an idle VP. Writing the TSC sets the partition's TSC offset to
/// `offset` instead: hv computes it from the host's TSC, which the model leaves out, so
/// SetVpState's output reports it. Writing the hypercall page's registers sets the partition's
/// page (`set_page`), which hv keeps for the partition as a whole. In a stage B partition, a write
/// of the internal activity state or of the `APIC` state drops the VP's latched INIT and SIPI
/// (`unlatched`). The IRR's words stand for the VP's events: they replace the vLAPIC's events of
/// their vectors, but not the PIC's (`abi::apic::set_irr`), and the VP stores the other registers
/// (`abi::apic::kept`). In a stage A partition, the held events' registers stand for the VP's
/// events (`abi::held::write`), and the VP stores the others (`abi::held::kept`).
pub open spec fn set_state(
    s: State,
    v: VpRef,
    regs: Regs,
    activity: Activity,
    offset: int,
) -> State {
    let apic = s.partitions[v.partition].apic;
    let stored = if apic {
        crate::abi::apic::kept(regs)
    } else {
        crate::abi::held::kept(regs)
    };
    let events = if apic {
        crate::abi::apic::set_irr(unlatched(s.vp(v).events, regs), regs)
    } else {
        crate::abi::held::write(s.vp(v).events, regs)
    };
    let t = s.with_vp(
        v,
        Vp {
            regs: s.vp(v).regs.union_prefer_right(own_regs(stored).remove(tsc_register())),
            activity,
            events,
            ..s.vp(v)
        },
    );
    let u = if regs.contains_key(tsc_register()) {
        let part = t.partitions[v.partition];
        t.with_partition(
            v.partition,
            Partition {
                props: part.props.insert(
                    crate::hypercall::partition::tsc_offset_property(),
                    offset,
                ),
                ..part
            },
        )
    } else {
        t
    };
    if regs.dom().disjoint(page_registers()) {
        u
    } else {
        let part = u.partitions[v.partition];
        u.with_partition(
            v.partition,
            Partition { hypercall_page: set_page(part.hypercall_page, regs), ..part },
        )
    }
}

/// A stage B SetVpState of `regs` replaces the VP's latched INIT and SIPI (`exit::latched`): it
/// writes the internal activity state, which the decoding keeps even when the VP already has that
/// activity, or the `APIC` state, which `abi::apic::APIC_BLOB` marks (docs/abi.md, "Stage B"). No
/// other write does, not even `ApicBase`'s, whose change of mode may reset the vLAPIC: its fold
/// names neither.
pub open spec fn clears_latches(regs: Regs) -> bool {
    ||| regs.contains_key(
        crate::abi::reg(hv_abi_verus::register::register_name::INTERNAL_ACTIVITY_STATE),
    )
    ||| regs.contains_key(crate::abi::apic::APIC_BLOB)
}

/// A stage B VP's pending events `events` once SetVpState of `regs` drops its latched INIT and
/// SIPI, if the write replaces them (`clears_latches`): a VP that the VMM leaves waiting for a SIPI
/// then waits for a new one. It's opaque, as the latches' other steps are, so that SetVpState's
/// effect doesn't bring its filter into every proof that unfolds the calls' effects.
#[verifier::opaque]
pub open spec fn unlatched(events: Set<Event>, regs: Regs) -> Set<Event> {
    if clears_latches(regs) {
        events.filter(|e: Event| !(is_init(e) || is_sipi(e)))
    } else {
        events
    }
}

/// The partition's synthetic MSRs' registers (TLFS `HvRegisterHypercall`, `HvRegisterGuestOsId`
/// and `HvRegisterReferenceTsc`): the hypercall page's two MSRs and the reference TSC MSR, which a
/// VMM reads and writes through any VP of a child whose page hv keeps (`kept_register`), for the
/// partition as a whole (docs/abi.md, "The hypercall page's registers"). Which calls may name them
/// is the decoding's.
pub open spec fn page_registers() -> Set<RegId> {
    set![
        crate::abi::reg(hv_abi_verus::register::register_name::HYPERCALL),
        crate::abi::reg(hv_abi_verus::register::register_name::GUEST_OS_ID),
        crate::abi::reg(hv_abi_verus::register::register_name::REFERENCE_TSC)
    ]
}

/// `n` is a register of `page_registers` whose page hv keeps for partition `part`: the hypercall
/// page's while hv keeps that page (`exit::keeps_page`), and the reference TSC MSR's while it
/// keeps the reference TSC page (`exit::time::keeps_tsc_page`).
pub open spec fn kept_register(part: Partition, n: RegId) -> bool {
    &&& page_registers().contains(n)
    &&& if n == crate::abi::reg(hv_abi_verus::register::register_name::REFERENCE_TSC) {
        crate::exit::time::keeps_tsc_page(part)
    } else {
        crate::exit::keeps_page(part)
    }
}

/// The registers of `page_registers` of partition `part`, with its values.
pub open spec fn page_regs(part: Partition) -> Regs {
    map![
        crate::abi::reg(hv_abi_verus::register::register_name::HYPERCALL) => part.hypercall_page.msr as int,
        crate::abi::reg(hv_abi_verus::register::register_name::GUEST_OS_ID) => part.hypercall_page.guest_os_id as int,
        crate::abi::reg(hv_abi_verus::register::register_name::REFERENCE_TSC) => part.hypercall_page.reference_tsc as int
    ]
}

/// The registers of `regs` that a VP keeps itself: all but the partition's synthetic MSRs'. A
/// write of none of those keeps them all.
pub open spec fn own_regs(regs: Regs) -> Regs {
    if regs.dom().disjoint(page_registers()) {
        regs
    } else {
        regs.remove_keys(page_registers())
    }
}

/// What GetVpState reads of registers `ids` of VP `v`, with the register page's dirty fields
/// `dirty` over the VP's own: the VP's registers, and the synthetic MSRs' from its partition. A
/// read of none of those reads the VP's alone. In a stage B partition, CR8, IA32_TSC_DEADLINE,
/// and the internal activity state read as the VP's APIC and activity give them
/// (`abi::apic::derived`), and in a stage A one, the held events' registers read as the VP's
/// pending events give them (`abi::held::read`).
pub open spec fn read_regs(s: State, v: VpRef, ids: Set<RegId>, dirty: Regs) -> Regs {
    let own = if s.partitions[v.partition].apic {
        s.vp(v).regs.union_prefer_right(dirty).union_prefer_right(
            crate::abi::apic::derived(s.vp(v)),
        )
    } else {
        crate::abi::held::read(s.vp(v).regs.union_prefer_right(dirty), s.vp(v).events, ids)
    };
    if ids.disjoint(page_registers()) {
        own.restrict(ids)
    } else {
        own.union_prefer_right(page_regs(s.partitions[v.partition])).restrict(ids)
    }
}

/// Partition `part` takes the synthetic MSRs' registers of `regs`: a hypercall MSR that enables
/// the page, or moves an enabled one, names a guest page that the child maps with write access,
/// where hv writes the page as the guest's write would (`exit::page_mapped`), and a reference TSC
/// MSR likewise (`exit::time::tsc_page_mapped`), as the guest's WRMSR of it would. The VMM may set
/// any value without a reserved bit (`abi::value_valid`), the hypercall MSR's lock bit included,
/// so that it can restore or reset the pages.
pub open spec fn page_regs_valid(part: Partition, regs: Regs) -> bool {
    let h = crate::abi::reg(hv_abi_verus::register::register_name::HYPERCALL);
    let t = crate::abi::reg(hv_abi_verus::register::register_name::REFERENCE_TSC);
    &&& regs.contains_key(h) ==> crate::exit::page_mapped(part, regs[h] as nat)
    &&& regs.contains_key(t) ==> crate::exit::time::tsc_page_mapped(part, regs[t] as nat)
}

/// Hypercall page `page`, which holds the partition's synthetic MSRs, once SetVpState writes
/// their registers of `regs`.
pub open spec fn set_page(page: HypercallPage, regs: Regs) -> HypercallPage {
    let h = crate::abi::reg(hv_abi_verus::register::register_name::HYPERCALL);
    let g = crate::abi::reg(hv_abi_verus::register::register_name::GUEST_OS_ID);
    let t = crate::abi::reg(hv_abi_verus::register::register_name::REFERENCE_TSC);
    HypercallPage {
        guest_os_id: if regs.contains_key(g) {
            regs[g] as nat
        } else {
            page.guest_os_id
        },
        msr: if regs.contains_key(h) {
            regs[h] as nat
        } else {
            page.msr
        },
        reference_tsc: if regs.contains_key(t) {
            regs[t] as nat
        } else {
            page.reference_tsc
        },
    }
}

/// The VMM sets CPUID results of VP `v`, merged into its table. The registers that the change
/// resets (`cpuid_reset_regs`) leave the VP's map, so they hold their reset values again.
pub open spec fn set_cpuid(
    s: State,
    v: VpRef,
    entries: Map<CpuidKey, (nat, nat, nat, nat)>,
) -> State {
    let cpuid = s.vp(v).cpuid.union_prefer_right(entries);
    let regs = s.vp(v).regs.remove_keys(cpuid_reset_regs(s.vp(v).cpuid, cpuid));
    s.with_vp(v, Vp { cpuid, regs, ..s.vp(v) })
}

/// Stage A events and the VMM's NMI pend directly; only a stage B fixed interrupt carries its
/// vLAPIC receipt (`hypercall::output`).
pub open spec fn assertion_receipt(out: Output) -> Receipt {
    match out {
        Output::Interrupt { receipt } => receipt,
        _ => Receipt::Pend,
    }
}

pub open spec fn assert_interrupt(s: State, v: VpRef, vector: nat, out: Output) -> State {
    let e = Event { source: IrqSource::Vmm, vector };
    s.with_vp(v, crate::env::received(s.vp(v), v, e, assertion_receipt(out)))
}

} // verus!
