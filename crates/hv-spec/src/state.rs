// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The abstract state of the system (§4): partitions and their VPs, frame ownership, address
//! spaces, device domains, interrupt routes, the per-CPU invalidation state, and the platform.
use vstd::prelude::*;

use hv_hwspec::lapic::access::Apic;

use crate::intercepts::RootIntercepts;
use crate::prim::*;

#[cfg(verus_keep_ghost)]
mod spec;

#[cfg(verus_keep_ghost)]
pub mod proofs;

#[cfg(verus_keep_ghost)]
pub use spec::*;

verus! {

/// Who owns a host frame (§4.5). The frame table covers RAM and MMIO; the deposited pool is
/// its `HvPool` frames.
pub enum FrameState {
    /// hv's own memory (image, boot-time pool, stacks, tables), and the ranges and MMIO that hv
    /// keeps from the root, such as the IOMMU registers.
    Hv,
    /// A frame the root deposited for hv metadata: free when `user` is `None`, otherwise
    /// holding metadata (EPT tables, VMCSs, VP state) of partition `user`.
    HvPool { user: Option<PartitionId> },
    /// Root-owned RAM.
    Root,
    /// Root-owned RAM that is also mapped into child `child` (§4.5's `Shared(Root, P)`). A frame
    /// is shared with one child at most: children never share frames with each other (T1).
    Shared { child: PartitionId },
    /// Firmware-reserved RAM designated root-accessible (ACPI tables, RMRRs), and device MMIO,
    /// that hv passes through to the root.
    Reserved,
}

/// A partition's lifecycle phase.
pub enum Phase {
    /// Being set up: the VMM sets its properties, MSR policy, VPs, and their CPUID tables.
    Setup,
    /// Finalized: its VPs can run.
    Finalized,
}

/// The MSR policy that the VMM sets for a child (§4.6).
pub struct Policy {
    /// The MSRs hv handles; accesses to any other MSR exit to the VMM.
    pub msrs: Set<nat>,
}

/// Where an interrupt or event comes from (T5).
pub enum IrqSource {
    /// A VP, through its virtual APIC: an IPI, or its own timer.
    Vp { from: VpRef },
    /// The root, as a child's VMM: an asserted interrupt or an injected event.
    Vmm,
    /// The VMM's PIC, in a partition whose APICs hv keeps (stage B, `Partition::apic`): an
    /// external interrupt that the VMM leaves in the VP's run page, outside the vLAPIC's IRR,
    /// which hv injects ahead of the vLAPIC's vectors (docs/abi.md, "Stage B").
    Pic,
    /// A device, through an interrupt route.
    Device { device: DeviceId },
    /// The platform, for the root only: an NMI that no hv mailbox explains, re-injected into
    /// the root as a virtual NMI (§4.3).
    Platform,
}

/// An interrupt or event waiting for injection.
pub struct Event {
    pub source: IrqSource,
    /// The interrupt vector, or 2 for an NMI.
    pub vector: nat,
}

/// The receiver's part of an interrupt delivery, recorded in the step, not returned on the wire.
pub enum Receipt {
    /// An ordinary pending event, or a latched INIT or SIPI.
    Pend,
    /// A disabled receiver ignored the interrupt without changing even its pending sources.
    Dropped,
    /// A stage B fixed receive, including any error interrupt, left these APIC registers.
    Fixed { apic: Apic },
}

/// A VP's run-owner state (§4.4): a VP runs on at most one CPU at a time.
pub enum RunState {
    Idle,
    Running { cpu: CpuId },
}

/// A VP's activity state.
pub enum Activity {
    Active,
    /// Waiting for a SIPI, after an INIT.
    WaitForSipi,
    /// Stopped by a triple fault.
    Shutdown,
    /// Halted, in a partition whose APICs hv keeps (stage B, `Partition::apic`), until it has an
    /// event that it can take. In stage A, the VMM keeps a child's halts, so no VP is halted.
    Halted,
}

/// The key of an entry in a VP's CPUID table (§4.6): a leaf, and the subleaf if the leaf's
/// results depend on it (the ABI's "subleaf significant" flag). An entry without a subleaf
/// answers CPUID for every subleaf of its leaf that has no entry of its own.
pub struct CpuidKey {
    pub leaf: nat,
    pub subleaf: Option<nat>,
}

/// A virtual processor.
pub struct Vp {
    pub run: RunState,
    pub activity: Activity,
    pub regs: Regs,
    /// Interrupts and events waiting for injection.
    pub events: Set<Event>,
    /// The CPUID results (EAX, EBX, ECX, EDX) that the VMM sets for the VP (§4.6). They're per
    /// VP, since leaves 1, 0Bh, and 1Fh carry its APIC ID.
    pub cpuid: Map<CpuidKey, (nat, nat, nat, nat)>,
    /// The root frames of the VP's run page, where hv writes the VP's exit messages (§4.6). Root
    /// VPs have none.
    pub run_page: Set<Frame>,
    /// The VMM asked for the interrupt window at the VP's current dispatch (the run page's
    /// request, which hv reads once per dispatch). Every return to the root clears it, so an idle
    /// VP's is false. In stage B, a halted VP whose window can open gets the window's exit
    /// (`exit::halt_decision`).
    pub window: bool,
}

/// The synthetic MSRs that the TLFS defines for the partition as a whole, as the guest last wrote
/// them: the hypercall page's (TLFS `HV_X64_MSR_GUEST_OS_ID` and `HV_X64_MSR_HYPERCALL`), and the
/// reference TSC page's (`HV_X64_MSR_REFERENCE_TSC`). hv keeps a fast path's for a child whose MSR
/// policy holds them: the hypercall page's with fast path 0, and the TSC page's with fast path 4
/// (docs/abi.md, "Enlightenment fast paths"); otherwise the VMM keeps them, and they stay zero here.
pub struct HypercallPage {
    /// The guest OS ID, which the guest sets to identify itself.
    pub guest_os_id: nat,
    /// The hypercall MSR, in the TLFS layout: the page is enabled (bit 0), locked (bit 1), at
    /// guest page bits 63:12.
    pub msr: nat,
    /// The reference TSC page's MSR, in the TLFS layout: the page is enabled (bit 0), at guest page
    /// bits 63:12.
    pub reference_tsc: nat,
}

/// A remote TLB flush in progress (the enlightenments' fast path 1): the VPs that the calling VP
/// still waits for, the targets that haven't entered since the call, and the reps that the call
/// completes, which the TLFS counts for the list forms.
pub struct Flush {
    pub targets: Set<VpIndex>,
    pub reps: nat,
}

/// A partition: the root, or a child.
pub struct Partition {
    pub phase: Phase,
    /// Properties, by the ABI's property identifiers.
    pub props: Map<nat, int>,
    pub policy: Policy,
    /// The TLFS hypercalls, by call code, that hv handles for the child's VPs instead of its VMM:
    /// its hypercall policy, which is empty when the partition is created, and fixed at
    /// finalization.
    pub hypercall_policy: Set<nat>,
    pub hypercall_page: HypercallPage,
    /// The VPs whose cached guest translations hv drops before it next enters them: the targets of
    /// the remote flushes that the partition's VPs called.
    pub stale: Set<VpIndex>,
    /// The remote flushes in progress, by calling VP.
    pub flushes: Map<VpIndex, Flush>,
    /// The partition's address space (its EPT): guest frames to host frames.
    pub aspace: Map<Gfn, Mapping>,
    /// The first guest frames of its large pages. Each maps the whole aligned 2 MiB range from
    /// there as one EPT leaf, and only unmapping the whole range removes it.
    pub large: Set<Gfn>,
    pub vps: Map<VpIndex, Vp>,
    /// The EPT generation, renewed whenever a translation is removed or loses rights (§4.5).
    pub ept_gen: nat,
    /// hv keeps the partition's APICs (stage B), as its VMM asked when it created the partition,
    /// for the partition's lifetime (docs/abi.md, "Stage B: hv's APIC for children"). The root,
    /// and a child created without the flag, are stage A: a child's VMM keeps its APICs.
    pub apic: bool,
}

/// A device domain: the DMA translations of the devices assigned to it.
pub struct Domain {
    /// The partition whose devices use the domain.
    pub owner: PartitionId,
    /// DMA translations, by guest frame of the owner.
    pub map: Map<Gfn, Mapping>,
}

/// A route that delivers a device's interrupt to a VP (interrupt remapping or posting).
pub struct IrqRoute {
    pub device: DeviceId,
    pub target: VpRef,
    pub vector: nat,
}

/// What a CPU runs.
pub enum CpuMode {
    /// Its root VP: root VP `c` on CPU `c`.
    Root,
    /// A child VP, which the CPU's root VP dispatched with a VMCALL `vmcall_len` bytes long. hv
    /// completes that VMCALL once the VP exits to the root, so the root VP resumes past it.
    Child { vp: VpRef, vmcall_len: nat },
}

/// A translation that a CPU may have cached for a partition. It's cached under the partition's
/// identifier, which stands for the hardware tags of its translations (its EPT root and VPIDs):
/// the refinement maps each tag to the partition that holds it, so reusing a tag means reusing an
/// identifier (T4).
pub struct TlbEntry {
    pub partition: PartitionId,
    pub gfn: Gfn,
    pub mapping: Mapping,
}

/// A translation that an IOMMU may have cached for a device domain.
pub struct IotlbEntry {
    pub domain: DomainId,
    pub gfn: Gfn,
    pub mapping: Mapping,
}

/// A physical CPU and its invalidation state.
pub struct Cpu {
    pub mode: CpuMode,
    /// For each partition, the EPT generation this CPU last flushed (absent: none yet).
    pub flushed: Map<PartitionId, nat>,
    /// The translations this CPU may hold in its TLBs.
    pub tlb: Set<TlbEntry>,
}

/// The virtualization extension that hv's backend drives on the platform's processors. T3's
/// intercepts depend on it (`intercepts::confines`): each one leaves its own state and
/// instructions to hv.
pub enum Backend {
    /// Intel's VMX (hv-vmx).
    Vmx,
    /// AMD's SVM (hv-svm, M8).
    Svm,
}

/// The platform as hv found and set it up at boot (§4.2, docs/threat-model.md). No step changes
/// it.
pub struct Platform {
    /// The chipset's memory decode and the IOMMUs' register windows are fixed. The host
    /// bridge's lock bits are closed, which fixes decode registers such as TOLUD, TOUUD, the remap
    /// range, and TSEG. MSR_BIOS_DONE's IA_UNTRUSTED is set too, which makes every host-bridge
    /// register that the OS may write read-only outside SMM, the ones without a lock bit included:
    /// MCHBAR, PCIEXBAR, and the VT-d register windows. hv refuses to start otherwise, so it
    /// supports only the families that have IA_UNTRUSTED, unless a development-only override
    /// waives the check. So the root can't use the devices and MMIO it owns to change how memory
    /// decodes or to bypass the IOMMUs, and it keeps PCI configuration (ports CF8h and CFCh, and
    /// ECAM) and the SMI command port.
    pub locked: bool,
    /// SMT is on, which takes an explicit opt-in. It's off by default: hv then starts every sibling
    /// thread once and parks it, so only one hardware thread per core runs partitions: no two of
    /// the CPUs that run guests (`guest_cpus`) share a core.
    pub smt: bool,
    /// The physical core of each CPU: a core's threads, the siblings that hv parks included, all
    /// map to that core.
    pub cores: Map<CpuId, nat>,
    /// The CPUs that run guests: the root's VPs, and children on those of them that can run
    /// children (`child_cpus`). They're the bootstrap processor and the APs that run root VPs, as
    /// hv's `sipi::root_cpus` counts them. Every other CPU, such as an SMT sibling that hv parks,
    /// stays in its root VP, which never runs, so it makes no step.
    pub guest_cpus: Set<CpuId>,
    /// The TSC's frequency, in Hz, which hv calibrates at boot (from CPUID leaves 15h and 16h, or
    /// by counting TSC ticks against the PM timer or the HPET) and reports in its discovery leaves.
    pub tsc_frequency: nat,
    /// The most partitions that hv hosts at once, the root's included, so at most one less child
    /// (an owner decision). hv.toml sets it, 256 by default and at most 16,384, hv-mm's limit; hv
    /// reports it in its discovery leaves.
    pub partition_cap: nat,
    /// The VP states that the platform's CPUs, with hv's controls, can enter: whether a VP with
    /// those registers and that activity passes the VM-entry checks (T8). DispatchVp enters a VP
    /// only in such a state (`hypercall::vp::state_valid`), and checks the state that a stage B VP's
    /// latched INIT or SIPI gives it too, before it applies them (`hypercall::vp::latched_valid`).
    /// It depends on the CPUs' capabilities and hv's controls, both fixed at boot. The model leaves it open, so that it stays free of
    /// any one virtualization architecture: the refinement's abstraction fixes it to the set that
    /// hv-vp's dispatch accepts, which the VP port defines once, when it starts, from the backend,
    /// the CPUs' shared entry capabilities, and hv's MSR rules (hv-partition's
    /// `Partitions::represents` and `Vps::enterable`, hv-vp's `record::spec::enterable`).
    /// Acceptance is a function of the registers and the activity because the backend keeps every
    /// other input of the checks in a canonical form (an orchestrator decision). DispatchVp's other
    /// refusals of a VP's registers leave the set too: in v0, 32-bit PAE paging mode, whose
    /// page-directory pointers no register holds; a pending interruption together with a pending
    /// event 0, which no exit leaves; a first delivery that VM entry couldn't make (docs/abi.md);
    /// and values of the MSRs that hv switches in software that the CPUs wouldn't load. XCR0 and
    /// the XSAVE state, which hv switches too, stay loadable: the set calls check them, and every
    /// parked VP's record keeps them loadable (hv-vp's `Record::parkable`). It's an `ISet`, since
    /// registers hold unbounded values and the checks leave most of them free, so infinitely many
    /// states pass.
    pub enterable: ISet<(Regs, Activity)>,
    /// The CPUs that can run children: DispatchVp runs a VP only on them, and refuses on the
    /// others (`hypercall::unavailable`). A VP's state and IA32_SPEC_CTRL value move with it from
    /// CPU to CPU, so hv runs children only on the CPUs whose CPUID reports what hv and its
    /// children rely on as the boot CPU's does: the state that it switches for children,
    /// IA32_SPEC_CTRL's controls, and the facts about speculation that a child's CPUID offers (hv's
    /// `world::xsave_same` and hv-vp's `mitigation`). On AMD on bare metal, a CPU must also be at
    /// or above v0's floor, Zen 2 (hv-vp's `Enumerated::runs_children`). Each CPU's answer is fixed
    /// by its CPUID. Only CPUs that run guests (`guest_cpus`) are among them: DispatchVp is a
    /// root VP's call, and a parked CPU's root VP makes none.
    pub child_cpus: Set<CpuId>,
    /// The virtualization extension that hv runs its guests with.
    pub backend: Backend,
    /// The root's intercepts, which hv sets at boot: which of the root's accesses run natively,
    /// and what hv does with the others. They keep the root from reaching past its address space
    /// and its domains through the processor and the platform (`intercepts::confines`, T3).
    pub root_intercepts: RootIntercepts,
    /// The frame of segment 0's ECAM page for bus 0, device 0, and function 0, from the MCFG, or
    /// `None` without one: the PCI function with DeviceID `d` (its bus, device, and function) has
    /// its configuration page at frame `ecam + d`. hv refuses to start where a function that it
    /// hides has no ECAM page there (`invariant::inv_platform`).
    pub ecam: Option<nat>,
    /// The frame of all ones that the root reads at the ECAM pages of the PCI functions that hv
    /// hides (`RootIntercepts::hidden`), or `None` while hv hides none. It's a frame that hv takes
    /// from its boot memory and the frame table labels reserved, never hv's, its pool's, or the
    /// root's RAM. The root's space maps it read-only at those pages and nowhere else, and its
    /// identity domain leaves it out (`root_space`, `root_domain`).
    pub ones: Option<Frame>,
    /// The enlightenments' fast paths that hv has, as discovery's fast-path leaf reports them: bit
    /// n is set when hv has fast path n of hv-abi's list (docs/abi.md, "Enlightenment fast
    /// paths"). A VMM can opt a child into these only (`hypercall::fast_path`).
    pub fast_paths: nat,
    /// hv runs stage B partitions, whose APICs it keeps, as discovery's features leaf reports
    /// (docs/abi.md, "Stage B: hv's APIC for children"). A VMM can create one only then
    /// (`Partition::apic`).
    pub apic: bool,
}

/// The abstract state of the system.
pub struct State {
    /// The frame ownership table (§4.5). It has a state for every frame below the CPU's
    /// physical-address limit (MAXPHYADDR), so that MMIO above RAM has one too. hv's table stores
    /// only the frames below max(4 GiB, the end of the memory map), and the refinement maps every
    /// frame above that to `Reserved`.
    pub frames: Map<Frame, FrameState>,
    pub partitions: Map<PartitionId, Partition>,
    pub domains: Map<DomainId, Domain>,
    /// The domain that translates each device's DMA; other devices are blocked.
    pub devices: Map<DeviceId, DomainId>,
    pub routes: Set<IrqRoute>,
    pub cpus: Map<CpuId, Cpu>,
    /// The translations the IOMMUs may hold in their IOTLBs.
    pub iotlb: Set<IotlbEntry>,
    /// The last EPT generation issued. Generations are never reused, so a partition that gets a
    /// recycled identifier still starts with a newer one than any CPU has flushed.
    pub last_gen: nat,
    pub platform: Platform,
}

} // verus!
