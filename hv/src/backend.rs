// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's virtualization backends (docs/architecture/svm-backend.md, "hv's wiring"): what hv's glue
//! needs of the processor extension that runs its guests, so that the glue is generic over it. VMX
//! (`Vmx`) and SVM (`Svm`) are the instances, and boot picks one by the bootstrap processor's
//! vendor (`pick`). The children's glue (`world`) needs the backend's control blocks and
//! processors, the parts that every child's block shares, and its own statics; the root's glue
//! (`root::run`) needs each CPU's processor, readied for the root's vCPU, that vCPU's control
//! block, and the root's statics: the partition table, which holds the root's identity tables in
//! the backend's format, and what the root's vCPUs share, with the backend's root filter.
//! `RootBackend` extends the trait with those.

use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use hv_abi::diag::EXIT_REASONS;
use hv_paging::ept::Ept;
use hv_paging::npt::Npt;
use hv_partition::root::msr::Vendor;
use hv_svm::processor::Runner;
use hv_virt::block::ControlBlock;
use hv_virt::caps::{Caps, Intercepts, Native};
use hv_virt::exit::{Exit, ExitInfo};
use hv_virt::filter::FilterPolicy;
use hv_virt::guest::{Reg, Segment};
use hv_virt::processor::Processor;
use hv_vmx::block::Block;
use hv_vmx::cpu::Cpu;
use hv_vmx::filter::Filter;
use hv_vp::directory::slot::Claim;
use hv_vp::record::Record;
use hv_vp::signal;
use hv_vp::stats::svm_reason;
use hv_vp::switch::ChildFilter;

use crate::hypercall::{self, Tables};
use crate::log::error;
use crate::percpu::PerCpu;
use crate::ports::space::ChildFormat;
use crate::svm::Wiring;
use crate::world::{self, Frames, World};
use crate::{mitigation, percpu, root, svm, vmx};

/// A virtualization backend, as hv's glue uses it.
pub trait Backend: Sized + 'static {
    /// The backend's name, for hv's log.
    const NAME: &'static str;

    /// A guest's control block (VMX: a VMCS).
    type Block: ControlBlock + 'static;

    /// A CPU in the backend's operation, on which a guest's control block may be current.
    type Cpu: Processor<Block = Self::Block>;

    /// What every child VP's control block shares, which hv builds once, at boot, and which every
    /// CPU's dispatches read at once.
    type Children: Sync + 'static;

    /// What a guest may run natively on the CPUs that run guests: nothing where none does.
    fn native() -> Native;

    /// What every child VP's control block shares, with the children's intercept filter `filter`,
    /// from the bootstrap processor, which runs this before it runs the root; or None, once it has
    /// logged why, where children can't run.
    fn children(filter: &ChildFilter) -> Option<Self::Children>;

    /// The exits that the CPUs force on (`hv_vp::vps::Blocks::forced`).
    fn forced(children: &Self::Children) -> Intercepts;

    /// The children's filter that `children` built the backend's maps from, which DispatchVp asks
    /// which MSRs' accesses exit.
    fn exits(children: &Self::Children) -> ChildFilter;

    /// A new control block for a child's VP in the frame at physical address `region`, which
    /// shares `children` (`hv_vp::vps::Blocks::fresh`).
    ///
    /// # Safety
    ///
    /// `region` is a frame that the caller just took from hv's pool for the block.
    unsafe fn fresh(children: &Self::Children, region: u64) -> Self::Block;

    /// Lets go of a child's VP's control block that no CPU runs, before its frame goes back to
    /// hv's pool (`hv_vp::vps::Blocks::retire`), and of what it holds of the hardware with it.
    fn retire(block: Self::Block);

    /// The children's statics for this backend: the directory of their VPs and their blocks'
    /// shared parts.
    fn world() -> &'static World<Self>;

    /// Parks VP `vp` of child `partition` shut under the partition table's lock, with `claim`,
    /// what the dispatch that found it shut down, or that it shut down in, kept of it
    /// (`hv_partition`'s `Partitions::park_shut`).
    fn park_shut(partition: u64, vp: u64, claim: Claim<Record<Self::Block>, Frames<Self>>);

    /// Writes a VP's SYSCALL MSRs and KernelGsBase, `msrs`, the first five of
    /// `hv_vp::switch::SWITCHED_MSRS`, into its control block `block` for its next run, where the
    /// world switch loads them from there (hv-virt's `ControlBlock::syscall_in_block`; SVM:
    /// VMLOAD), keeping everything else that hv-virt's view of the block shows, and its placement,
    /// canonical form, and filter. Nothing elsewhere: where the VM transitions leave these MSRs
    /// (VMX), DispatchVp switches them with WRMSR.
    fn set_syscall_msrs(block: &mut Self::Block, msrs: [u64; 5]);

    /// A VP's SYSCALL MSRs and KernelGsBase, in `SWITCHED_MSRS` order, as its control block
    /// `block` holds them after a run, where the world switch saves them there (SVM: VMSAVE).
    /// Nothing calls it elsewhere.
    fn syscall_msrs(block: &Self::Block) -> [u64; 5];

    /// Whether the backend's CPUs reserve IA32_STAR's bits 31:0, as Intel 64 processors do, whose
    /// WRMSR raises #GP where they're set, so that DispatchVp refuses a VP whose STAR sets them
    /// (`world::msr_rules`, `hv_vp::exits::msrs_loadable`), rather than hold legacy mode's
    /// SYSCALL target EIP there, as AMD's processors do.
    const STAR_LOW_RESERVED: bool;

    /// Whether each child's VP takes a VP tag of its own (`hv_vp::tags::own_vp_tag`), which the
    /// backend's processors use as it is, rather than the children's shared one, which they map to
    /// tags of their own on each CPU: the VP directory's slots keep the tag for good
    /// (`hv_vp::directory::Directory::new`).
    const OWN_VP_TAGS: bool;

    /// A WRMSR of `value` to the synthetic MSR `msr` that places a page, the hypercall page's or the
    /// reference TSC page's, by a VP of child `partition`, under the partition table's lock:
    /// whether the child takes `value` (hv-partition's `Partitions::write_page_msr`), which writes
    /// the page, then the partition's MSRs and their mirror in the VP directory, before the lock is
    /// released. DispatchVp's glue calls it only from the run's `Host::page_msr`.
    fn page_msr(partition: u64, msr: u32, value: u64) -> bool;

    /// The index at which hv's exit statistics count exit `info` (`stats::exit`, Stats' exits
    /// scope), from `info` alone: the VMX basic exit reason, or under SVM the one that VMX gives
    /// the same kind of exit, or `EXIT_OTHER` for a kind that VMX has none for (hv-vp's
    /// `stats::svm_reason`); None for an exit that hv doesn't count, such as an entry that the
    /// gate held back (`Exit::Gated`).
    fn stats_reason(info: &ExitInfo) -> Option<usize>;

    /// Takes, in hv's NMI handler, the NMI that made the CPU's guest exit (`Exit::Nmi`), if the
    /// exit left it to hv: VMX's VM exit consumes the NMI and leaves NMIs blocked, so it raises
    /// vector 2 (`root::reflect_nmi`); SVM's #VMEXIT leaves it pending, and STGI has delivered it
    /// to the handler already, so it does nothing. The root's loop, DispatchVp's glue, and the
    /// child smoke test call it for each `Exit::Nmi`, and the latter two also for each NMI's exit
    /// that the processor gave up (`Processor::given_up`).
    ///
    /// # Safety
    ///
    /// The CPU's last exit was an NMI's: `Exit::Nmi`, or one that the processor gave up. If that
    /// exit consumed the NMI, as VMX's does, leaving NMIs blocked until an IRET, nothing has
    /// unblocked them since.
    unsafe fn take_nmi();

    /// Hands processor `cpu` the partition whose blocks it runs from now on, `partition`, for what
    /// the processor does by itself between hv's glue's calls: under SVM, the memory that its
    /// instruction fetch reads and the work before each VMRUN that it makes again by itself
    /// (`svm::Wiring`); VMX's processor needs neither. DispatchVp hands it the child's partition
    /// for the run, and the root's back after it.
    ///
    /// # Safety
    ///
    /// `partition` is the root's (`hv_vp::shootdown::ROOT`), or a child's for the dispatch of one
    /// of the child's VPs on this CPU, from right before hv-vp's `dispatch` runs it until the
    /// caller hands the root's back, right after `dispatch` returns: SVM's fetch port then reads
    /// that child's memory at the nested root of the block that runs (`world::fetch::ChildPort`).
    unsafe fn wire(cpu: &mut Self::Cpu, partition: u16);
}

/// Intel's VMX (hv-vmx), the backend that runs the root and children on Intel's processors.
pub struct Vmx;

impl Backend for Vmx {
    const NAME: &'static str = "VMX";

    type Block = Block;

    type Cpu = Cpu;

    type Children = world::Children;

    fn native() -> Native {
        world::vmx_native()
    }

    fn children(filter: &ChildFilter) -> Option<world::Children> {
        world::vmx_children(filter)
    }

    fn forced(children: &world::Children) -> Intercepts {
        world::vmx_forced(children)
    }

    fn exits(children: &world::Children) -> ChildFilter {
        world::vmx_exits(children)
    }

    unsafe fn fresh(children: &world::Children, region: u64) -> Block {
        // SAFETY: as the caller guarantees.
        unsafe { world::vmx_fresh(children, region) }
    }

    fn retire(block: Block) {
        // The block's VMCS region goes back from the hardware to hv, and its frame to hv's pool
        // with the VP's other frames, so the permission that comes back goes unused.
        let _ = block.retire(&percpu::handle());
    }

    fn world() -> &'static World<Self> {
        &world::VMX_WORLD
    }

    fn park_shut(partition: u64, vp: u64, claim: Claim<Record<Block>, Frames<Self>>) {
        world::park_shut::<Self>(partition, vp, claim);
    }

    /// VMX's transitions leave the SYSCALL MSRs and KernelGsBase alone, so hv switches them.
    fn set_syscall_msrs(_: &mut Block, _: [u64; 5]) {}

    fn syscall_msrs(_: &Block) -> [u64; 5] {
        [0; 5]
    }

    /// VMX's CPUs are Intel 64 processors, and hv's switch loads STAR with WRMSR.
    const STAR_LOW_RESERVED: bool = true;

    /// The VMCS's VPID is the VP's tag (`hv_vmx::block::Block::set_translation`): a VPID per VP.
    const OWN_VP_TAGS: bool = true;

    fn page_msr(partition: u64, msr: u32, value: u64) -> bool {
        world::page_msr::<Self>(partition, msr, value)
    }

    /// The basic exit reason, bits 15:0 of the exit-reason field, so that a VM-entry failure
    /// counts under its own.
    fn stats_reason(info: &ExitInfo) -> Option<usize> {
        let basic = (info.reason & 0xffff) as usize;
        (info.exit != Exit::Gated && basic < EXIT_REASONS).then_some(basic)
    }

    unsafe fn take_nmi() {
        // SAFETY: as the caller guarantees, the CPU's last VM exit was an NMI's, which consumed the
        // NMI and left NMIs blocked, and nothing has unblocked them since.
        unsafe { root::reflect_nmi() };
    }

    /// Nothing: VMX's processor does nothing by itself between the glue's calls.
    unsafe fn wire(_: &mut Cpu, _: u16) {}
}

/// The root's backend, as the bootstrap processor picked it (`pick`): true for SVM. Every CPU takes
/// this one, whatever its own CPUID says, so that an AP whose CPUID differs still finds the root's
/// shared state published, and `runs_guests` turns it away there.
static SVM_ROOT: AtomicBool = AtomicBool::new(false);

/// CPUID.0's vendor on Intel's processors, "GenuineIntel", in EBX, EDX, and ECX.
const GENUINE_INTEL: [u32; 3] = [0x756e_6547, 0x4965_6e69, 0x6c65_746e];

/// Picks the root's backend by the vendor of the bootstrap processor, whose data is `cpu`, as the
/// processor recorded it for its mitigations (`mitigation::enumerate`), before it starts the APs,
/// and publishes it for them (svm-backend.md, "hv's wiring"): SVM on AMD's and Hygon's processors,
/// by the test that also picks AMD's speculation mitigations and the VMMCALL of the children's
/// hypercall pages (hv-vp's verified `Enumerated::amd`), and VMX on Intel's. Each backend then runs
/// the root only where its own checks pass. Returns the vendor whose backend it picked, the one
/// whose MSRs the root's policy follows (`RootBackend::VENDOR`), or None, once it has logged why,
/// on another vendor's processor, where hv runs no root.
pub fn pick(cpu: &PerCpu) -> Option<Vendor> {
    let bsp = mitigation::enumerated(cpu.index as usize);
    let vendor = if bsp.amd() {
        Some(Vendor::Amd)
    } else if bsp.vendor == GENUINE_INTEL {
        Some(Vendor::Intel)
    } else {
        let mut name = [0u8; 12];
        let (words, _) = name.as_chunks_mut::<4>();
        for (bytes, word) in words.iter_mut().zip(bsp.vendor) {
            *bytes = word.to_le_bytes();
        }
        error!(
            "no root to run: the processor's vendor, \"{}\", is neither AMD's, Hygon's, nor \
             Intel's",
            name.escape_ascii()
        );
        None
    };
    SVM_ROOT.store(vendor == Some(Vendor::Amd), Ordering::Release);
    vendor
}

/// Whether the root runs under SVM, as the bootstrap processor picked it (`pick`).
pub fn svm_root() -> bool {
    SVM_ROOT.load(Ordering::Acquire)
}

/// AMD's SVM (hv-svm), the backend that runs the root on AMD's and Hygon's processors
/// (svm-backend.md, step 3), and children with it (item 4): what their VMCBs share is
/// `world::svm`'s.
pub struct Svm;

impl Backend for Svm {
    const NAME: &'static str = "SVM";

    type Block = hv_svm::block::Block;

    type Cpu = Runner<Wiring>;

    type Children = world::svm::Children;

    fn native() -> Native {
        svm::native()
    }

    fn children(filter: &ChildFilter) -> Option<world::svm::Children> {
        world::svm::children(filter)
    }

    fn forced(children: &world::svm::Children) -> Intercepts {
        world::svm::forced(children)
    }

    fn exits(children: &world::svm::Children) -> ChildFilter {
        world::svm::exits(children)
    }

    unsafe fn fresh(children: &world::svm::Children, region: u64) -> hv_svm::block::Block {
        // SAFETY: as the caller guarantees.
        unsafe { world::svm::fresh(children, region) }
    }

    fn retire(block: hv_svm::block::Block) {
        block.retire(percpu::handle());
    }

    fn world() -> &'static World<Self> {
        &world::SVM_WORLD
    }

    fn park_shut(
        partition: u64,
        vp: u64,
        claim: Claim<Record<hv_svm::block::Block>, Frames<Self>>,
    ) {
        world::park_shut::<Self>(partition, vp, claim);
    }

    /// VMLOAD and VMSAVE move them between the CPU and the VMCB around each run (APM Vol. 2
    /// §15.5.2), so the VMCB holds a VP's values. hv-svm's verified `Block::set_syscall_msrs`,
    /// which writes them there, keeps the rest of the view, the placement, the canonical form, and
    /// the filter.
    fn set_syscall_msrs(block: &mut hv_svm::block::Block, msrs: [u64; 5]) {
        block.set_syscall_msrs(msrs);
    }

    fn syscall_msrs(block: &hv_svm::block::Block) -> [u64; 5] {
        block.syscall_msrs()
    }

    /// AMD's processors hold legacy mode's SYSCALL target EIP in STAR's bits 31:0 (APM Vol. 2,
    /// "SYSCALL and SYSRET"), which a child's own WRMSR may set, and hv's switch leaves STAR to
    /// VMLOAD and VMSAVE.
    const STAR_LOW_RESERVED: bool = false;

    /// Each CPU's ASID pool maps a VP tag, with the nested root, to an ASID of the CPU's
    /// (`hv_svm::asid`), so the children keep the shared tag.
    const OWN_VP_TAGS: bool = false;

    fn page_msr(partition: u64, msr: u32, value: u64) -> bool {
        world::page_msr::<Self>(partition, msr, value)
    }

    /// The basic exit reason that VMX gives the same kind of exit (hv-vp's `stats::svm_reason`).
    fn stats_reason(info: &ExitInfo) -> Option<usize> {
        svm_reason(info.exit)
    }

    /// Nothing: SVM's #VMEXIT leaves the NMI pending, and the trampoline's STGI has delivered it
    /// to hv's NMI handler already, which returned with `iretq`.
    unsafe fn take_nmi() {}

    /// Sets the wiring's partition (`svm::Wiring::partition`), whose memory the processor's
    /// instruction fetch reads, and which the work before each VMRUN that it makes again by itself
    /// publishes and refreshes (`shootdown::reenter`).
    unsafe fn wire(cpu: &mut Runner<Wiring>, partition: u16) {
        cpu.wiring.partition = partition;
    }
}

/// What the root's glue (`root::run`) needs of a backend beyond the children's: each CPU's
/// processor, readied for the root's vCPU, that vCPU's control block, and the root's statics. VMX's
/// and SVM's are the instances.
pub trait RootBackend: Backend {
    /// The attributes that INIT and a SIPI leave in the root vCPU's CS (`hv_vp::signal`): 93H under
    /// VMX, as INIT leaves them, and 9BH under SVM, whose VMRUN requires a code segment there.
    const CS_ATTRIBUTES: u64;

    /// The vendor whose MSRs the root's MSR policy follows (`hv_partition::root::msr::Config`):
    /// Intel's under VMX, AMD's under SVM, the vendor whose processors `pick` picks the backend on.
    const VENDOR: Vendor;

    /// Whether children may run under the backend: both do, with the partition table's children's
    /// spaces in the backend's format (`hypercall::PartitionTable`), EPTs under VMX and NPTs under
    /// SVM. A backend that doesn't holds the root alone in its table, and `hypercall::start` stops
    /// hv where its directory would offer children.
    const RUNS_CHILDREN: bool;

    /// Whether the CPU's own CR0 takes the root's CR0.CD after the root's CR0 accesses that exit
    /// to hv's run loop (`root::cache_disable`). VMX's does: VM entry and VM exit leave CR0.CD as
    /// it is, so the CPU's is the one that the root runs with. SVM's doesn't: VMRUN loads the
    /// root's CR0 from its VMCB, and under nested paging, either the root's CR0.CD or hv's disables
    /// caching for the root's accesses (APM Vol. 2 §15.25.2, §15.25.9), so the root's own does what
    /// it asks for, and hv's stays clear. A copy would leave hv and the root running uncached until
    /// the root's next CR0 access that exits, whatever the root wrote to CD in between.
    const COPIES_CACHE_DISABLE: bool;

    /// The format of the root's identity tables and of the children's spaces, which the partition
    /// table holds (`root::RootSpace`, `ports::space::Space`): EPT under VMX, NPT under SVM, so
    /// that the root's and the children's formats are one in each backend's table.
    type Nested: ChildFormat;

    /// The root's intercept filter, which the root vCPUs' control blocks share: VMX's bitmaps, or
    /// SVM's permission maps.
    type Filter: Copy + Sync + 'static;

    /// The partition tables under this backend, one over each IOMMU vendor's root domain, each
    /// behind v0's one lock, of which `hypercall::start` starts one. Every use of a table goes
    /// through this (`hypercall::table`).
    fn partitions() -> &'static Tables<Self>;

    /// What the root's vCPUs share under this backend, which `root::share` publishes.
    fn root_shared() -> &'static root::Shared<Self::Filter>;

    /// The capabilities that the CPUs that run guests share, as the CPU that runs this sees them:
    /// None before the bootstrap processor publishes them, or if this CPU runs no guests.
    fn caps() -> Option<Caps>;

    /// The IA32_DEBUGCTL bits that every CPU that runs guests takes, for the root's MSR policy
    /// (`hv_partition::root::msr::Config`), once the bootstrap processor has published `caps`.
    /// SVM's has none to give: AMD's table lets the root set BTF alone.
    fn debugctl() -> u64;

    /// The root's intercept filter, once the backend's maps for it hold `policy`'s accesses that
    /// exit.
    ///
    /// # Safety
    ///
    /// Only the call to `root::share` that claimed what the root's vCPUs share calls this, once,
    /// before it publishes the filter. `policy` makes the guest's writes of the x2APIC ICR exit,
    /// as every filter must (T5).
    unsafe fn root_filter<P: FilterPolicy>(policy: &P) -> Self::Filter;

    /// Whether the CPU with index `index` runs guests: it's in the backend's operation, with the
    /// capabilities that the CPUs share.
    fn runs_guests(index: u32) -> bool;

    /// The processor of `cpu`, with the CPU's gate, `gate`, if the CPU is in the backend's
    /// operation.
    ///
    /// # Safety
    ///
    /// `cpu` is the calling CPU's own data, the bootstrap processor published the capabilities that
    /// the CPUs share, `gate` is the CPU's gate, and only the caller holds the CPU's processor from
    /// now on. The caller enters no guest through the processor before `prepare` has readied it and
    /// returned true.
    #[allow(
        clippy::mut_from_ref,
        reason = "the processor is the calling CPU's own, which only the caller holds from now on"
    )]
    unsafe fn processor(
        cpu: &'static PerCpu,
        gate: &'static AtomicU32,
    ) -> Option<&'static mut Self::Cpu>;

    /// Readies `processor`, the processor of `cpu`, for the root's vCPU: the capabilities `caps`
    /// that the CPUs share, and hv's speculation controls. Returns false where the CPU can't take
    /// hv's speculation controls, which leaves it no root vCPU.
    ///
    /// # Safety
    ///
    /// `processor` is the calling CPU's own, before the CPU first enters a guest, and the bootstrap
    /// processor shared the mitigations before it published what the root's vCPUs share.
    unsafe fn prepare(cpu: &'static PerCpu, processor: &mut Self::Cpu, caps: Caps) -> bool;

    /// The root vCPU's control block on the CPU with index `index`, whose processor is
    /// `processor`, from what the root's vCPUs share, `record`.
    fn root_block(
        index: usize,
        processor: &mut Self::Cpu,
        record: &root::Record<Self::Filter>,
    ) -> Self::Block;

    /// Logs what the backend knows of the unsupported exit with which `processor`'s last run of
    /// `block`, the root vCPU on the CPU with index `index`, ended, beyond its reason, before hv
    /// stops: VMX's block holds the guest state that the exit saved, or the state from before the
    /// entry where the entry put that back, so VMX logs its CS:RIP and the registers that an MSR
    /// access or CPUID reads, and the exit's raw fields, which the processor keeps
    /// (`hv_vmx::cpu::Cpu::refused`), while SVM logs what the run knew of the exit
    /// (`svm::Wiring::log_refused`), since the run puts the block back as it was before its last
    /// VMRUN where it gives up on an exit.
    fn log_unsupported(processor: &Self::Cpu, block: &Self::Block, index: usize);
}

impl RootBackend for Vmx {
    const CS_ATTRIBUTES: u64 = signal::SEGMENT_ATTRIBUTES;

    const VENDOR: Vendor = Vendor::Intel;

    const RUNS_CHILDREN: bool = true;

    const COPIES_CACHE_DISABLE: bool = true;

    type Nested = Ept;

    type Filter = Filter;

    fn partitions() -> &'static Tables<Self> {
        &hypercall::VMX_PARTITIONS
    }

    fn root_shared() -> &'static root::Shared<Filter> {
        &root::VMX_SHARED
    }

    fn caps() -> Option<Caps> {
        vmx::shared()
    }

    fn debugctl() -> u64 {
        vmx::debugctl()
    }

    unsafe fn root_filter<P: FilterPolicy>(policy: &P) -> Filter {
        // SAFETY: as the caller guarantees.
        unsafe { root::vmx_filter(policy) }
    }

    fn runs_guests(index: u32) -> bool {
        vmx::runs_guests(index)
    }

    unsafe fn processor(
        cpu: &'static PerCpu,
        gate: &'static AtomicU32,
    ) -> Option<&'static mut Cpu> {
        // SAFETY: as the caller guarantees.
        let vmx = unsafe { cpu.vmx_mut() }?;
        vmx.set_gate(gate);
        Some(vmx)
    }

    unsafe fn prepare(cpu: &'static PerCpu, vmx: &mut Cpu, caps: Caps) -> bool {
        vmx.share(caps, vmx::debugctl());
        // SAFETY: as the caller guarantees.
        unsafe { mitigation::apply(cpu, vmx) }
    }

    fn root_block(index: usize, vmx: &mut Cpu, record: &root::Record<Filter>) -> Block {
        root::vmx_block(index, vmx, record)
    }

    fn log_unsupported(vmx: &Cpu, block: &Block, index: usize) {
        error!(
            "root vCPU {index}: at CS:RIP {:#x}:{:#x}, RAX {:#x}, RCX {:#x}, RDX {:#x}",
            block.reg(Reg::Selector(Segment::Cs)),
            block.reg(Reg::Rip),
            block.reg(Reg::Gpr(0)),
            block.reg(Reg::Gpr(1)),
            block.reg(Reg::Gpr(2)),
        );
        match vmx.refused() {
            Some(refused) => error!("root vCPU {index}: {refused}"),
            None => error!("root vCPU {index}: no exit reached the processor"),
        }
    }
}

impl RootBackend for Svm {
    const CS_ATTRIBUTES: u64 = signal::CODE_ATTRIBUTES;

    const VENDOR: Vendor = Vendor::Amd;

    const RUNS_CHILDREN: bool = true;

    const COPIES_CACHE_DISABLE: bool = false;

    type Nested = Npt;

    type Filter = hv_svm::filter::Filter;

    fn partitions() -> &'static Tables<Self> {
        &hypercall::SVM_PARTITIONS
    }

    fn root_shared() -> &'static root::Shared<hv_svm::filter::Filter> {
        &root::svm::SHARED
    }

    fn caps() -> Option<Caps> {
        svm::shared()
    }

    fn debugctl() -> u64 {
        0
    }

    unsafe fn root_filter<P: FilterPolicy>(policy: &P) -> hv_svm::filter::Filter {
        // SAFETY: as the caller, `root::share`, guarantees, with the root's policy.
        unsafe { root::svm::filter(policy) }
    }

    fn runs_guests(index: u32) -> bool {
        svm::runs_guests(index)
    }

    unsafe fn processor(
        cpu: &'static PerCpu,
        gate: &'static AtomicU32,
    ) -> Option<&'static mut Runner<Wiring>> {
        // SAFETY: as the caller guarantees, with RFLAGS.IF clear, as hv runs, after every write of
        // the CPU's state that VMSAVE stores: the root's loop asks for the processor once hv has
        // set the CPU up, and nothing in hv writes that state afterwards. The caller enters no
        // guest through the runner before `prepare` has handed it hv's mitigations
        // (`mitigation::apply_svm`), which stay for every run. In test-child builds, the child
        // smoke test's runners ran guests on the CPU before, with the same mitigations
        // (`mitigation::svm_mitigations`).
        unsafe { svm::processor(cpu, gate) }
    }

    /// hv's speculation controls, through the runner (`mitigation::apply_svm`). The runner's CPU
    /// checks entries against its own capabilities, which are the bootstrap processor's
    /// (`svm::share`), so `caps` adds nothing.
    unsafe fn prepare(cpu: &'static PerCpu, runner: &mut Runner<Wiring>, _: Caps) -> bool {
        // SAFETY: as the caller guarantees.
        unsafe { mitigation::apply_svm(cpu, runner) }
    }

    fn root_block(
        index: usize,
        runner: &mut Runner<Wiring>,
        record: &root::Record<hv_svm::filter::Filter>,
    ) -> hv_svm::block::Block {
        root::svm::block(index, runner, record)
    }

    fn log_unsupported(runner: &Runner<Wiring>, _: &hv_svm::block::Block, index: usize) {
        runner.wiring.log_refused(index);
    }
}
