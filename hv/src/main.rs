//! hv, the hypervisor image that hvloader jumps to after ExitBootServices.

#![no_std]
#![no_main]

extern crate alloc;

mod acpi;
mod amdvi;
mod ap;
mod apic;
mod backend;
#[cfg(feature = "test-child")]
mod child_smoke;
mod entry;
mod exception;
mod frames;
mod gdt;
#[cfg(any(
    feature = "test-gp",
    feature = "test-db",
    feature = "test-ud",
    feature = "test-pf",
    feature = "test-crash",
    feature = "test-hang",
    feature = "test-mce",
    feature = "test-dma",
    feature = "test-takeover",
    feature = "test-firmware-loop",
    feature = "test-smi-stop",
    feature = "test-smi-lock"
))]
mod hooks;
#[cfg(not(feature = "test-root"))]
mod hvctl;
mod hypercall;
mod idt;
#[cfg(not(feature = "test-root"))]
mod linux;
mod locks;
mod log;
mod mce;
mod memory;
mod mitigation;
mod nmi;
mod paging;
mod percpu;
mod ports;
mod root;
mod shootdown;
#[cfg(feature = "test-shootdown")]
mod shootdown_smoke;
mod sipi;
mod smi;
mod smp;
mod stacks;
mod stats;
mod stop;
mod svm;
#[cfg(feature = "test-svm")]
mod svm_guest;
mod trampoline;
mod tsc;
mod validation;
mod vmx;
#[cfg(feature = "test-vmx")]
mod vmx_smoke;
mod vtd;
mod watchdog;
mod world;

use alloc::vec::Vec;
use core::panic::PanicInfo;
use core::sync::atomic::Ordering;
use core::{slice, str};

use hv_abi::boot::{BOOT_INFO_MAGIC, BOOT_INFO_VERSION, BootInfo, LogLevel, Settings};
use hv_acpi::lookup::{self, Tables};
use hv_acpi::madt::{self, MadtEntry};
use hv_boot::info::Layout;
use hv_boot::regions::Region;
use hv_intrinsics::hardware::machine::Aps;
use hv_intrinsics::{cpu, cr, hardware};
use hv_mm::frames::Frames;
use hv_mm::table::FrameTable;
use hv_mm::table::iommu::Unit;
use hv_partition::root::msr::Vendor;
use hv_smp::startup::{self, AllInHv, InitSent, Outside};
use hv_smp::topology::More;
use hv_smp::tsc::Uncalibrated;

use crate::backend::{RootBackend, Svm, Vmx};
use crate::log::{error, info, warning};
use crate::percpu::Role;
use crate::ports::iommu::{AmdVi, AmdViDomain, VendorDomain, VtdDomain};
use crate::trampoline::Trampoline;
use crate::vtd::Vtd;

/// CR4.MCE: a machine check raises #MC instead of shutting the processor down.
const CR4_MCE: u64 = 1 << 6;
/// CPUID.01H:EDX\[7\]: the processor has machine-check exceptions, which CR4.MCE enables.
const CPUID_MCE: u32 = 1 << 7;

/// CR4.OSXSAVE, which XSETBV needs: hv runs the root's XSETBV for it (`root::platform`). It goes on
/// where CPUID.01H:ECX\[26\] enumerates XSAVE.
const CR4_OSXSAVE: u64 = 1 << 18;
const CPUID_XSAVE: u32 = 1 << 26;

/// CR0.CD and CR0.NW: hv runs with both clear, the processor's normal cache mode.
const CR0_CD: u64 = 1 << 30;
const CR0_NW: u64 = 1 << 29;

/// hv on the bootstrap processor, called by the entry stub with the BootInfo's address. It takes
/// over the processor from the firmware, starts the log on the serial console, validates the
/// BootInfo, starts the GOP console on the framebuffer that validation accepted, adopts the
/// persistent log region, hands the boot pool to the heap, lists the CPUs and calibrates the TSC
/// from the ACPI tables, builds its frame table, takes the other processors out of the firmware's
/// loop, brings the IOMMUs up (VT-d's or AMD-Vi's), picks the root's backend by the processor's
/// vendor and builds the root's identity tables in its format (its EPT, or its NPT under SVM),
/// loads the root kernel into the root's RAM, starts the pool that the root deposits frames into,
/// moves to its own page tables, logs a summary of the BootInfo, starts the other CPUs, checks that
/// NMI kicks reach every CPU, logs the DMA faults that VT-d recorded, starts the partition table,
/// and shares what the root's vCPUs need. Then it runs the root's bootstrap vCPU from the kernel's
/// entry point, or stops if hv runs no root.
extern "C" fn main(boot_info: u64) -> ! {
    // SAFETY: hvloader passes the address of a BootInfo in identity-mapped memory, at the start of
    // a page, so the read is aligned.
    let boot = unsafe { memory::virt(boot_info).cast::<BootInfo>().read() };
    // hv takes the hardware into the machine's invariant, which keeps the isolation theorems at
    // each VM instruction, with each processor's hold on it, and the permission to the memory that
    // the hardware doesn't own, which its invariants will rest on.
    // SAFETY: only the bootstrap processor runs, and this is hv's only call; hvloader handed over
    // with CR3 pointing to the page tables in `boot.entry.page_tables`, which it allocated from
    // UEFI, so not at address 0.
    let (core, mut aps, _memory) = unsafe {
        hardware::machine::start(boot.entry.page_tables.base, boot.entry.page_tables.size)
    };
    // SAFETY: only the bootstrap processor runs, this comes first, and `core` is its hold.
    unsafe { percpu::install_bsp(core) };
    // SAFETY: no other processor runs yet, and only this code uses the IDT. `install_bsp` loaded
    // the TSS with the IST stacks.
    unsafe {
        idt::build();
        idt::load();
    }
    // CR4.MCE exists only where CPUID reports machine-check exceptions. Without them, hv leaves it
    // clear, and says so once the log has started. CR4.OSXSAVE goes on where CPUID enumerates
    // XSAVE.
    let features = cpu::cpuid(1, 0);
    let machine_checks = features.edx & CPUID_MCE != 0;
    let mce = if machine_checks { CR4_MCE } else { 0 };
    let xsave = if features.ecx & CPUID_XSAVE != 0 {
        CR4_OSXSAVE
    } else {
        0
    };
    // SAFETY: hv's IDT handles #MC, which CR4.MCE enables only where CPUID reports it, and hv uses
    // no extended state of its own, so XCR0 holds only the root's: neither bit changes hv's running
    // state. The APs take this CR4 over, and each CPU's VMCSs return to it.
    unsafe { cr::write_cr4(cr::read_cr4() | mce | xsave) };
    // Caches on and coherent, before the APs take this CR0 over (`trampoline`) and before any VM
    // entry, which never loads CD or NW: firmware may leave either set, and with CD, NW stops the
    // caches' coherency (SDM Vol. 3A, table 12-5), on which the state that hv's CPUs share relies.
    // WBINVD first writes back what the caches held apart from memory.
    let cr0 = cr::read_cr0();
    if cr0 & (CR0_CD | CR0_NW) != 0 {
        cpu::wbinvd();
        // SAFETY: only CD and NW change, to the normal cache mode, and nothing in hv relies on its
        // caches being off.
        unsafe { cr::write_cr0(cr0 & !(CR0_CD | CR0_NW)) };
    }
    // Without the right magic and version, even the console settings are unknown.
    if boot.magic != BOOT_INFO_MAGIC || boot.version != BOOT_INFO_VERSION {
        stop::fatal(|| {});
    }
    log::init(&boot);
    info!("version {}", env!("CARGO_PKG_VERSION"));
    let cpu = percpu::current();
    info!(
        "bootstrap processor: CPU {}, x2APIC ID {}",
        cpu.index, cpu.apic_id
    );
    if cr::read_cr0() & (CR0_CD | CR0_NW) != 0 {
        stop::fatal(|| error!("CR0.CD or CR0.NW stays set"));
    }
    info!("caches on: CR0.CD and CR0.NW clear");
    if !machine_checks {
        log::write(
            LogLevel::WARN,
            format_args!("the processor has no machine-check exceptions: CR4.MCE stays clear"),
        );
    }
    let layout = validation::validate(&boot, boot_info);
    log::start_gop(&boot);
    let _boot = log::start_persistent(layout.persistent_log);
    // Before the APs start, which hang on the run's first boot only.
    #[cfg(feature = "test-hang")]
    hooks::note_boot(_boot);
    memory::init(layout.pool);
    let regions = validation::regions(&boot);
    // Firmware must have locked the registers that place memory and closed SMRAM, or the root
    // could remap memory around hv or write SMM code (docs/architecture/boot.md, "VT-d first").
    locks::check(boot.unsafe_settings);
    // The ACPI tables, and the HPET's registers, are on the entry identity map, which hv's page
    // tables replace: nothing that points into the tables outlives this block.
    let (processors, later, iommus, hiding, io) = {
        let memory = acpi::Memory::new(&boot);
        let tables = match lookup::tables(&memory, boot.firmware.acpi_rsdp) {
            Ok(tables) => tables,
            Err(error) => stop::fatal(|| error!("{}", lookup::Refusal(error))),
        };
        locks::check_smm(tables.wsmt, boot.unsafe_settings);
        let (processors, later) = survey(
            &tables,
            boot.entry.identity_end,
            boot.settings.flags & Settings::SMT != 0,
            &mut aps,
        );
        // hv drives one vendor's IOMMUs: VT-d's where the firmware lists a DMAR, and AMD-Vi's where
        // it lists an IVRS alone (docs/architecture/boot.md, "AMD-Vi first").
        let iommus = match (tables.dmar, tables.ivrs) {
            (Some(_), Some(_)) => stop::fatal(|| {
                error!("hv refuses to start: the firmware lists both a DMAR and an IVRS")
            }),
            (None, ivrs @ Some(_)) => {
                Iommus::AmdVi(amdvi::parse(ivrs, tables.mcfg, boot.entry.identity_end))
            }
            (dmar, None) => Iommus::Vtd(vtd::parse(
                dmar,
                boot.entry.identity_end,
                boot.unsafe_settings,
            )),
        };
        let hiding = iommus.hiding();
        let io = root::io_policy(
            boot.console.serial_port,
            &tables.fadt,
            &memory,
            hiding.hidden,
        );
        #[cfg(feature = "test-smi-lock")]
        hooks::lock_smi_switch();
        locks::check_smi_switch(io.pm1a.map(|pm1| pm1.port), boot.unsafe_settings);
        (processors, later, iommus, hiding, io)
    };
    let table = iommus.table(&regions, &layout, hiding.ones);
    // hv fills the frame of all ones only once the table has found it apart from every window and
    // ECAM page, as it writes the IOMMUs' capability blocks only then.
    if hiding.ones.is_some() {
        frames::ones();
    }
    // From the next step on, devices can't reach hv's memory. They can still write the root's, where
    // the firmware keeps the other processors in a loop, so these leave it first (`ap::init_others`),
    // and the IOMMUs' start takes the `InitSent` that says so.
    if let Err(refusal) = apic::enable() {
        stop::fatal(|| error!("{refusal}"));
    }
    #[cfg(feature = "test-firmware-loop")]
    let planted = hooks::firmware_loop::plant(&regions);
    let sent = ap::init_others();
    #[cfg(feature = "test-firmware-loop")]
    planted.check_stopped();
    // The IOMMUs keep devices out of hv's memory before hv builds what it relies on, and hv reaches
    // their registers on the entry identity map (docs/architecture/boot.md, "VT-d first" and
    // "AMD-Vi first"): hv's page tables come after them.
    let mut drivers = match &iommus {
        Iommus::Vtd(dmar) => Drivers::Vtd(vtd::start(sent, dmar, &table, &regions, layout.pool)),
        Iommus::AmdVi(found) => Drivers::AmdVi(amdvi::start(
            sent,
            found,
            &table,
            boot.unsafe_settings,
            hiding.ones,
        )),
    };
    #[cfg(feature = "test-takeover")]
    if let (Iommus::Vtd(dmar), Drivers::Vtd(vtd)) = (&iommus, &mut drivers) {
        hooks::takeover::retake(vtd, sent, dmar, &table, &regions, layout.pool);
    }
    // The root's identity tables, in the format of the root's backend, which the bootstrap
    // processor's vendor picks for every CPU (`backend::pick`): its NPT under SVM, its EPT under
    // VMX, and neither on another vendor's processor, where hv runs no root. The pick reads the
    // vendor from what the processor records for its mitigations, which depends on no backend.
    mitigation::enumerate(cpu);
    let vendor = backend::pick(cpu);
    let svm_root = vendor == Some(Vendor::Amd);
    let ept = match vendor {
        Some(Vendor::Intel) => root::build(&table, &regions, hiding),
        _ => None,
    };
    let npt = if svm_root {
        root::build_npt(&table, &regions, hiding)
    } else {
        None
    };
    #[cfg(feature = "test-root")]
    root::smoke::reserve(&table, hiding);
    #[cfg(feature = "test-dma")]
    match &mut drivers {
        Drivers::Vtd(vtd) => hooks::dma::probe(vtd, &table, layout.pool),
        Drivers::AmdVi(amdvi) => hooks::dma::remap(amdvi),
    }
    // The loader writes the root's RAM on the entry identity map, and only if hv runs a root: where
    // it built the root's identity tables, in either format. The hv-ctl device's frames come from
    // the boot pool after the IOMMU's and the root's tables', and before the root's ACPI view,
    // which describes them (docs/architecture/hv-ctl.md).
    #[cfg(not(feature = "test-root"))]
    let kernel = if ept.is_some() || npt.is_some() {
        let hvctl_frames = hvctl::frames();
        linux::load(&boot, &regions, &table, hvctl_frames)
    } else {
        None
    };
    let frames = frames::start(table, boot.hv.deposit_limit);
    let Some(stacks) = stacks::segments(percpu::cpus().len()) else {
        stop::fatal(|| error!("the boot pool can't spare the CPUs' stacks"));
    };
    let mut extra = vtd::segments(iommus.windows());
    extra.extend_from_slice(&stacks);
    paging::enter(paging::build(&boot, &layout, &regions, &extra));
    // SAFETY: this is the bootstrap processor, and hv's page tables map its stacks.
    unsafe { percpu::adopt_stacks() };
    info!("running on hv's page tables");
    summarize(&boot, &layout);
    #[cfg(feature = "test-ud")]
    hooks::raise_undefined_opcode();
    #[cfg(feature = "test-mce")]
    hooks::raise_machine_check();
    // The first address past the entry identity map is mapped nowhere, on the entry page tables
    // or on hv's.
    #[cfg(feature = "test-pf")]
    hooks::raise_page_fault(boot.entry.identity_end);
    sipi::check_ldr(cpu);
    // Every CPU's VMXON region needs this.
    vmx::locate(&boot);
    #[cfg(feature = "test-vmx")]
    vmx_smoke::build();
    #[cfg(feature = "test-svm")]
    svm_guest::build();
    // A MOV of a debug register raises a general-detect #DB while DR7.GD is set. The hook writes DR0,
    // so it runs before the processor runs any guest (`hv_vmx::run::CpuRegFile`).
    #[cfg(feature = "test-db")]
    hooks::recover_general_detect();
    // The bootstrap processor enters VMX operation on hv's page tables, which it keeps, as each AP
    // does once it has moved onto them, so that its host state holds their CR3. Where it picked SVM,
    // no CPU tries VMX, which AMD's processors don't have, so none logs it as unusable; SVM's start
    // is already quiet where CPUID doesn't enumerate SVM, as on Intel's.
    if !svm_root {
        // SAFETY: this is the bootstrap processor's data, it isn't online yet, and it loaded hv's
        // IDT.
        unsafe { vmx::start(cpu) };
    }
    // SVM in its place, on a processor that has it.
    // SAFETY: this is the bootstrap processor's data, it isn't online yet, and it loaded hv's IDT.
    unsafe { svm::start(cpu) };
    #[cfg(feature = "test-vmx")]
    // SAFETY: this is the bootstrap processor's data.
    unsafe {
        vmx_smoke::run(cpu)
    };
    // Under SVM, the child smoke test's stages all wait for the mitigations, below.
    #[cfg(feature = "test-child")]
    if !svm_root {
        // SAFETY: this is the bootstrap processor's data, and it isn't online yet.
        unsafe { child_smoke::run::<Vmx>(cpu) };
    }
    // The x2APIC ID register's WRMSR raises #GP once the x2APIC is in x2APIC mode.
    #[cfg(feature = "test-gp")]
    hooks::recover_general_protection();
    mitigation::settle(cpu);
    #[cfg(feature = "test-svm")]
    // SAFETY: this is the bootstrap processor's data, after `svm::start`, and it isn't online yet.
    unsafe {
        svm_guest::run(cpu)
    };
    cpu.online.store(true, Ordering::Release);
    start_aps(&boot, sent);
    locks::check_cpus(boot.unsafe_settings);
    let all = check_cpus(sent, &processors, later);
    mitigation::share(boot.unsafe_settings);
    // SAFETY: the APs are online, and wait for what the root's vCPUs share (`root::share`), which
    // comes after this: none holds its VMX state yet.
    unsafe { vmx::share(percpu::cpus()) };
    // SAFETY: the APs are online, and no CPU changes its SVM state any more.
    unsafe { svm::share(percpu::cpus()) };
    #[cfg(feature = "test-svm")]
    // SAFETY: the APs are online, and ran their guests before they came online.
    unsafe {
        svm_guest::report(percpu::cpus())
    };
    #[cfg(feature = "test-vmx")]
    // SAFETY: this is the bootstrap processor's data, after `vmx::share`.
    unsafe {
        vmx_smoke::adopt(cpu)
    };
    #[cfg(feature = "test-child")]
    // SAFETY: this is the bootstrap processor's data, and no root vCPU holds its processor yet. Under
    // SVM, `svm::share` and `mitigation::share` have run, and the CPU builds its processor for the
    // root only in `root::run`.
    unsafe {
        if svm_root {
            child_smoke::run::<Svm>(cpu);
            child_smoke::migrate::<Svm>(cpu);
            child_smoke::delivery_loop::<Svm>(cpu);
            child_smoke::interrupt::<Svm>(cpu);
        } else {
            child_smoke::migrate::<Vmx>(cpu);
            child_smoke::delivery_loop::<Vmx>(cpu);
            child_smoke::interrupt::<Vmx>(cpu);
            child_smoke::give_up(cpu);
        }
    };
    for cpu in percpu::cpus()
        .iter()
        .filter(|cpu| cpu.online.load(Ordering::Acquire))
    {
        smp::send(cpu, smp::kind::PING);
        info!(
            "NMI kick round trip on CPU {}, x2APIC ID {}",
            cpu.index, cpu.apic_id
        );
    }
    match &mut drivers {
        Drivers::Vtd(vtd) => {
            vtd::log_faults(vtd);
        }
        Drivers::AmdVi(amdvi) => {
            amdvi::log_faults(amdvi);
        }
    }
    // With the APs online, the panic must stop them too.
    #[cfg(feature = "test-crash")]
    hooks::crash_on_first_boot(_boot);
    #[cfg(feature = "test-hang")]
    hooks::watch();
    let cap = boot.hv.partition_cap();
    // The bootstrap processor's root vCPU starts at the root kernel's entry point, or at the test
    // guest's with test-root.
    if svm_root {
        share::<Svm>(frames, npt, drivers, cap, io, hiding, all);
        #[cfg(feature = "test-root")]
        root::run::<Svm>(cpu, Some(&root::smoke::start::<Svm>));
        #[cfg(not(feature = "test-root"))]
        run_kernel::<Svm>(cpu, kernel);
        stop::done()
    }
    share::<Vmx>(frames, ept, drivers, cap, io, hiding, all);
    #[cfg(feature = "test-root")]
    root::run::<Vmx>(cpu, Some(&root::smoke::start::<Vmx>));
    #[cfg(not(feature = "test-root"))]
    run_kernel::<Vmx>(cpu, kernel);
    stop::done()
}

/// Runs the bootstrap processor's root vCPU, on `cpu`, under backend `K`, from the root kernel's
/// entry state `kernel`, if hv loaded the kernel (`linux::load`): the vCPU's first entry starts the
/// kernel through `K`'s control block (`linux::start`).
#[cfg(not(feature = "test-root"))]
fn run_kernel<K: RootBackend>(
    cpu: &'static percpu::PerCpu,
    kernel: Option<hv_boot::linux::entry::Entry>,
) {
    if let Some(entry) = kernel {
        root::run::<K>(
            cpu,
            Some(&|block: &mut K::Block| {
                linux::start(block, &entry);
                // The kernel takes the framebuffer (`screen_info`): from the root's first entry on,
                // hv draws on it only for the panic screen (PLAN.md section 4.7).
                log::hand_over_screen();
            }),
        );
    }
}

/// The platform's IOMMUs, which hv picks from the ACPI tables (docs/architecture/boot.md, "AMD-Vi
/// first"): VT-d's units, which a DMAR lists, or AMD-Vi's IOMMUs, which an IVRS without a DMAR lists.
enum Iommus {
    Vtd(vtd::Dmar),
    AmdVi(amdvi::Iommus),
}

impl Iommus {
    /// What hv hides from the root of the platform's PCI functions: the IOMMUs' on AMD-Vi, whose
    /// IOMMUs are PCI functions, and none on VT-d.
    fn hiding(&self) -> root::Hiding {
        match self {
            Iommus::Vtd(_) => root::Hiding {
                hidden: &[],
                ecam: None,
                ones: None,
            },
            Iommus::AmdVi(iommus) => iommus.hiding(),
        }
    }

    /// hv's frame table (`frames::table`), from the memory map's `regions` and validation's
    /// `layout`, with the memory that the IOMMUs' tables reserve, the MMIO that hv keeps for them,
    /// and the frame of all ones `ones`, if any, reserved.
    fn table(&self, regions: &[Region], layout: &Layout, ones: Option<u64>) -> FrameTable {
        match self {
            Iommus::Vtd(dmar) => frames::table(regions, layout, &dmar.rmrrs, &dmar.windows, ones),
            Iommus::AmdVi(iommus) => {
                frames::table(regions, layout, iommus.reserved(), &iommus.units(), ones)
            }
        }
    }

    /// The IOMMUs' register windows, which hv's page tables map uncached (`vtd::segments`).
    fn windows(&self) -> &[Unit] {
        match self {
            Iommus::Vtd(dmar) => &dmar.windows,
            Iommus::AmdVi(iommus) => iommus.windows(),
        }
    }
}

/// The drivers of the IOMMUs that hv brought up, each translating with the root identity domain.
enum Drivers {
    Vtd(Vtd),
    AmdVi(AmdVi),
}

/// Starts backend `K`'s partition table, and publishes what the root's vCPUs share under `K`, with
/// the root's identity tables `tables`, if any, its identity domain on the IOMMUs of `drivers`,
/// which maps the root's frames below the bound that the drivers keep, the platform's port policy `io`, the PCI
/// functions that hv hides as `hiding` says, and `all`, without which hv runs no root (`partitions`,
/// `root::share`).
fn share<K: RootBackend>(
    frames: Frames,
    tables: Option<root::RootSpace<K::Nested>>,
    drivers: Drivers,
    cap: u32,
    io: hv_partition::root::io::Config,
    hiding: root::Hiding,
    all: Option<AllInHv>,
) {
    let root = tables.as_ref().map(hv_partition::ports::RootEpt::root);
    let partition_cap = match drivers {
        Drivers::Vtd(vtd) => partitions::<K, _>(frames, tables, VtdDomain::new(vtd), cap, hiding),
        Drivers::AmdVi(amdvi) => {
            partitions::<K, _>(frames, tables, AmdViDomain::new(amdvi), cap, hiding)
        }
    };
    root::share::<K>(
        root,
        root::Facts {
            io,
            tsc_hz: tsc::hz(),
            partition_cap,
        },
        all,
    );
}

/// Starts backend `K`'s partition table with run time's `frames`, the root's identity tables
/// `tables` and identity domain `iommu`, for `cap` partitions, on a platform whose PCI functions hv
/// hides as `hiding` says, unless hv runs no root: without the backend, there are no tables.
/// Returns the partition cap that discovery reports: the table's, which holds the root alone where
/// children can't run, else `cap`.
#[cfg(not(feature = "test-shootdown"))]
fn partitions<K: RootBackend, D: VendorDomain>(
    frames: Frames,
    tables: Option<root::RootSpace<K::Nested>>,
    iommu: D,
    cap: u32,
    hiding: root::Hiding,
) -> u32 {
    match tables {
        Some(tables) => hypercall::start::<K, D>(frames, tables, iommu, cap, hiding),
        None => cap,
    }
}

/// The EPT invalidation protocol's test, which takes the protocol for itself: hv starts no
/// partition table, and discovery reports `cap`.
#[cfg(feature = "test-shootdown")]
fn partitions<K: RootBackend, D: VendorDomain>(
    _: Frames,
    _: Option<root::RootSpace<K::Nested>>,
    _: D,
    cap: u32,
    _: root::Hiding,
) -> u32 {
    shootdown_smoke::run();
    cap
}

/// Lists the CPUs from the ACPI `tables`, with SMT on where `smt` says and CPUID gives the SMT
/// level, calibrates the TSC with the timers that they name, and logs what it found. Refuses to
/// start where the MADT lists more enabled processors than hv runs on, since a processor outside hv
/// could run the root's code. Each listed AP takes its hold on the hardware from `aps`. Returns the
/// enabled ones' x2APIC IDs, and whether the MADT lists one that the platform can turn on later,
/// for `check_cpus`. The entry identity map, which ends at `identity_end`, must still be in place.
fn survey(tables: &Tables, identity_end: u64, smt: bool, aps: &mut Aps) -> (Vec<u32>, bool) {
    // A processor has an xAPIC entry, or an x2APIC one for IDs that don't fit in 8 bits.
    let processors = tables
        .madt
        .entries()
        .filter(|entry| match entry {
            MadtEntry::LocalApic { flags, .. } | MadtEntry::LocalX2Apic { flags, .. } => {
                flags & (madt::ENABLED | madt::ONLINE_CAPABLE) != 0
            }
            _ => false,
        })
        .count();
    // 0 stands for a table that the firmware doesn't list.
    let pm_timer = tables.fadt.pm_tmr_blk;
    let hpet = tables.hpet.map_or(0, |hpet| hpet.base_address.address);
    let dmar = tables.dmar.map_or(0, <[u8]>::len);
    let ivrs = tables.ivrs.map_or(0, <[u8]>::len);
    info!(
        "ACPI: {processors} processors, PM timer at port {pm_timer:#x}, HPET at {hpet:#x}, \
         DMAR of {dmar} bytes, IVRS of {ivrs} bytes"
    );
    // The boot pool never frees, so the vector takes its full size at once rather than growing.
    let ids = || (tables.madt.entries()).filter_map(|entry| entry.enabled_processor());
    let mut enabled = Vec::with_capacity(ids().count());
    enabled.extend(ids());
    let later = tables.madt.entries().any(|entry| entry.comes_later());
    // SAFETY: no AP runs yet.
    let (more, smt_on) = unsafe { percpu::list(&enabled, smt, aps) };
    if more != 0 {
        let max = percpu::MAX_CPUS;
        stop::fatal(|| error!("{}", More { more, max }));
    }
    let cpus = percpu::cpus();
    if smt && !smt_on {
        warning!(
            "hv.toml's smt is set, but hv can't tell which threads share a core: SMT stays off"
        );
    }
    if smt_on {
        warning!(
            "hv.toml's smt is set: every hardware thread runs a root vCPU, and isolation between \
             the partitions that a core's threads run rests on the root's core scheduling"
        );
    }
    let siblings = (cpus.iter())
        .filter(|cpu| cpu.role == Role::Sibling)
        .count();
    if smt_on && siblings == 0 {
        info!("{} CPUs, SMT on: each runs a root vCPU", cpus.len());
    } else {
        info!("{} CPUs, {siblings} of them SMT siblings", cpus.len());
    }
    let Some((tsc_hz, source)) = tsc::calibrate(&tables.fadt, tables.hpet.as_ref(), identity_end)
    else {
        stop::fatal(|| error!("{Uncalibrated}"));
    };
    info!(
        "TSC: {}.{:03} MHz, from {source:?}",
        tsc_hz / 1_000_000,
        tsc_hz / 1_000 % 1_000
    );
    if let tsc::Source::BaseFrequency = source {
        warning!(
            "hv takes CPUID's nominal frequency for the TSC, since no timer's measurement came within \
             1% of it: children's clocks may be minutes a day off"
        );
    }
    (enabled, later)
}

/// Starts the APs through the trampoline, once `ap::init_others` has `sent` its INIT, and logs how
/// many CPUs are online.
fn start_aps(boot: &BootInfo, sent: InitSent) {
    let Some(tables) = memory::alloc_frames(trampoline::TABLE_FRAMES) else {
        stop::fatal(|| error!("the boot pool can't spare the AP trampoline's page tables"));
    };
    // SAFETY: only this code uses the trampoline's pages and the frames, which hv never gives back
    // and which `memory::virt` reaches through hv's direct map, and this processor runs on hv's
    // page tables, whose root CR3 holds.
    let trampoline =
        match unsafe { Trampoline::install(boot.hv.ap_trampoline, tables, cr::read_cr3()) } {
            Ok(trampoline) => trampoline,
            Err(error) => stop::fatal(|| error!("the AP trampoline: {error}")),
        };
    // SAFETY: the CPUs are listed, this processor is set up, and the startup tables stay in place.
    unsafe { ap::start(&trampoline, sent) };
    let cpus = percpu::cpus();
    let online = (cpus.iter())
        .filter(|cpu| cpu.online.load(Ordering::Acquire))
        .count();
    info!("{online} of {} CPUs online", cpus.len());
}

/// Refuses to start, once the APs are started and their SMRR checked, unless each of `processors`,
/// the MADT's enabled ones by x2APIC ID, came online in hv, and if hv can run a root, is in VMX
/// operation or has SVM on, SMT siblings that hv parks among them, or if the MADT lists one that
/// can be turned on `later` (hv-smp's verified `startup::check`): the root could run code of its
/// own on a processor outside hv. Returns what says so, which the root's start needs
/// (`root::share`), or `None` where the bootstrap processor has neither, so that hv runs no root.
/// So every CPU with the root role runs `root::run`. hv `sent` every other processor an INIT.
fn check_cpus(sent: InitSent, processors: &[u32], later: bool) -> Option<AllInHv> {
    let cpus = percpu::cpus();
    let found: Vec<startup::Cpu> = cpus
        .iter()
        .map(|cpu| {
            let online = cpu.online.load(Ordering::Acquire);
            startup::Cpu {
                id: cpu.apic_id,
                online,
                // SAFETY: the bootstrap processor runs this, holds no reference to its own state,
                // and has seen any other CPU online first. No CPU changes its state before the
                // calls to `vmx::share` and `svm::share`, which come after this.
                guarded: online && unsafe { cpu.vmx().is_some() || cpu.svm().is_some() },
            }
        })
        .collect();
    let outside = match startup::check(sent, processors, later, &found) {
        Ok(all) => return all,
        Err(outside) => outside,
    };
    let (id, why) = match outside {
        Outside::Later => stop::fatal(|| {
            error!(
                "hv refuses to start: the firmware lists a processor that can be turned on later, \
                 where the root could run code outside hv"
            )
        }),
        Outside::Processor(id) => (id, "isn't one of hv's CPUs"),
        Outside::Offline(index) => (cpus[index].apic_id, "didn't come online"),
        Outside::Unguarded(index) => (
            cpus[index].apic_id,
            "has neither VMX nor SVM on, so a device could take it out of hv",
        ),
    };
    stop::fatal(|| {
        error!(
            "hv refuses to start: the root could run code outside hv on the processor with x2APIC \
             ID {id}, which {why}"
        )
    });
}

/// Logs what `boot` describes, with the frames that validation found for its ranges in `layout`.
fn summarize(boot: &BootInfo, layout: &Layout) {
    let map = &boot.memory_map;
    let entries = map.size / u64::from(map.descriptor_size.max(1));
    info!("BootInfo v{}: {entries} memory map entries", boot.version);
    let tables = &boot.firmware;
    info!(
        "RSDP {:#x}, SMBIOS {:#x}, SMBIOS3 {:#x}",
        tables.acpi_rsdp, tables.smbios, tables.smbios3
    );
    let fb = &boot.framebuffer;
    info!(
        "GOP {}x{}, stride {}, format {}",
        fb.width, fb.height, fb.stride, fb.format.0
    );
    info!(
        "framebuffer at {:#x}, {} bytes",
        fb.memory.base, fb.memory.size
    );
    let ranges = [
        ("image", layout.image),
        ("pool", layout.pool),
        ("AP trampoline", layout.trampoline),
        ("entry page tables", layout.page_tables),
        ("entry stack", layout.stack),
        ("BootInfo", layout.boot_info),
        ("memory map", layout.memory_map),
        ("kernel", layout.kernel),
        ("initrd", layout.initrd),
        ("persistent log", layout.persistent_log),
    ];
    for (name, frames) in ranges {
        info!("{name}: frames {:#x}..{:#x}", frames.start, frames.end);
    }
    info!("partitions: at most {}", boot.hv.partition_cap());
    let cmdline = boot.root.cmdline;
    // A range without bytes is absent, and its base may be null, which `from_raw_parts` forbids.
    let bytes: &[u8] = if cmdline.size == 0 {
        &[]
    } else {
        // SAFETY: hvloader wrote `size` bytes there, in RAM, which hv's direct map covers, so `virt`
        // reaches them on hv's page tables; nothing changes them while the slice lives.
        unsafe { slice::from_raw_parts(memory::virt(cmdline.base), cmdline.size as usize) }
    };
    info!(
        "cmdline {:?}",
        str::from_utf8(bytes).unwrap_or("<not UTF-8>")
    );
}

#[panic_handler]
fn panic(info: &PanicInfo) -> ! {
    stop::fatal(|| match info.location() {
        Some(location) => error!("panic at {location}: {}", info.message()),
        None => error!("panic: {}", info.message()),
    })
}
