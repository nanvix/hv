// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VMX on every CPU (docs/PLAN.md section 9.4, vmx-enable): each CPU enters VMX root operation on
//! the page tables that it keeps, once its descriptor tables, its IDT, and its x2APIC are set up,
//! with a VMXON region of its own in hv's image: an AP as it starts, and the bootstrap processor
//! once it's on hv's page tables. It takes the CPU's host state then, which its VMCSs return to. A
//! CPU that hv can't use logs why and stays outside VMX operation. Once the APs are online and it
//! is in VMX operation itself, the bootstrap processor publishes the capabilities that the CPUs
//! share, which each CPU adopts before it runs a guest.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use hv_abi::boot::BootInfo;
use hv_virt::caps::Caps;
use hv_vmx::caps::LargeLeaves;
use hv_vmx::cpu::{self, HostTables, Region};
use hv_vmx::offer;
use vstd::prelude::Tracked;

use crate::gdt;
use crate::idt;
use crate::log::{error, info};
use crate::percpu::{self, MAX_CPUS, PerCpu};

/// The CPUs' VMXON regions, by CPU index.
static mut REGIONS: [Region; MAX_CPUS] = [const { Region([0; 1024]) }; MAX_CPUS];

/// How far above its physical address hv's image is linked: a linear address in the image less
/// this is its physical address, on the entry page tables and on hv's alike. The bootstrap
/// processor records it before any CPU enters VMX operation.
static IMAGE_OFFSET: AtomicU64 = AtomicU64::new(0);

/// What the CPUs share: written once (`claimed`), then `published`, with the CPUs that share the
/// capabilities (`members`, a bit per CPU index), which alone run guests, and the IA32_DEBUGCTL
/// bits that all of those take (`debugctl`).
struct Shared {
    claimed: AtomicBool,
    published: AtomicBool,
    caps: UnsafeCell<Option<Caps>>,
    large_leaves: UnsafeCell<Option<bool>>,
    debugctl: AtomicU64,
    members: AtomicU64,
}

// SAFETY: only the call to `share` that claims the shared values writes them, before it publishes
// them, and `shared` and `large_leaves` read them only once they're published.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared {
    claimed: AtomicBool::new(false),
    published: AtomicBool::new(false),
    caps: UnsafeCell::new(None),
    large_leaves: UnsafeCell::new(None),
    debugctl: AtomicU64::new(0),
    members: AtomicU64::new(0),
};

/// The physical address of `addr`, a linear address in hv's image.
pub fn physical(addr: u64) -> u64 {
    addr.wrapping_sub(IMAGE_OFFSET.load(Ordering::Relaxed))
}

/// Records where `boot` says hv's image is, which every CPU's VMXON region needs: the bootstrap
/// processor calls this before it starts the APs.
pub fn locate(boot: &BootInfo) {
    let offset = boot.entry.image_virt.wrapping_sub(boot.hv.image.base);
    IMAGE_OFFSET.store(offset, Ordering::Relaxed);
}

/// Enters VMX root operation on this CPU, whose data is `cpu`, and records it there, with the
/// CPU's hold on the hardware, which it takes from the CPU's data, and puts back if it can't use
/// VMX. Each CPU does so on hv's page tables, which it keeps, so that its host state holds their
/// CR3: an AP as it starts, once it has moved onto them, and the bootstrap processor before it
/// starts the APs.
///
/// # Safety
///
/// `cpu` is the data of the CPU that runs this, which calls it once, at CPL 0 in 64-bit mode, on
/// the page tables that it keeps, with hv's IDT loaded, after the bootstrap processor's `locate`,
/// and before it comes online.
pub unsafe fn start(cpu: &PerCpu) {
    // SAFETY: as the caller guarantees, this is the CPU's own data, and it isn't online yet.
    let Some(core) = (unsafe { cpu.take_core() }) else {
        error!("vmx: CPU {}: its hold on the hardware is taken", cpu.index);
        return;
    };
    let regions = &raw mut REGIONS;
    // SAFETY: only this CPU uses its region, and only here and while it's in VMX operation.
    let region = unsafe { &mut (*regions)[cpu.index as usize] };
    let pa = physical(region as *const Region as u64);
    // The permission to the region, which `enter` gives the hardware: its 4 KiB at `pa`, with the
    // provenance of physical addresses. The region is this CPU's own frame of hv's image, which
    // nothing else in hv reaches, and which the CPU gives the hardware once (docs/TRUSTED.md,
    // "hv's VMX bring-up").
    let perm = Tracked::assume_new();
    // SAFETY: the caller guarantees the CPU's state, with its tables loaded, hv's IDT among them,
    // whose #GP handler resumes at the fixups, and its GS base at `cpu`, and the region is this
    // CPU's own frame in hv's image, at `pa`. The `Cpu` stays in this CPU's data, and hv enters
    // guests here through it alone, once the smoke test's runs from its own VMCS shadow are over.
    // Nothing else writes CR2 or DR0 to DR3 meanwhile, and only hv's #DB handler writes DR6, after
    // a general-detect #DB, which can't come under VMX (`exception::general_detect`). Trusted
    // premise (`cpu::machine_cpu`): `core` is the hold of the CPU whose index is `cpu.index`, as
    // each CPU's data keeps its own, and each CPU has an index of its own.
    match unsafe { cpu::enter(region, pa, cpu.index, &tables(cpu), core, perm) } {
        Ok(vmx) => {
            info!(
                "vmx: CPU {}: VMXON, revision {}",
                cpu.index,
                vmx.caps().revision()
            );
            // SAFETY: this is the CPU's own data, which no other CPU reads before the CPU comes
            // online, and it isn't online yet.
            unsafe { cpu.set_vmx(vmx) };
        }
        Err((unusable, core)) => {
            error!("vmx: CPU {}: unusable: {unusable:?}", cpu.index);
            // SAFETY: this is the CPU's own data, it isn't online yet, and `core` is the hold that
            // `take_core` took above.
            unsafe { cpu.put_core(core) };
        }
    }
}

/// The selectors and bases of the descriptor tables of the CPU whose data is `cpu`, which VM
/// exits load (SDM Vol. 3C §30.5.2): hv's GDT selectors, with null FS and GS, and the CPU's own
/// GDT and TSS with the shared IDT.
fn tables(cpu: &PerCpu) -> HostTables {
    HostTables {
        cs: gdt::CODE_SELECTOR,
        ss: gdt::DATA_SELECTOR,
        ds: gdt::DATA_SELECTOR,
        es: gdt::DATA_SELECTOR,
        fs: 0,
        gs: 0,
        tr: gdt::TSS_SELECTOR,
        tr_base: cpu.tss_base(),
        gdtr_base: cpu.gdt_base(),
        idtr_base: idt::base(),
    }
}

/// Logs how many of the online CPUs are in VMX root operation, and publishes the capabilities that
/// the ones that run guests share (`hv_vmx::offer::meet` over their offers), so that hv-virt's
/// generic code sees the same capabilities on every one: each adopts them (`Cpu::share`) before it
/// runs a guest. Those CPUs are the ones online and in VMX operation now whose capabilities that
/// VM-entry checks depend on are the bootstrap processor's, as hv-virt requires
/// (`Processor::EntryCaps`), and whose key-ID bits are too, which the root's EPT is built for
/// (`Caps::same_entry_caps`). Any other CPU, such as an AP that comes online only after this, runs
/// no guests (`shared`). With the capabilities it publishes the IA32_DEBUGCTL bits that all of them
/// take (`debugctl`), which each CPU narrows its own to as it adopts them. It also publishes, and
/// logs, how children's large pages are backed (`large_leaves`), as the verified
/// `hv_vmx::caps::LargeLeaves` decides from every CPU in VMX operation. Only the first call
/// publishes.
///
/// # Safety
///
/// The bootstrap processor runs this once the APs are online, while they don't hold their VMX
/// state mutably (`PerCpu::vmx_mut`), and holds no mutable reference to its own.
pub unsafe fn share(cpus: &[PerCpu]) {
    let online = || cpus.iter().filter(|cpu| cpu.online.load(Ordering::Acquire));
    /// The VMX state of `cpu`, as the bootstrap processor reads it here.
    fn vmx(cpu: &PerCpu) -> Option<&hv_vmx::cpu::Cpu> {
        // SAFETY: this is the bootstrap processor, which reads its own VMX state and an AP's once
        // it has seen the AP online; the APs hold theirs mutably only once the shared capabilities
        // are published, below.
        unsafe { cpu.vmx() }
    }
    let bsp = cpus.first().and_then(vmx);
    let mut members = 0u64;
    let mut met = None;
    let mut debugctl = u64::MAX;
    let mut count = 0;
    let mut leaves = LargeLeaves::start();
    for cpu in online() {
        let Some(this) = vmx(cpu) else {
            continue;
        };
        count += 1;
        leaves.add(this.caps());
        if !bsp.is_some_and(|bsp| bsp.caps().same_entry_caps(this.caps())) {
            error!(
                "vmx: CPU {}: VMX capabilities unlike the bootstrap processor's: it runs no guests",
                cpu.index
            );
            continue;
        }
        members |= 1 << cpu.index;
        debugctl &= this.caps().vmx().debugctl_supported;
        let own = this.caps().offer();
        met = Some(match met {
            Some(met) => offer::meet(&met, &own),
            None => own,
        });
    }
    let large_leaves = met.map(|_| leaves.allowed());
    let debugctl = met.map_or(0, |_| debugctl);
    info!(
        "vmx: {count} of {} online CPUs in VMX operation, {} to run guests",
        online().count(),
        members.count_ones()
    );
    match large_leaves {
        Some(true) => info!("vmx: children's large pages: 2 MiB EPT leaves"),
        Some(false) => info!("vmx: children's large pages: tables of 4 KiB EPT entries"),
        None => {}
    }
    // The CPUs that run guests have the bootstrap processor's capabilities that VM-entry checks
    // depend on, whether they allow ENCLS exiting among them, which every entry then sets.
    if let (Some(_), Some(bsp)) = (met, bsp) {
        if bsp.caps().encls_exiting() {
            info!("vmx: every guest's ENCLS is set to exit at every leaf, with #UD from hv");
        } else {
            info!("vmx: every guest's ENCLS runs natively: the CPUs don't allow ENCLS exiting");
        }
        info!("vmx: the root may set {debugctl:#x} of IA32_DEBUGCTL, which these CPUs take");
    }
    if SHARED.claimed.swap(true, Ordering::AcqRel) {
        return;
    }
    // SAFETY: only the call that claimed the shared values writes them, before it publishes them,
    // and no CPU reads them before that.
    unsafe {
        *SHARED.caps.get() = met;
        *SHARED.large_leaves.get() = large_leaves;
    }
    SHARED.debugctl.store(debugctl, Ordering::Relaxed);
    SHARED.members.store(members, Ordering::Relaxed);
    SHARED.published.store(true, Ordering::Release);
}

/// The capabilities that the CPUs that run guests share, once the bootstrap processor has
/// published them (`share`), for the CPU that runs this: `None` before, or if this CPU runs no
/// guests, because it wasn't online and in VMX operation then, or its capabilities that VM-entry
/// checks depend on aren't the bootstrap processor's.
pub fn shared() -> Option<Caps> {
    if !SHARED.published.load(Ordering::Acquire) {
        return None;
    }
    let member = 1u64 << percpu::current().index;
    if SHARED.members.load(Ordering::Relaxed) & member == 0 {
        return None;
    }
    // SAFETY: the capabilities never change once published.
    unsafe { *SHARED.caps.get() }
}

/// The IA32_DEBUGCTL bits that every CPU that runs guests takes, as each found for itself when it
/// entered VMX operation (`hv_vmx::cpu::prepare`): what each narrows its own to (`Cpu::share`), and
/// the most that the root may set. 0 before the bootstrap processor publishes them (`share`).
pub fn debugctl() -> u64 {
    if SHARED.published.load(Ordering::Acquire) {
        SHARED.debugctl.load(Ordering::Relaxed)
    } else {
        0
    }
}

/// Whether the CPU with index `index` runs guests, as the bootstrap processor admitted it when it
/// published the shared capabilities (`share`): false before, and for a CPU that `shared` gives
/// `None`. The set never changes once published.
pub fn runs_guests(index: u32) -> bool {
    SHARED.published.load(Ordering::Acquire)
        && SHARED.members.load(Ordering::Relaxed) & (1u64 << index) != 0
}

/// Whether children's large pages may be 2 MiB EPT leaves: whether every CPU in VMX operation
/// allows them (`hv_vmx::caps::LargeLeaves`): its EPT supports 2-MByte pages, without which such a
/// leaf is an EPT misconfiguration, and it enumerates PSCHANGE_MC_NO, without which a guest could
/// cause a machine check on it by executing from a page whose size its EPT changes (iTLB
/// multihit, CVE-2018-12207). A child's VPs may run on any CPU, so if one CPU doesn't allow them,
/// every child's large page is a table of 512 4-KiB entries instead (owner decision, 2026-12-02).
/// `None` before the bootstrap processor publishes it (`share`), or if no CPU is in VMX operation.
pub fn large_leaves() -> Option<bool> {
    if SHARED.published.load(Ordering::Acquire) {
        // SAFETY: the shared values never change once published.
        unsafe { *SHARED.large_leaves.get() }
    } else {
        None
    }
}
