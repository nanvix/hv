// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SVM on every CPU that has it (docs/architecture/svm-backend.md, M8): each CPU enables SVM with a
//! host save area of its own in hv's image, an AP as it starts, and the bootstrap processor before
//! it starts the APs, as each one enters VMX operation where it has VMX instead. Enabling also sets
//! VM_CR.R_INIT, so that an INIT at the CPU, whether it reaches hv or a guest, raises #SX, which
//! stops hv, instead of resetting the CPU. hv can't use a CPU where R_INIT doesn't read back set,
//! unless a hypervisor runs it, which may not model R_INIT, as QEMU's TCG doesn't: there it warns.
//! Before that, each CPU keeps A20 masking off, with VM_CR.DIS_A20M, if it takes the bit. A CPU
//! that hv can't use logs why. Once the APs are online, the bootstrap processor logs how many CPUs
//! have SVM enabled with its own capabilities, which alone will run guests, as hv-virt requires of
//! the CPUs that do, warns if any CPU didn't take DIS_A20M, and publishes what the backend offers
//! on them (`shared`). Its root vCPU then builds the CPU's processor for guest runs, hv-svm's
//! `Runner`, from that state, with a host VMCB of its own that holds hv's state for the trampoline
//! to load back after each #VMEXIT (`processor`), and hv's wiring of its runs (`wiring`).

mod wiring;

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

use hv_intrinsics::cpu::cpuid;
use hv_intrinsics::svm::Kick;
use hv_svm::caps::Missing;
use hv_svm::cpu::{self, HostSave, Unusable};
use hv_svm::processor::Runner;
use hv_virt::caps::{Caps, Native};
use vstd::prelude::Tracked;

use crate::log::{error, info, warning};
use crate::percpu::{self, MAX_CPUS, PerCpu};
use crate::{vmx, world};

pub use wiring::Wiring;

/// The CPUs' host save areas, by CPU index.
static mut HOST_SAVE: [HostSave; MAX_CPUS] = [const { HostSave([0; 4096]) }; MAX_CPUS];

/// A CPU's host VMCB: a frame of hv's image, which no guest maps, where VMSAVE stores hv's state
/// that VMLOAD loads back after each #VMEXIT (`hv_intrinsics::hardware::vmrun_guest`,
/// `hv_svm::cpu::Cpu::save_host`). It's apart from the host save area, which VM_HSAVE_PA names and
/// only the processor uses.
#[repr(C, align(4096))]
struct HostVmcb([u8; 4096]);

/// The CPUs' host VMCBs, by CPU index.
static mut HOST_VMCB: [HostVmcb; MAX_CPUS] = [const { HostVmcb([0; 4096]) }; MAX_CPUS];

/// What the CPUs that run guests share: written once, by the call of `share` that `claimed` them,
/// then `published`, with those CPUs (`members`, a bit per CPU index).
struct Shared {
    claimed: AtomicBool,
    published: AtomicBool,
    caps: UnsafeCell<Option<Caps>>,
    members: AtomicU64,
}

// SAFETY: only the call of `share` that claimed the shared values writes them, before it
// publishes them, and `shared` reads them only once they're published.
unsafe impl Sync for Shared {}

static SHARED: Shared = Shared {
    claimed: AtomicBool::new(false),
    published: AtomicBool::new(false),
    caps: UnsafeCell::new(None),
    members: AtomicU64::new(0),
};

/// How many CPUs with SVM didn't take VM_CR.DIS_A20M as they started (`start`): there, the root can
/// turn A20 masking on, if the platform and the CPU still have it.
static A20_OPEN: AtomicU32 = AtomicU32::new(0);

/// Whether CPUID enumerates SVM (Fn8000_0001_ECX[2]).
fn enumerated() -> bool {
    cpuid(0x8000_0000, 0).eax >= 0x8000_0001 && cpuid(0x8000_0001, 0).ecx & 4 != 0
}

/// Enables SVM on this CPU, whose data is `cpu`, if CPUID enumerates it, and records it there,
/// with the CPU's hold on the hardware, which it takes from the CPU's data, and puts back if it
/// can't use SVM. The CPU's guest ASIDs are its index's, and hv's NMI handler asks it for a flush
/// of every ASID in its data's `flush_asids`. The bootstrap processor logs its capabilities. First,
/// the CPU keeps A20 masking off, even if hv can't use its SVM, since it runs hv's code all the
/// same.
///
/// # Safety
///
/// `cpu` is the data of the CPU that runs this, which calls it once, at CPL 0 in 64-bit mode, with
/// hv's IDT loaded, after the bootstrap processor's `vmx::locate`, and before it comes online.
pub unsafe fn start(cpu: &'static PerCpu) {
    if !enumerated() {
        return;
    }
    // SAFETY: CPUID enumerates SVM, and the caller guarantees that hv's IDT is loaded.
    if !unsafe { cpu::disable_a20_masking() } {
        A20_OPEN.fetch_add(1, Ordering::Relaxed);
    }
    // SAFETY: as the caller guarantees, this is the CPU's own data, and it isn't online yet.
    let Some(core) = (unsafe { cpu.take_core() }) else {
        error!("SVM: CPU {}: its hold on the hardware is taken", cpu.index);
        return;
    };
    let areas = &raw mut HOST_SAVE;
    // SAFETY: only this CPU uses its area, and only the processor reads or writes it once
    // VM_HSAVE_PA points at it.
    let area = unsafe { &mut (*areas)[cpu.index as usize] };
    let pa = vmx::physical(area as *const HostSave as u64);
    // The permission to the area, which `enable` gives the hardware: its 4 KiB at `pa`, with the
    // provenance of physical addresses. The area is this CPU's own frame of hv's image, which
    // nothing else in hv reaches (docs/TRUSTED.md, "hv's SVM bring-up").
    let perm = Tracked::assume_new();
    // SAFETY: the caller guarantees the CPU's mode, and that hv's IDT, which handles #SX and #GP,
    // is loaded, and `core` is this CPU's hold. The area is this CPU's own frame in hv's image, at
    // `pa`, and the host VMCB is this CPU's own frame of hv's image, which holds none of hv's
    // guests' tables, at a 4-KByte-aligned physical address. Each CPU has an index of its own,
    // and its own data's cell.
    match unsafe {
        cpu::enable(
            core,
            pa,
            perm,
            host_vmcb(cpu.index),
            cpu.index,
            &cpu.flush_asids,
        )
    } {
        Ok(svm) => {
            if cpu.index == 0 {
                let caps = svm.caps().svm();
                info!(
                    "SVM: revision {}, {} ASIDs, nested paging",
                    caps.revision, caps.nasid
                );
            }
            if !svm.r_init() {
                warning!(
                    "SVM: CPU {}: VM_CR.R_INIT reads back clear under a hypervisor, which may not \
                     model it, so an INIT may reset the CPU instead of raising #SX",
                    cpu.index
                );
            }
            // SAFETY: this is the CPU's own data, which no other CPU reads before the CPU comes
            // online, and it isn't online yet.
            unsafe { cpu.set_svm(svm) };
        }
        Err((unusable, core)) => {
            error!("SVM: CPU {}: {}", cpu.index, reason(unusable));
            // SAFETY: this is the CPU's own data, it isn't online yet, and `core` is the hold that
            // `take_core` took above.
            unsafe { cpu.put_core(core) };
        }
    }
}

/// The physical address of the host VMCB of the CPU whose index is `index`, in which the CPU's
/// SVM state stores hv's state (`hv_svm::cpu::Cpu::save_host`).
pub fn host_vmcb(index: u32) -> u64 {
    let vmcbs = &raw const HOST_VMCB;
    // SAFETY: only the entry's address is taken, of a CPU index below `MAX_CPUS`.
    vmx::physical(unsafe { &raw const (*vmcbs)[index as usize] } as u64)
}

/// Why `unusable` keeps a CPU from running guests, in words.
fn reason(unusable: Unusable) -> &'static str {
    match unusable {
        Unusable::Missing(Missing::Svm) => "the CPU has no SVM",
        Unusable::Missing(Missing::Disabled) => "SVM is disabled (VM_CR.SVMDIS)",
        Unusable::Missing(Missing::NestedPaging) => "the CPU has no nested paging",
        Unusable::Missing(Missing::Asids) => "the CPU has no ASID for guests",
        Unusable::Missing(Missing::MemoryEncryptionOff) => {
            "firmware turned memory encryption on (SYSCFG's bit 23 or 26), which hv doesn't support"
        }
        Unusable::Missing(Missing::AddressWidths) => "the CPU's address widths",
        Unusable::HostSave => "VM_HSAVE_PA doesn't take the host save area's address",
        Unusable::RInit => "VM_CR.R_INIT doesn't read back set, so an INIT would reset the CPU",
    }
}

/// Logs how many of the online CPUs have SVM enabled with the bootstrap processor's capabilities
/// (`hv_svm::caps::Caps::same`), if it has SVM enabled itself, warns if any CPU didn't take
/// VM_CR.DIS_A20M (`start`), and publishes what the backend offers on it
/// (`hv_svm::caps::Caps::offer`), which those CPUs offer too, as the capabilities that the CPUs
/// that run guests share (`shared`). They alone run guests: any other CPU, such as an AP that
/// comes online only after this, runs none. Only the first call publishes, as `vmx::share`'s.
///
/// # Safety
///
/// The bootstrap processor runs this once the APs are online, and while no CPU changes its SVM
/// state.
pub unsafe fn share(cpus: &[PerCpu]) {
    /// The SVM state of `cpu`, as the bootstrap processor reads it here.
    fn svm(cpu: &PerCpu) -> Option<&hv_svm::cpu::Cpu> {
        // SAFETY: this is the bootstrap processor, which reads the CPUs' SVM state once they're
        // online, and every CPU sets its own before it comes online and changes it no more.
        unsafe { cpu.svm() }
    }
    let Some(bsp) = cpus.first().and_then(svm) else {
        return;
    };
    let (mut enabled, mut online, mut members) = (0, 0, 0u64);
    for cpu in cpus.iter().filter(|cpu| cpu.online.load(Ordering::Acquire)) {
        online += 1;
        match svm(cpu) {
            Some(this) if this.caps().same(bsp.caps()) => {
                enabled += 1;
                members |= 1 << cpu.index;
            }
            Some(_) => error!(
                "SVM: CPU {}: capabilities unlike the bootstrap processor's: it runs no guests",
                cpu.index
            ),
            None => {}
        }
    }
    info!("SVM enabled on {enabled} of {online} CPUs");
    let open = A20_OPEN.load(Ordering::Relaxed);
    if open > 0 {
        warning!(
            "SVM: VM_CR.DIS_A20M doesn't read back set (CPUs: {open}), so the root could reach \
             hv's memory if the platform still masks address bit 20"
        );
    }
    if SHARED.claimed.swap(true, Ordering::AcqRel) {
        return;
    }
    // SAFETY: only the call that claimed the shared values writes them, before it publishes them,
    // and no CPU reads them before that.
    unsafe { *SHARED.caps.get() = Some(bsp.caps().offer()) };
    SHARED.members.store(members, Ordering::Relaxed);
    SHARED.published.store(true, Ordering::Release);
}

/// The capabilities that the CPUs that run guests share, once the bootstrap processor has
/// published them (`share`), for the CPU that runs this: `None` before, or if this CPU runs no
/// guests, because it wasn't online with SVM enabled then, or its capabilities aren't the
/// bootstrap processor's. Each such CPU's own SVM capabilities are the bootstrap processor's
/// (`hv_svm::caps::Caps::same`), so the backend may check against its own.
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

/// Whether the CPU with index `index` runs guests under SVM, as the bootstrap processor admitted
/// it when it published the shared capabilities (`share`): false before, and for a CPU that
/// `shared` gives `None`. The set never changes once published.
pub fn runs_guests(index: u32) -> bool {
    SHARED.published.load(Ordering::Acquire)
        && SHARED.members.load(Ordering::Relaxed) & (1u64 << index) != 0
}

/// What the CPUs that run guests under SVM let a guest run natively (`Svm::native`): the shared
/// capabilities' (`hv_svm::caps::Caps::native`), or nothing where this CPU runs no guests.
pub fn native() -> Native {
    shared().map_or(world::NO_NATIVE, |caps| caps.native)
}

/// The processor for guest runs of the CPU that runs this, whose data is `cpu`, with its gate,
/// `gate`: hv-svm's `Runner`, which the CPU builds the first time, from its SVM state (`start`),
/// and holds from then on. To build it, it VMSAVEs hv's state into its host VMCB, and hands the
/// runner the CPU, hv's wiring of the root's runs, that VMCB, the gate, and its kick of itself (its
/// kick flag and x2APIC ID). None if the CPU didn't enable SVM.
///
/// # Safety
///
/// `cpu` is the data of the CPU that runs this, at CPL 0 in 64-bit mode with RFLAGS.IF clear, once
/// the bootstrap processor's `share` has returned. The CPU has made its last write of the state
/// that VMSAVE stores: FS and GS, with their bases, TR and LDTR, with their hidden parts,
/// KernelGsBase, STAR, LSTAR, CSTAR, SFMASK, and the SYSENTER MSRs; nothing in hv writes them once
/// the CPU has started. `gate` is the CPU's gate, which hv's work for the CPU sets, and only the
/// caller holds the processor from now on. The caller enters no guest through the processor before
/// hv's mitigation glue has given it hv's IA32_SPEC_CTRL (`mitigation::apply_svm`), which a CPU
/// that has the MSR must take to run guests at all (`SpecCtrl::covers`), and it keeps those
/// mitigations for every run.
#[allow(
    clippy::mut_from_ref,
    reason = "the processor is the calling CPU's own, which only the caller holds from now on"
)]
pub unsafe fn processor(
    cpu: &'static PerCpu,
    gate: &'static AtomicU32,
) -> Option<&'static mut Runner<Wiring>> {
    // SAFETY: as the caller guarantees, this is the CPU's own data, and only the caller reaches its
    // processor.
    if unsafe { cpu.runner_mut() }.is_none() {
        // SAFETY: the bootstrap processor's `share` has read every CPU's SVM state.
        let svm = unsafe { cpu.take_svm() }?;
        // SAFETY: the processor is this CPU, whose SVM state `svm` is, so SVM is on, with the CPU's
        // own host VMCB, and the CPU has made its last write of the state that VMSAVE stores, as
        // the caller guarantees.
        unsafe { svm.save_host() };
        let host = host_vmcb(cpu.index);
        let kick = Kick {
            flag: &cpu.kick,
            apic_id: cpu.apic_id,
        };
        // SAFETY: the processor is this CPU, which runs guests through the runner alone, with
        // RFLAGS.IF clear, as the caller does. `host` holds hv's state as `save_host` just stored
        // it on this CPU, which hv doesn't change from then on, as the caller guarantees, and
        // nothing else writes it. IA32_DEBUGCTL holds 0, which `cpu::enable` wrote and nothing in
        // hv changes. hv's work for the CPU sets `gate`, the CPU's gate. hv runs its CPUs' local
        // APICs in x2APIC mode, and the kick's flag and ID are the CPU's. As the caller
        // guarantees, no guest runs through the runner before hv's mitigation glue has given it
        // hv's IA32_SPEC_CTRL (`mitigation::apply_svm`), which a CPU that has the MSR must take to
        // run guests at all (`SpecCtrl::covers`), and those mitigations stay for every run. In
        // test-child builds, the child smoke test's runners ran guests on the CPU before, with
        // the same mitigations (`mitigation::svm_mitigations`), and gave its state back.
        let runner = unsafe { Runner::new(svm, Wiring::root(), host, Some(gate), Some(kick)) };
        // SAFETY: this is the CPU's own data, and it holds no reference to its processor.
        unsafe { cpu.set_runner(runner) };
    }
    // SAFETY: as the caller guarantees, only the caller holds the processor from now on.
    unsafe { cpu.runner_mut() }
}
