// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! SVM on every CPU that has it (docs/architecture/svm-backend.md, M8): each CPU enables SVM with a
//! host save area of its own in hv's image, an AP as it starts, and the bootstrap processor before
//! it starts the APs, as each one enters VMX operation where it has VMX instead. Enabling also sets
//! VM_CR.R_INIT, so that an INIT at the CPU, whether it reaches hv or a guest, raises #SX, which
//! stops hv, instead of resetting the CPU. A CPU that hv can't use logs why. Once the APs are
//! online, the bootstrap processor logs how many CPUs have SVM enabled with its own capabilities,
//! which alone will run guests, as hv-virt requires of the CPUs that do.

use core::sync::atomic::Ordering;

use hv_intrinsics::cpu::cpuid;
use hv_svm::caps::Missing;
use hv_svm::cpu::{self, HostSave, Unusable};

use crate::log::{error, info};
use crate::percpu::{MAX_CPUS, PerCpu};
use crate::vmx;

/// The CPUs' host save areas, by CPU index.
static mut HOST_SAVE: [HostSave; MAX_CPUS] = [const { HostSave([0; 4096]) }; MAX_CPUS];

/// Whether CPUID enumerates SVM (Fn8000_0001_ECX[2]).
fn enumerated() -> bool {
    cpuid(0x8000_0000, 0).eax >= 0x8000_0001 && cpuid(0x8000_0001, 0).ecx & 4 != 0
}

/// Enables SVM on this CPU, whose data is `cpu`, if CPUID enumerates it, and records it there. The
/// bootstrap processor logs its capabilities.
///
/// # Safety
///
/// `cpu` is the data of the CPU that runs this, which calls it once, at CPL 0 in 64-bit mode, with
/// hv's IDT loaded, after the bootstrap processor's `vmx::locate`, and before it comes online.
pub unsafe fn start(cpu: &PerCpu) {
    if !enumerated() {
        return;
    }
    let areas = &raw mut HOST_SAVE;
    // SAFETY: only this CPU uses its area, and only the processor reads or writes it once
    // VM_HSAVE_PA points at it.
    let area = unsafe { &mut (*areas)[cpu.index as usize] };
    let pa = vmx::physical(area as *const HostSave as u64);
    // SAFETY: the caller guarantees the CPU's mode, and that hv's IDT, which handles #SX, is
    // loaded, and the area is this CPU's own frame in hv's image, at `pa`.
    match unsafe { cpu::enable(pa) } {
        Ok(svm) => {
            if cpu.index == 0 {
                let caps = svm.caps().svm();
                info!(
                    "SVM: revision {}, {} ASIDs, nested paging",
                    caps.revision, caps.nasid
                );
            }
            // SAFETY: this is the CPU's own data, which no other CPU reads before the CPU comes
            // online, and it isn't online yet.
            unsafe { cpu.set_svm(svm) };
        }
        Err(unusable) => error!("SVM: CPU {}: {}", cpu.index, reason(unusable)),
    }
}

/// Why `unusable` keeps a CPU from running guests, in words.
fn reason(unusable: Unusable) -> &'static str {
    match unusable {
        Unusable::Missing(Missing::Svm) => "the CPU has no SVM",
        Unusable::Missing(Missing::Disabled) => "SVM is disabled (VM_CR.SVMDIS)",
        Unusable::Missing(Missing::NestedPaging) => "the CPU has no nested paging",
        Unusable::Missing(Missing::Asids) => "the CPU has no ASID for guests",
        Unusable::Missing(Missing::AddressWidths) => "the CPU's address widths",
        Unusable::HostSave => "VM_HSAVE_PA doesn't take the host save area's address",
    }
}

/// Logs how many of the online CPUs have SVM enabled with the bootstrap processor's capabilities
/// (`hv_svm::caps::Caps::same`), if it has SVM enabled itself.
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
    let (mut enabled, mut online) = (0, 0);
    for cpu in cpus.iter().filter(|cpu| cpu.online.load(Ordering::Acquire)) {
        online += 1;
        match svm(cpu) {
            Some(this) if this.caps().same(bsp.caps()) => enabled += 1,
            Some(_) => error!(
                "SVM: CPU {}: capabilities unlike the bootstrap processor's: it runs no guests",
                cpu.index
            ),
            None => {}
        }
    }
    info!("SVM enabled on {enabled} of {online} CPUs");
}
