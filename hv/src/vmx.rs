// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VMX on every CPU (docs/PLAN.md section 9.4, vmx-enable): each CPU enters VMX root operation on
//! the page tables that it keeps, once its descriptor tables, its IDT, and its x2APIC are set up,
//! with a VMXON region of its own in hv's image: an AP as it starts, and the bootstrap processor
//! once it's on hv's page tables. It takes the CPU's host state then, which its VMCSs return to. A
//! CPU that hv can't use logs why and stays outside VMX operation.

use core::sync::atomic::{AtomicU64, Ordering};

use hv_abi::boot::BootInfo;
use hv_vmx::cpu::{self, HostTables, Region};

use crate::gdt;
use crate::idt;
use crate::log::{error, info};
use crate::percpu::{MAX_CPUS, PerCpu};

/// The CPUs' VMXON regions, by CPU index.
static mut REGIONS: [Region; MAX_CPUS] = [const { Region([0; 1024]) }; MAX_CPUS];

/// How far above its physical address hv's image is linked: a linear address in the image less
/// this is its physical address, on the entry page tables and on hv's alike. The bootstrap
/// processor records it before any CPU enters VMX operation.
static IMAGE_OFFSET: AtomicU64 = AtomicU64::new(0);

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

/// Enters VMX root operation on this CPU, whose data is `cpu`, and records it there. Each CPU
/// does so on the page tables that it keeps, whose CR3 its host state holds: an AP as it starts,
/// and the bootstrap processor once it's on hv's page tables.
///
/// # Safety
///
/// `cpu` is the data of the CPU that runs this, which calls it once, at CPL 0 in 64-bit mode, on
/// the page tables that it keeps, after the bootstrap processor's `locate`: an AP before it comes
/// online, and the bootstrap processor, whose VMX state no AP reads, after it starts the APs.
pub unsafe fn start(cpu: &PerCpu) {
    let regions = &raw mut REGIONS;
    // SAFETY: only this CPU uses its region, and only here and while it's in VMX operation.
    let region = unsafe { &mut (*regions)[cpu.index as usize] };
    let pa = physical(region as *const Region as u64);
    // SAFETY: the caller guarantees the CPU's state, with its tables loaded and its GS base at
    // `cpu`, and the region is this CPU's own frame in hv's image, at `pa`.
    match unsafe { cpu::enter(region, pa, cpu.index, &tables(cpu)) } {
        Ok(vmx) => {
            info!(
                "vmx: CPU {}: VMXON, revision {}",
                cpu.index,
                vmx.caps().revision()
            );
            // SAFETY: this is the CPU's own data, which no other CPU reads yet: an AP isn't online,
            // and no AP reads the bootstrap processor's.
            unsafe { cpu.set_vmx(vmx) };
        }
        Err(unusable) => error!("vmx: CPU {}: unusable: {unusable:?}", cpu.index),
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

/// Logs how many of the online CPUs are in VMX root operation.
///
/// # Safety
///
/// The bootstrap processor runs this.
pub unsafe fn summarize(cpus: &[PerCpu]) {
    let online = cpus.iter().filter(|cpu| cpu.online.load(Ordering::Acquire));
    let (count, vmx) = online.fold((0, 0), |(count, vmx), cpu| {
        // SAFETY: this is the bootstrap processor, which reads its own VMX state and an AP's only
        // once it has seen the AP online.
        (count + 1, vmx + usize::from(unsafe { cpu.vmx() }.is_some()))
    });
    info!("vmx: {vmx} of {count} online CPUs in VMX operation");
}
