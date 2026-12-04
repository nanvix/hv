// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The speculation mitigations around hv's guests (docs/architecture/partitions-and-world-switch.md,
//! "Speculation mitigations"). hv-vp's verified `mitigation` makes every choice; this glue only
//! reads what each CPU enumerates, feeds it in, and applies the results.
//!
//! Each CPU enumerates itself as it starts, before it comes online (`enumerate`). Once the APs are
//! online, the bootstrap processor has hv-vp choose hv's IA32_SPEC_CTRL from their records, one
//! value for every CPU (`mitigation::SpecCtrl::shared`, `share`). Each CPU then checks that it can
//! take the value, has its NMI handler run with it, and hands its mitigations to hv-vmx's entry and
//! exit before it first enters a guest (`apply`). IBPB on each partition change is DispatchVp's
//! (`ibpb`), and so is running children only on the CPUs that enumerate the bootstrap processor's
//! controls of IA32_SPEC_CTRL (`runs_children`), since a child's value moves with its VP.

use core::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, Ordering};

use hv_intrinsics::{cpu, msr};
use hv_vmx::cpu::{BhbClear, Cpu, Mitigations};
use hv_vp::mitigation::{ARCH_CAPABILITIES, Enumerated, SpecCtrl};

use crate::log::{error, info};
use crate::percpu::{self, MAX_CPUS, PerCpu};
use crate::{nmi, stop};

/// IA32_ARCH_CAPABILITIES.
const ARCH_CAPABILITIES_MSR: u32 = 0x10a;

/// IA32_PRED_CMD, and its IBPB command.
const PRED_CMD_MSR: u32 = 0x49;
const IBPB: u64 = 1 << 0;

/// What a CPU enumerated, once it has (`known`), and, once it applied its mitigations, whether it
/// has IBPB and whether it may run children.
struct Enumeration {
    known: AtomicBool,
    vendor: [AtomicU32; 3],
    leaf1_eax: AtomicU32,
    leaf7_edx: AtomicU32,
    leaf7_2_edx: AtomicU32,
    arch_capabilities: AtomicU64,
    leaf8000_0008_ebx: AtomicU32,
    leaf8000_0021_eax: AtomicU32,
    leaf8000_0021_ecx: AtomicU32,
    ibpb: AtomicBool,
    children: AtomicBool,
}

static ENUMERATIONS: [Enumeration; MAX_CPUS] = [const {
    Enumeration {
        known: AtomicBool::new(false),
        vendor: [const { AtomicU32::new(0) }; 3],
        leaf1_eax: AtomicU32::new(0),
        leaf7_edx: AtomicU32::new(0),
        leaf7_2_edx: AtomicU32::new(0),
        arch_capabilities: AtomicU64::new(0),
        leaf8000_0008_ebx: AtomicU32::new(0),
        leaf8000_0021_eax: AtomicU32::new(0),
        leaf8000_0021_ecx: AtomicU32::new(0),
        ibpb: AtomicBool::new(false),
        children: AtomicBool::new(false),
    }
}; MAX_CPUS];

/// The `SpecCtrl` that the bootstrap processor shared, as bits: its fields and `PUBLISHED`.
static SHARED: AtomicU8 = AtomicU8::new(0);
const MSR: u8 = 1 << 0;
const IBRS: u8 = 1 << 1;
const BHI_DIS_S: u8 = 1 << 2;
const PUBLISHED: u8 = 1 << 7;

/// The bootstrap processor's index, which `share` sets before it publishes `SHARED`: the CPUs whose
/// controls of IA32_SPEC_CTRL are the bootstrap processor's run children.
static BOOT: AtomicU32 = AtomicU32::new(0);

/// Records what the CPU that runs this, whose data is `cpu`, enumerates for its mitigations:
/// CPUID's vendor and leaf 1's EAX, with the CPU's family, leaf 7's EDX for subleaves 0 and 2,
/// IA32_ARCH_CAPABILITIES where CPUID lists it, and leaves 80000008H's EBX and 80000021H's EAX and
/// ECX, where AMD enumerates IBPB, IA32_SPEC_CTRL, Automatic IBRS, and the vulnerabilities that
/// don't affect the CPU, each read only where the CPU has it. The CPU calls this before it comes
/// online.
pub fn enumerate(cpu: &PerCpu) {
    let leaf0 = cpu::cpuid(0, 0);
    let (leaf7_eax, leaf7_edx) = if leaf0.eax >= 7 {
        let leaf7 = cpu::cpuid(7, 0);
        (leaf7.eax, leaf7.edx)
    } else {
        (0, 0)
    };
    let leaf7_2_edx = if leaf7_eax >= 2 {
        cpu::cpuid(7, 2).edx
    } else {
        0
    };
    let arch_capabilities = if leaf7_edx & ARCH_CAPABILITIES != 0 {
        // SAFETY: CPUID lists IA32_ARCH_CAPABILITIES, which is read-only.
        unsafe { msr::read(ARCH_CAPABILITIES_MSR) }
    } else {
        0
    };
    let extended = cpu::cpuid(0x8000_0000, 0).eax;
    let leaf8000_0008_ebx = if extended >= 0x8000_0008 {
        cpu::cpuid(0x8000_0008, 0).ebx
    } else {
        0
    };
    let (leaf8000_0021_eax, leaf8000_0021_ecx) = if extended >= 0x8000_0021 {
        let leaf = cpu::cpuid(0x8000_0021, 0);
        (leaf.eax, leaf.ecx)
    } else {
        (0, 0)
    };
    let e = &ENUMERATIONS[cpu.index as usize];
    for (word, value) in e.vendor.iter().zip([leaf0.ebx, leaf0.edx, leaf0.ecx]) {
        word.store(value, Ordering::Relaxed);
    }
    e.leaf1_eax.store(cpu::cpuid(1, 0).eax, Ordering::Relaxed);
    e.leaf7_edx.store(leaf7_edx, Ordering::Relaxed);
    e.leaf7_2_edx.store(leaf7_2_edx, Ordering::Relaxed);
    e.arch_capabilities
        .store(arch_capabilities, Ordering::Relaxed);
    e.leaf8000_0008_ebx
        .store(leaf8000_0008_ebx, Ordering::Relaxed);
    e.leaf8000_0021_eax
        .store(leaf8000_0021_eax, Ordering::Relaxed);
    e.leaf8000_0021_ecx
        .store(leaf8000_0021_ecx, Ordering::Relaxed);
    e.known.store(true, Ordering::Release);
}

/// What CPU `index` enumerated. Every CPU enumerates before it comes online, so an online CPU that
/// didn't is a bug in hv, which stops.
fn enumerated(index: usize) -> Enumerated {
    let e = &ENUMERATIONS[index];
    if !e.known.load(Ordering::Acquire) {
        stop::fatal(|| error!("mitigations: CPU {index} is online but didn't enumerate"));
    }
    Enumerated {
        vendor: e.vendor.each_ref().map(|word| word.load(Ordering::Relaxed)),
        leaf1_eax: e.leaf1_eax.load(Ordering::Relaxed),
        leaf7_edx: e.leaf7_edx.load(Ordering::Relaxed),
        leaf7_2_edx: e.leaf7_2_edx.load(Ordering::Relaxed),
        arch_capabilities: e.arch_capabilities.load(Ordering::Relaxed),
        leaf8000_0008_ebx: e.leaf8000_0008_ebx.load(Ordering::Relaxed),
        leaf8000_0021_eax: e.leaf8000_0021_eax.load(Ordering::Relaxed),
        leaf8000_0021_ecx: e.leaf8000_0021_ecx.load(Ordering::Relaxed),
    }
}

/// Has hv-vp's verified `SpecCtrl::shared` choose hv's IA32_SPEC_CTRL from what the online CPUs
/// enumerated, which each CPU then takes (`apply`): a CPU that lacks the MSR where another has it
/// can't take it, nor can a CPU that comes online later with the MSR where none had it, and such a
/// CPU runs no guest. The bootstrap processor runs this once the APs are online, and before any
/// CPU enters a guest.
pub fn share() {
    let mut cpus = [Enumerated {
        vendor: [0; 3],
        leaf1_eax: 0,
        leaf7_edx: 0,
        leaf7_2_edx: 0,
        arch_capabilities: 0,
        leaf8000_0008_ebx: 0,
        leaf8000_0021_eax: 0,
        leaf8000_0021_ecx: 0,
    }; MAX_CPUS];
    let mut n = 0;
    for cpu in percpu::cpus()
        .iter()
        .filter(|cpu| cpu.online.load(Ordering::Acquire))
    {
        cpus[n] = enumerated(cpu.index as usize);
        n += 1;
    }
    let allowed = SpecCtrl::shared(&cpus[..n]);
    match allowed.value() {
        Some(value) => info!("mitigations: hv's IA32_SPEC_CTRL is {value:#x}"),
        None => info!("mitigations: hv leaves IA32_SPEC_CTRL alone"),
    }
    let bit = |set: bool, bit: u8| if set { bit } else { 0 };
    let bits = bit(allowed.msr, MSR) | bit(allowed.ibrs, IBRS) | bit(allowed.bhi_dis_s, BHI_DIS_S);
    BOOT.store(percpu::current().index, Ordering::Relaxed);
    SHARED.store(bits | PUBLISHED, Ordering::Release);
}

/// Hands the mitigations of the CPU that runs this, whose data is `cpu`, to hv-vmx's entry and
/// exit, `vmx`, which loads hv's IA32_SPEC_CTRL, and has hv's NMI handler run with that value on
/// the CPU (`nmi::protect_spec_ctrl`). Returns false, applying nothing, if the CPU can't run guests
/// with hv's value (`SpecCtrl::covers`), as when it came online after the bootstrap processor
/// shared it and lacks one of its controls, or has the MSR where hv leaves it alone: the CPU must
/// then run no guest.
///
/// # Safety
///
/// `vmx` is the CPU's own VMX state, and the CPU calls this once, before its first guest entry and
/// after the bootstrap processor's `share`.
pub unsafe fn apply(cpu: &PerCpu, vmx: &mut Cpu) -> bool {
    let index = cpu.index as usize;
    let bits = SHARED.load(Ordering::Acquire);
    if bits & PUBLISHED == 0 {
        stop::fatal(|| error!("mitigations: CPU {index} enters a guest before they're shared"));
    }
    let allowed = SpecCtrl {
        msr: bits & MSR != 0,
        ibrs: bits & IBRS != 0,
        bhi_dis_s: bits & BHI_DIS_S != 0,
    };
    let e = enumerated(index);
    if !allowed.covers(e) {
        return false;
    }
    let chosen = e.choose();
    let spec_ctrl = allowed.value();
    nmi::protect_spec_ctrl(cpu, spec_ctrl);
    let m = Mitigations {
        spec_ctrl,
        flush_l1d: chosen.l1d_flush,
        verw: chosen.verw,
        fill_rsb: chosen.rsb_fill,
        clear_bhb: chosen.clears_bhb(spec_ctrl).then_some(BhbClear::Long),
    };
    // An NMI between an exit and the exit's branch-history clear runs the clear in its entry.
    nmi::protect_bhb(cpu, m.clear_bhb);
    // SAFETY: the CPU has what `m` turns on: IA32_SPEC_CTRL with the controls that the value sets
    // (`covers`), and IA32_FLUSH_CMD where `choose` flushes L1D. The MSR takes every value that a
    // guest gives it here: the root's vCPU runs only on this CPU, so its values are ones that this
    // CPU took. A child's VP moves between CPUs, so children run only on the CPUs that enumerate
    // the bootstrap processor's controls of the MSR, where it takes the same values: DispatchVp's
    // glue checks `runs_children` before it runs a child. The tests that run child blocks
    // (child-smoke and vmx-smoke) run under QEMU, whose CPUs all enumerate the same controls.
    // hv's NMI entry restores the value that it finds, and nothing else in hv writes the MSR.
    unsafe { vmx.set_mitigations(m) };
    let children = enumerated(BOOT.load(Ordering::Relaxed) as usize).same_controls(e);
    let record = &ENUMERATIONS[index];
    record.ibpb.store(chosen.ibpb, Ordering::Relaxed);
    record.children.store(children, Ordering::Relaxed);
    info!("mitigations: CPU {index}: {m:?}, IBPB {}", chosen.ibpb);
    if !children {
        info!("mitigations: CPU {index} runs no children: its IA32_SPEC_CTRL controls differ");
    }
    true
}

/// Whether the CPU that runs this may run children: it enumerates the bootstrap processor's
/// controls of IA32_SPEC_CTRL (hv-vp's verified `Enumerated::same_controls`), which `apply`
/// checked, so that a child's value, which its VP carries between CPUs, is one that the MSR takes
/// here too. False before the CPU applied its mitigations.
pub fn runs_children() -> bool {
    ENUMERATIONS[percpu::current().index as usize]
        .children
        .load(Ordering::Relaxed)
}

/// Has the CPU that runs this drop the branch predictions trained so far (IBPB), on a partition
/// change, where `choose` found that the CPU has IBPB.
pub fn ibpb() {
    let index = percpu::current().index as usize;
    if ENUMERATIONS[index].ibpb.load(Ordering::Relaxed) {
        // SAFETY: CPUID lists IA32_PRED_CMD, whose IBPB command only drops predictions.
        unsafe { msr::write(PRED_CMD_MSR, IBPB) };
    }
}

/// Whether the CPU that runs this has IBPB, as `choose` found: whether it has IA32_PRED_CMD.
pub fn has_ibpb() -> bool {
    ENUMERATIONS[percpu::current().index as usize]
        .ibpb
        .load(Ordering::Relaxed)
}
