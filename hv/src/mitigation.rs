// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The speculation mitigations around hv's guests (docs/architecture/partitions-and-world-switch.md,
//! "Speculation mitigations"). hv-vp's verified `mitigation` makes every choice; this glue only
//! reads what each CPU enumerates, feeds it in, and applies the results.
//!
//! Each CPU enumerates itself as it starts, before it comes online (`enumerate`), and on AMD's CPUs
//! sets the bits of the configuration MSRs that hv-vp chooses for it, recording whether
//! BpSpecReduce reads back set, and probes for SBPB (`settle`). Once the APs are online, the
//! bootstrap processor has hv-vp choose hv's IA32_SPEC_CTRL from their records, one value for every
//! CPU (`mitigation::SpecCtrl::shared`, `share`), and decide whether hv starts on them
//! (`SpecCtrl::refusal`): it refuses where a CPU is known to lack a fix against a vulnerability that
//! affects it, unless hv.toml's development-only override lets it, and warns of each other gap
//! (`Enumerated::gaps`). Each CPU then checks that it can take the
//! value, has its NMI handler run with it, and hands its mitigations to hv-vmx's entry and exit
//! (`apply`), or to hv-svm's VMRUN trampoline, with EFER's Automatic IBRS where hv-vp picks it
//! (`apply_svm`), before its first guest entry through its processor. In test-child builds, the
//! child smoke test's runners enter guests on the bootstrap processor before that under SVM, with
//! the same mitigations, which `svm_mitigations` gives them without recording them. IBPB on each
//! partition change is DispatchVp's (`ibpb`), and so is running children only on the CPUs that
//! enumerate the bootstrap processor's controls of IA32_SPEC_CTRL, and the facts about speculation
//! that a child's CPUID offers, since a child's value and CPUID move with its VP, and that aren't
//! below v0's floor for AMD's CPUs (`runs_children`).

use core::fmt;
use core::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, Ordering};

use hv_abi::boot::UnsafeSettings;
use hv_intrinsics::{cpu, msr};
use hv_vmx::cpu::{BhbClear, Cpu, Mitigations};
use hv_vp::mitigation::refusal::Refused;
use hv_vp::mitigation::{
    ARCH_CAPABILITIES, Enumerated, HYPERVISOR, Mitigations as Chosen, SpecCtrl,
};

use crate::log::{error, info, warning};
use crate::percpu::{self, MAX_CPUS, PerCpu};
use crate::{gdt, nmi, stop};

/// IA32_ARCH_CAPABILITIES.
const ARCH_CAPABILITIES_MSR: u32 = 0x10a;

/// IA32_PRED_CMD, and its IBPB and SBPB commands.
const PRED_CMD_MSR: u32 = 0x49;
const IBPB: u64 = 1 << 0;
const SBPB: u64 = 1 << 7;

/// IA32_SPEC_CTRL.
const SPEC_CTRL_MSR: u32 = 0x48;

/// IA32_EFER, and AMD's Automatic IBRS enable in it (AIBRSE, bit 21; APM Vol. 2 §3.1.7).
const EFER_MSR: u32 = 0xc000_0080;
const EFER_AIBRSE: u64 = 1 << 21;

/// AMD's configuration MSRs whose bits `settle` sets: FP_CFG, DE_CFG, BP_CFG, and DE_CFG2.
const FP_CFG_MSR: u32 = 0xc001_1028;
const DE_CFG_MSR: u32 = 0xc001_1029;
const BP_CFG_MSR: u32 = 0xc001_102e;
const DE_CFG2_MSR: u32 = 0xc001_10e3;

/// BP_CFG's BpSpecReduce, whose read-back `settle` records (`Enumerated::bp_spec_reduce_set`).
const BP_SPEC_REDUCE: u64 = 1 << 4;

/// DE_CFG's LFENCE_SERIALIZE, whose read-back `settle` records (`Enumerated::lfence_set`).
const LFENCE_SERIALIZE: u64 = 1 << 1;

/// A bit that `settle` sets: the field of `choose`'s mitigations that picks it, its MSR, the bit,
/// and its name, as Linux has it.
type Setting = (fn(&Chosen) -> bool, u32, u64, &'static str);

/// The bits that `settle` sets.
const SETTINGS: [Setting; 7] = [
    (
        |m| m.lfence_serialize,
        DE_CFG_MSR,
        LFENCE_SERIALIZE,
        "DE_CFG's LFENCE_SERIALIZE",
    ),
    (
        |m| m.zenbleed,
        DE_CFG_MSR,
        1 << 9,
        "DE_CFG's fix against Zenbleed",
    ),
    (
        |m| m.suppress_nobr_pred,
        DE_CFG2_MSR,
        1 << 1,
        "DE_CFG2's SUPPRESS_NOBR_PRED",
    ),
    (
        |m| m.bp_spec_reduce,
        BP_CFG_MSR,
        BP_SPEC_REDUCE,
        "BP_CFG's BpSpecReduce",
    ),
    (
        |m| m.shared_btb_fix,
        BP_CFG_MSR,
        1 << 5,
        "BP_CFG's SHARED_BTB_FIX",
    ),
    (
        |m| m.op_cache_fix,
        BP_CFG_MSR,
        1 << 33,
        "BP_CFG's op-cache fix",
    ),
    (
        |m| m.fp_denorm_fix,
        FP_CFG_MSR,
        1 << 9,
        "FP_CFG's fix against FPDSS",
    ),
];

/// What a CPU enumerated, once it has (`known`), whether it took SBPB where hv probed it and whether
/// its BpSpecReduce reads back set where hv set it (`settle`), whether hv warned of its gaps
/// (`warn_gaps`), and, once it applied its mitigations, whether it has IBPB and whether it may run
/// children.
struct Enumeration {
    known: AtomicBool,
    vendor: [AtomicU32; 3],
    leaf1_eax: AtomicU32,
    leaf1_ecx: AtomicU32,
    leaf7_edx: AtomicU32,
    leaf7_2_edx: AtomicU32,
    arch_capabilities: AtomicU64,
    leaf8000_0008_ebx: AtomicU32,
    leaf8000_0021_eax: AtomicU32,
    leaf8000_0021_ecx: AtomicU32,
    sbpb: AtomicBool,
    bp_spec_reduce_set: AtomicBool,
    auto_ibrs_set: AtomicBool,
    lfence_set: AtomicBool,
    warned: AtomicBool,
    ibpb: AtomicBool,
    children: AtomicBool,
}

static ENUMERATIONS: [Enumeration; MAX_CPUS] = [const {
    Enumeration {
        known: AtomicBool::new(false),
        vendor: [const { AtomicU32::new(0) }; 3],
        leaf1_eax: AtomicU32::new(0),
        leaf1_ecx: AtomicU32::new(0),
        leaf7_edx: AtomicU32::new(0),
        leaf7_2_edx: AtomicU32::new(0),
        arch_capabilities: AtomicU64::new(0),
        leaf8000_0008_ebx: AtomicU32::new(0),
        leaf8000_0021_eax: AtomicU32::new(0),
        leaf8000_0021_ecx: AtomicU32::new(0),
        sbpb: AtomicBool::new(false),
        bp_spec_reduce_set: AtomicBool::new(false),
        auto_ibrs_set: AtomicBool::new(false),
        lfence_set: AtomicBool::new(false),
        warned: AtomicBool::new(false),
        ibpb: AtomicBool::new(false),
        children: AtomicBool::new(false),
    }
}; MAX_CPUS];

/// The `SpecCtrl` that the bootstrap processor shared, as bits: its fields, whether hv.toml's
/// development-only override lets hv start on a CPU that's known to lack a fix (`WITHOUT_FIXES`),
/// and `PUBLISHED`.
static SHARED: AtomicU8 = AtomicU8::new(0);
const MSR: u8 = 1 << 0;
const IBRS: u8 = 1 << 1;
const BHI_DIS_S: u8 = 1 << 2;
const WITHOUT_FIXES: u8 = 1 << 3;
const PUBLISHED: u8 = 1 << 7;

/// The bootstrap processor's index, which `share` sets before it publishes `SHARED`: the CPUs whose
/// controls of IA32_SPEC_CTRL are the bootstrap processor's run children.
static BOOT: AtomicU32 = AtomicU32::new(0);

/// Records what the CPU that runs this, whose data is `cpu`, enumerates for its mitigations:
/// CPUID's vendor and leaf 1's EAX, with the CPU's family and model, and ECX, which says whether the
/// CPU has AVX and whether it runs under a hypervisor, leaf 7's EDX for subleaves 0 and 2,
/// IA32_ARCH_CAPABILITIES where CPUID lists it, and leaves 80000008H's EBX and 80000021H's EAX and
/// ECX, where AMD enumerates IBPB, IA32_SPEC_CTRL, Automatic IBRS, and the vulnerabilities that
/// don't affect the CPU, each read only where the CPU has it. The CPU calls this before it comes
/// online, and the bootstrap processor before it picks the root's backend by the vendor that this
/// records (`backend::pick`).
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
    let leaf1 = cpu::cpuid(1, 0);
    e.leaf1_eax.store(leaf1.eax, Ordering::Relaxed);
    e.leaf1_ecx.store(leaf1.ecx, Ordering::Relaxed);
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

/// What CPU `index` enumerated. Every CPU enumerates before its test hooks run and before it comes
/// online, so a CPU that didn't is a bug in hv, which stops.
pub fn enumerated(index: usize) -> Enumerated {
    let e = &ENUMERATIONS[index];
    if !e.known.load(Ordering::Acquire) {
        stop::fatal(|| error!("mitigations: CPU {index} didn't enumerate"));
    }
    Enumerated {
        vendor: e.vendor.each_ref().map(|word| word.load(Ordering::Relaxed)),
        leaf1_eax: e.leaf1_eax.load(Ordering::Relaxed),
        leaf1_ecx: e.leaf1_ecx.load(Ordering::Relaxed),
        leaf7_edx: e.leaf7_edx.load(Ordering::Relaxed),
        leaf7_2_edx: e.leaf7_2_edx.load(Ordering::Relaxed),
        arch_capabilities: e.arch_capabilities.load(Ordering::Relaxed),
        leaf8000_0008_ebx: e.leaf8000_0008_ebx.load(Ordering::Relaxed),
        leaf8000_0021_eax: e.leaf8000_0021_eax.load(Ordering::Relaxed),
        leaf8000_0021_ecx: e.leaf8000_0021_ecx.load(Ordering::Relaxed),
        sbpb: e.sbpb.load(Ordering::Relaxed),
        bp_spec_reduce_set: e.bp_spec_reduce_set.load(Ordering::Relaxed),
        auto_ibrs_set: e.auto_ibrs_set.load(Ordering::Relaxed),
        lfence_set: e.lfence_set.load(Ordering::Relaxed),
    }
}

/// Sets, on the CPU that runs this, whose data is `cpu`, the bits of AMD's configuration MSRs that
/// hv-vp's verified `choose` picks from the CPU's record (`SETTINGS`): DE_CFG's LFENCE_SERIALIZE
/// and fix against Zenbleed, DE_CFG2's SUPPRESS_NOBR_PRED, BP_CFG's BpSpecReduce, SHARED_BTB_FIX,
/// and op-cache fix, and FP_CFG's fix against FPDSS. Each is a read-modify-write that leaves the
/// MSR's other bits alone, through the accessors that recover from #GP, so a CPU that lacks the MSR
/// or refuses the bit, as a hypervisor may, doesn't fault: hv warns that the bit isn't set, and
/// runs on. The CPU records whether BpSpecReduce reads back set (`Enumerated::bp_spec_reduce_set`):
/// where it doesn't, `choose` takes IBPB after a child's exits against SRSO instead where the CPU
/// has IBPB, and the warning says which. It records DE_CFG's LFENCE_SERIALIZE the same way
/// (`Enumerated::lfence_set`): where it doesn't read back set, LFENCE isn't dispatch-serializing, a
/// gap (`Gaps::lfence`) for which `share` has hv refuse to start, or only warn, as for every known
/// one. Where `choose` picks Automatic IBRS, the CPU sets EFER's AIBRSE the same way, which VMRUN
/// keeps in the host's state, and records whether it reads back set (`Enumerated::auto_ibrs_set`):
/// where it doesn't, only IBRS in hv's IA32_SPEC_CTRL guards hv's indirect branches, and where
/// that's missing too, it's such a gap (`Gaps::branch_target`). Under a hypervisor, `choose` leaves
/// some of the bits to it, as Linux does, and hv names them in a warning too: those that it picks
/// for the same CPU without one. Where the record says to (`Enumerated::probes_sbpb`), the CPU also
/// records whether IA32_PRED_CMD takes SBPB, as Linux probes it, for `Enumerated::gaps`. Where
/// CPUID doesn't list IA32_SPEC_CTRL, as on some nested hosts, the CPU reads the register too, and
/// warns if the read works: hv then leaves it alone, and keeps every guest from it, as CPUID
/// implies. A CPU below v0's floor for AMD's CPUs, Zen 2 (`Enumerated::below_floor`), warns that it
/// runs no children. The CPU calls this after `enumerate`, before it comes online: an AP right
/// after it, and the bootstrap processor once it has started VMX and SVM, since it enumerates
/// earlier, for the root's backend (`backend::pick`).
pub fn settle(cpu: &PerCpu) {
    let index = cpu.index as usize;
    let e = enumerated(index);
    if e.below_floor() {
        warning!(
            "mitigations: CPU {index} is below v0's floor for AMD's CPUs, Zen 2: it runs the root \
             but no children"
        );
    }
    let m = e.choose();
    let bare = Enumerated {
        leaf1_ecx: e.leaf1_ecx & !HYPERVISOR,
        ..e
    }
    .choose();
    for (picks, msr, bit, name) in SETTINGS {
        if picks(&m) {
            let held = set(msr, bit);
            if (msr, bit) == (BP_CFG_MSR, BP_SPEC_REDUCE) {
                ENUMERATIONS[index]
                    .bp_spec_reduce_set
                    .store(held, Ordering::Relaxed);
                if !held && m.ibpb {
                    warning!(
                        "mitigations: CPU {index} couldn't set {name}, so it takes IBPB after \
                         every exit from a child against SRSO instead"
                    );
                } else if !held {
                    warning!(
                        "mitigations: CPU {index} couldn't set {name}, and it lacks IBPB, so \
                         nothing mitigates SRSO from a child there"
                    );
                }
            } else if (msr, bit) == (DE_CFG_MSR, LFENCE_SERIALIZE) {
                ENUMERATIONS[index]
                    .lfence_set
                    .store(held, Ordering::Relaxed);
                if !held {
                    warning!(
                        "mitigations: CPU {index} couldn't set {name}, so its LFENCE isn't \
                         dispatch-serializing, and hv's fences don't stop speculation past the \
                         trampoline's conditional steps"
                    );
                }
            } else if !held {
                warning!("mitigations: CPU {index} couldn't set {name}");
            }
        } else if picks(&bare) {
            warning!("mitigations: CPU {index} leaves {name} to the outer hypervisor");
        }
    }
    if m.auto_ibrs {
        let held = set(EFER_MSR, EFER_AIBRSE);
        ENUMERATIONS[index]
            .auto_ibrs_set
            .store(held, Ordering::Relaxed);
        if !held {
            warning!(
                "mitigations: CPU {index} couldn't set EFER's AIBRSE (Automatic IBRS), so only \
                 IBRS in hv's IA32_SPEC_CTRL guards hv's indirect branches there"
            );
        }
    }
    if e.probes_sbpb() {
        // SAFETY: hv runs on its IDT, whose #GP handler resumes at the accessor's fixup, and SBPB
        // only drops some of the branch predictions, as IBPB does.
        let sbpb = unsafe { msr::try_write(PRED_CMD_MSR, SBPB) };
        ENUMERATIONS[index].sbpb.store(sbpb, Ordering::Relaxed);
    }
    // SAFETY: hv runs on its IDT, whose #GP handler resumes at the accessor's fixup, and reading
    // IA32_SPEC_CTRL has no side effect.
    if !e.has_spec_ctrl() && unsafe { msr::try_read(SPEC_CTRL_MSR) }.is_some() {
        warning!(
            "mitigations: CPU {index}'s IA32_SPEC_CTRL works, but CPUID doesn't list it, so hv \
             leaves it alone and keeps guests from it"
        );
    }
}

/// Sets `bit` in MSR `msr` by read-modify-write, and returns whether it reads back set: false where
/// the CPU refuses the read or the write with #GP, which then changes nothing, or drops the bit.
/// `msr` is one of `SETTINGS`' MSRs, or EFER for its Automatic IBRS enable.
fn set(msr: u32, bit: u64) -> bool {
    // SAFETY: hv runs on its IDT, whose #GP handler resumes at the accessors' fixups. `SETTINGS`'
    // MSRs hold only how the CPU predicts, speculates, and computes, none of hv's running state;
    // EFER holds some, which the write keeps as read, while AIBRSE only narrows speculation in hv.
    // Reading them has no side effect.
    unsafe {
        match msr::try_read(msr) {
            Some(value) if value & bit != 0 => true,
            Some(value) => {
                msr::try_write(msr, value | bit)
                    && msr::try_read(msr).is_some_and(|value| value & bit != 0)
            }
            None => false,
        }
    }
}

/// Has hv-vp's verified `SpecCtrl::shared` choose hv's IA32_SPEC_CTRL from what the online CPUs
/// enumerated, which each CPU then takes (`apply`): a CPU that lacks the MSR where another has it
/// can't take it, nor can a CPU that comes online later with the MSR where none had it, and such a
/// CPU runs no guest. hv-vp's verified `SpecCtrl::refusal` then decides whether hv starts: where a
/// CPU is known to lack a fix that it needs against the vulnerabilities that affect it, with that
/// value, hv refuses to, and names what each such CPU lacks, unless `unsafe_settings` lets it start,
/// with a warning. Otherwise it warns, CPU by CPU, of what each lacks (`warn_gaps`), and runs
/// children there. The bootstrap processor runs this once the APs are online, every CPU that runs a
/// root vCPU among them, and before any CPU enters a guest.
pub fn share(unsafe_settings: UnsafeSettings) {
    let mut cpus = [Enumerated {
        vendor: [0; 3],
        leaf1_eax: 0,
        leaf1_ecx: 0,
        leaf7_edx: 0,
        leaf7_2_edx: 0,
        arch_capabilities: 0,
        leaf8000_0008_ebx: 0,
        leaf8000_0021_eax: 0,
        leaf8000_0021_ecx: 0,
        sbpb: false,
        bp_spec_reduce_set: false,
        auto_ibrs_set: false,
        lfence_set: false,
    }; MAX_CPUS];
    let online = || {
        percpu::cpus()
            .iter()
            .filter(|cpu| cpu.online.load(Ordering::Acquire))
    };
    let mut n = 0;
    for cpu in online() {
        cpus[n] = enumerated(cpu.index as usize);
        n += 1;
    }
    let allowed = SpecCtrl::shared(&cpus[..n]);
    match allowed.value() {
        Some(value) => info!("mitigations: hv's IA32_SPEC_CTRL is {value:#x}"),
        None => info!("mitigations: hv leaves IA32_SPEC_CTRL alone"),
    }
    let without_fixes = unsafe_settings.flags & UnsafeSettings::MISSING_MICROCODE != 0;
    if without_fixes {
        warning!(
            "hv.toml's unsafe_missing_microcode is set: hv starts even on a CPU that's known to \
             lack a fix against a speculation vulnerability, and a child may then read hv's memory \
             or another partition's (development only)"
        );
    }
    if allowed.refusal(&cpus[..n], without_fixes).is_some() {
        stop::fatal(|| {
            for cpu in online() {
                if let Some(gaps) = enumerated(cpu.index as usize).missing(allowed) {
                    let cpu = cpu.index;
                    error!("{}", Refused { cpu, gaps });
                }
            }
        });
    }
    for cpu in online() {
        warn_gaps(cpu.index as usize, allowed);
    }
    let bit = |set: bool, bit: u8| if set { bit } else { 0 };
    let bits = bit(allowed.msr, MSR)
        | bit(allowed.ibrs, IBRS)
        | bit(allowed.bhi_dis_s, BHI_DIS_S)
        | bit(without_fixes, WITHOUT_FIXES);
    BOOT.store(percpu::current().index, Ordering::Relaxed);
    SHARED.store(bits | PUBLISHED, Ordering::Release);
}

/// Warns, once for CPU `index`, of what it lacks against the vulnerabilities that affect it, with
/// `allowed` as hv's IA32_SPEC_CTRL, as hv-vp's verified `Enumerated::gaps` finds, and of the
/// residuals that Branch Type Confusion and SRSO leave where it runs children
/// (`Enumerated::btc_window`, `Enumerated::srso_window`): `share` warns for the CPUs online then,
/// and `apply` for one that came online later.
fn warn_gaps(index: usize, allowed: SpecCtrl) {
    if ENUMERATIONS[index].warned.swap(true, Ordering::Relaxed) {
        return;
    }
    let e = enumerated(index);
    let gaps = e.gaps(allowed);
    if gaps.any() {
        let runs = if e.below_floor() {
            "the root"
        } else {
            "children"
        };
        warning!(
            "mitigations: CPU {index} runs {runs} without {gaps}; current microcode, or a newer \
             CPU, may provide them"
        );
    }
    if e.btc_window() {
        warning!(
            "mitigations: CPU {index}: Branch Type Confusion: a child's branch training may still \
             steer hv's steps between the child's exit and the IBPB after it, though the CPU cuts \
             each such misprediction short at decode (AMD's early redirect); a CPU that enumerates \
             BTC_NO, or one of family 19h, has no such window"
        );
    }
    if e.srso_window() {
        warning!(
            "mitigations: CPU {index}: SRSO: under ERAPS, a child's branch training may still make \
             the CPU push a return address at the IBPB after the child's exit, which the gate's \
             model doesn't let that IBPB clear; the return-stack fill follows it, but ERAPS keeps \
             the fill from counting; BP_CFG's BpSpecReduce, where it reads back set, has no such \
             window"
        );
    }
}

/// Hands the mitigations of the CPU that runs this, whose data is `cpu`, to hv-vmx's entry and
/// exit, `vmx`, which loads hv's IA32_SPEC_CTRL, and has hv's NMI handler run with that value on
/// the CPU (`nmi::protect_spec_ctrl`). Returns false, applying nothing, if the CPU must run no guest
/// (`covered`). That's where it can't take the value (`SpecCtrl::covers`), since it lacks the MSR
/// and another CPU has it; or, where it came online only after the bootstrap processor shared the
/// value, since it lacks one of its controls, or has the MSR where hv leaves it alone. A CPU that
/// came online that late runs none either where hv would have refused to start on it
/// (`SpecCtrl::refusal`).
///
/// # Safety
///
/// `vmx` is the CPU's own VMX state, and the CPU calls this once, before its first guest entry and
/// after the bootstrap processor's `share`.
pub unsafe fn apply(cpu: &PerCpu, vmx: &mut Cpu) -> bool {
    let Some((e, chosen, spec_ctrl)) = taken(cpu) else {
        return false;
    };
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
    record(cpu, e, chosen, &m);
    true
}

/// Hands the mitigations of the CPU that runs this, whose data is `cpu`, to hv-svm's VMRUN
/// trampoline, through the CPU's processor for guest runs, `svm`, which loads hv's IA32_SPEC_CTRL,
/// and has hv's NMI handler run with that value on the CPU (`nmi::protect_spec_ctrl`), as `apply`
/// does for VMX: the division before a child's entry against DIV0 on Zen 1, VERW before a child's
/// entry where TSA affects the CPU, the RSB fill and IBPB after a child's exits, the latter against
/// Branch Type Confusion or SRSO, and hv's IA32_SPEC_CTRL, which the trampoline writes after every
/// exit of every guest. `settle` already set EFER.AIBRSE where `choose` picks Automatic IBRS.
/// Returns false, applying nothing, where the CPU must run no guest, as `apply` does.
///
/// # Safety
///
/// `svm` is the CPU's own processor, and the CPU calls this once, before the first guest entry
/// through `svm` and after the bootstrap processor's `share`. In test-child builds, the child
/// smoke test's runners enter guests on the bootstrap processor before that, with the same
/// mitigations (`svm_mitigations`).
pub unsafe fn apply_svm<H>(cpu: &PerCpu, svm: &mut hv_svm::processor::Runner<H>) -> bool {
    let Some((e, chosen, spec_ctrl)) = taken(cpu) else {
        return false;
    };
    let m = svm_of(&chosen, spec_ctrl);
    // SAFETY: the CPU supports what `m` turns on: IA32_SPEC_CTRL with the controls that the value
    // sets (`covers`), which takes every value that a guest gives it here, as for `apply`, and
    // IA32_PRED_CMD where `choose` takes IBPB after exits, which it does only where the CPU has
    // IBPB. hv's NMI entry restores the value that it finds, and nothing else in hv writes the MSR.
    unsafe { svm.set_mitigations(m) };
    record(cpu, e, chosen, &m);
    true
}

/// The mitigations that `apply_svm` hands the processor of the CPU that runs this, whose data is
/// `cpu`, for hv's child smoke test, whose runners run a child on the CPU before its processor
/// runs the root: None where `apply_svm` hands none, or where the CPU may not run children (hv-vp's
/// verified `Enumerated::runs_children`), as DispatchVp's glue checks. It records nothing, warns of
/// nothing, and leaves the NMI entry alone, which `apply_svm` still does once: from the runner's
/// `set_mitigations` on, a CPU that has the MSR runs hv's code with hv's IA32_SPEC_CTRL, since the
/// trampoline holds a guest's value only while GIF holds NMIs back, so the NMI entry, which leaves
/// the MSR alone until then, finds hv's. Stops hv if the bootstrap processor hasn't shared the
/// value yet.
#[cfg(feature = "test-child")]
pub fn svm_mitigations(cpu: &PerCpu) -> Option<hv_svm::cpu::Mitigations> {
    let (allowed, e) = covered(cpu.index as usize)?;
    let boot = enumerated(BOOT.load(Ordering::Relaxed) as usize);
    e.runs_children(boot)
        .then(|| svm_of(&e.choose(), allowed.value()))
}

/// hv-svm's mitigations for a CPU's choices `chosen` and hv's IA32_SPEC_CTRL `spec_ctrl`, with VERW
/// checking hv's GDT data selector.
fn svm_of(chosen: &Chosen, spec_ctrl: Option<u64>) -> hv_svm::cpu::Mitigations {
    hv_svm::cpu::Mitigations {
        spec_ctrl,
        clear_divider: chosen.clear_divider,
        verw: chosen.verw,
        fill_rsb: chosen.rsb_fill,
        ibpb: chosen.ibpb_on_exit,
        verw_selector: gdt::DATA_SELECTOR,
    }
}

/// What the CPU that runs this, whose data is `cpu`, takes before its first guest entry: its
/// record, its mitigations (`choose`), and hv's IA32_SPEC_CTRL, which its NMI handler then runs with
/// (`nmi::protect_spec_ctrl`), once it has warned of its gaps (`warn_gaps`). None where the CPU must
/// run no guest (`covered`). Stops hv if the bootstrap processor hasn't shared the value yet.
fn taken(cpu: &PerCpu) -> Option<(Enumerated, Chosen, Option<u64>)> {
    let index = cpu.index as usize;
    let (allowed, e) = covered(index)?;
    warn_gaps(index, allowed);
    let spec_ctrl = allowed.value();
    nmi::protect_spec_ctrl(cpu, spec_ctrl);
    Some((e, e.choose(), spec_ctrl))
}

/// The controls of hv's IA32_SPEC_CTRL, as the bootstrap processor shared them, and the record of
/// CPU `index`, where the CPU can take that value (`SpecCtrl::covers`), and None otherwise. None too
/// where hv would have refused to start on the CPU (`SpecCtrl::refusal`), had it been online when
/// the bootstrap processor decided. Stops hv if the bootstrap processor hasn't shared the value yet.
fn covered(index: usize) -> Option<(SpecCtrl, Enumerated)> {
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
    if (allowed.refusal(&[e], bits & WITHOUT_FIXES != 0)).is_some() {
        error!(
            "mitigations: CPU {index} came online once hv had started, and runs no guest, since it \
             lacks {}",
            e.gaps(allowed).known()
        );
        return None;
    }
    allowed.covers(e).then_some((allowed, e))
}

/// Records that the CPU that runs this, whose data is `cpu` and whose record is `e`, applied
/// `chosen`, as the backend's mitigations `m`: whether it has IBPB, and whether it may run children
/// (hv-vp's verified `Enumerated::runs_children`), and logs them, with why it may not.
fn record(cpu: &PerCpu, e: Enumerated, chosen: Chosen, m: &impl fmt::Debug) {
    let index = cpu.index as usize;
    let children = e.runs_children(enumerated(BOOT.load(Ordering::Relaxed) as usize));
    let record = &ENUMERATIONS[index];
    record.ibpb.store(chosen.ibpb, Ordering::Relaxed);
    record.children.store(children, Ordering::Relaxed);
    info!("mitigations: CPU {index}: {m:?}, IBPB {}", chosen.ibpb);
    if !children {
        let why = if e.below_floor() {
            "it's below v0's floor for AMD's CPUs"
        } else {
            "its controls of IA32_SPEC_CTRL, or the speculation facts that a child's CPUID offers, \
             differ from the bootstrap processor's"
        };
        info!("mitigations: CPU {index} runs no children: {why}");
    }
}

/// Whether the CPU that runs this may run children, as hv-vp's verified `Enumerated::runs_children`
/// decided when `apply` or `apply_svm` checked it: the CPU enumerates the bootstrap processor's
/// controls of IA32_SPEC_CTRL, so that a child's value, which its VP carries between CPUs, is one
/// that the MSR takes here too, and the other facts about speculation that a child's CPUID offers,
/// and it isn't below v0's floor for AMD's CPUs. False before the CPU applied its mitigations.
pub fn runs_children() -> bool {
    ENUMERATIONS[percpu::current().index as usize]
        .children
        .load(Ordering::Relaxed)
}

/// Whether hv switches IA32_SPEC_CTRL at every guest entry and exit: wherever the bootstrap
/// processor's `share` found the register on the CPUs (hv-vp's verified `SpecCtrl::shared`), since
/// every CPU that runs a guest takes that value (`apply`). The children's filter lets a child reach
/// the register natively only then (hv-vp's verified `ChildFilter`). False before `share`, so that
/// a filter built too early intercepts it.
pub fn switches_spec_ctrl() -> bool {
    let bits = SHARED.load(Ordering::Acquire);
    bits & PUBLISHED != 0 && bits & MSR != 0
}

/// The bits of IA32_SPEC_CTRL that CPU `index` lets a value set (hv-vp's verified
/// `Enumerated::spec_ctrl_bits`): a WRMSR that sets another raises #GP. They bound the root vCPU's
/// value in its SVM block on the CPU (`hv_svm::block::GuestBits`).
pub fn spec_ctrl_bits(index: usize) -> u64 {
    enumerated(index).spec_ctrl_bits()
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

/// Whether the CPU that runs this is AMD's or Hygon's, by the vendor that it enumerated (hv-vp's
/// verified `Enumerated::amd`): its hypercall instruction is then `VMMCALL`, and `VMCALL` on the
/// others.
pub fn amd() -> bool {
    enumerated(percpu::current().index as usize).amd()
}

/// Whether some CPU lacks the IBPB that `choose` takes (hv-vp's verified `Mitigations::ibpb`), so
/// that the children's CPUID hides leaf 7's IBRS_IBPB and 80000008H's IBPB, which announce
/// IA32_PRED_CMD, whose writes hv's MSR handling refuses there (`has_ibpb`): on AMD's CPUs, one
/// whose leaf 80000008H doesn't enumerate IBPB, as a nested hypervisor's CPUID may not. Only the
/// CPUs that enumerated count: every CPU enumerates before it comes online.
pub fn ibpb_missing() -> bool {
    (0..MAX_CPUS).any(|index| {
        ENUMERATIONS[index].known.load(Ordering::Acquire) && !enumerated(index).choose().ibpb
    })
}

/// Whether some CPU may fail to save the XMM registers in XSAVES, AMD's erratum 1386, by its model
/// (hv-vp's verified `Enumerated::xsaves_broken`), so that the children's CPUID hides XSAVES, as
/// Linux hides it from itself there. hv's switch uses XSAVEC and XRSTOR only. Only the CPUs that
/// enumerated count: every CPU enumerates before it comes online.
pub fn xsaves_broken() -> bool {
    (0..MAX_CPUS).any(|index| {
        ENUMERATIONS[index].known.load(Ordering::Acquire) && enumerated(index).xsaves_broken()
    })
}

/// Whether RDSEED may report success on some CPU for a number that isn't random, by its model
/// (hv-vp's verified `Enumerated::rdseed_broken`), so that the root's CPUID and the children's hide
/// RDSEED. On bare metal, Linux hides it there from its user space, through an MSR that hv gives
/// neither the root nor a child. Only the CPUs that enumerated count: every CPU enumerates before it
/// comes online.
pub fn rdseed_broken() -> bool {
    (0..MAX_CPUS).any(|index| {
        ENUMERATIONS[index].known.load(Ordering::Acquire) && enumerated(index).rdseed_broken()
    })
}
