// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VMX on the processor that runs this code (SDM Vol. 3C Chapters 26 and 27), through
//! hv-intrinsics' trusted wrappers: reading the processor's VMX capabilities, preparing it for
//! VMX operation, entering it, and the host state that its VMCSs return to.

use core::sync::atomic::AtomicU32;

use hv_hwspec::vmx::host::VmcsHost;
use hv_intrinsics::cpu::cpuid;
use hv_intrinsics::cr;
use hv_intrinsics::hardware::machine::{Core, Receipt};
#[cfg(verus_only)]
use hv_intrinsics::hardware::{CpuId, PAGE, Purpose, physical};
use hv_intrinsics::msr;
use hv_intrinsics::vmx::{self, VmFail};
use hv_virt::caps as virt;
use hv_virt::flush::Refreshed;
use hv_virt::held::Held;
use vstd::prelude::*;
use vstd::raw_ptr::PointsToRaw;

#[cfg(verus_only)]
use crate::caps::DEBUGCTL_FREEZES;
use crate::caps::{
    Caps, Controls, FREEZE_LBRS_ON_PMI, FREEZE_WHILE_SMM, Missing, Raw, discover, listed_freezes,
};
use crate::filter::Filter;
use crate::offer;
use crate::processor::refused::Refused;
use crate::run::{self, CpuRegFile, SoftSwitch};
#[cfg(verus_only)]
use crate::vmcs::spec::ept_pointer;
use crate::vmcs::{self, Choice, Vmcs};
use crate::vmxon::{Blocked, FeatureControl, control_registers, feature_control};

pub mod cached;
#[cfg(verus_keep_ghost)]
pub mod spec;

use cached::Cached;

verus! {

/// The architectural MSRs that hv reads or writes here (SDM Vol. 4).
const IA32_FEATURE_CONTROL: u32 = 0x3a;

const IA32_SPEC_CTRL: u32 = 0x48;

const IA32_ARCH_CAPABILITIES: u32 = 0x10a;

const IA32_SYSENTER_CS: u32 = 0x174;

const IA32_SYSENTER_ESP: u32 = 0x175;

const IA32_SYSENTER_EIP: u32 = 0x176;

const IA32_DEBUGCTL: u32 = 0x1d9;

const IA32_PAT: u32 = 0x277;

const IA32_PERF_CAPABILITIES: u32 = 0x345;

const IA32_TME_ACTIVATE: u32 = 0x982;

const IA32_EFER: u32 = 0xc000_0080;

const IA32_FS_BASE: u32 = 0xc000_0100;

const IA32_GS_BASE: u32 = 0xc000_0101;

/// Why a processor can't run guests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unusable {
    /// It lacks what hv needs from VMX.
    Missing(Missing),
    /// VMX operation can't start.
    Blocked(Blocked),
    /// VMXON failed.
    Vmxon(VmFail),
    /// INVEPT failed right after VMXON, so the processor left VMX operation again.
    Invept(VmFail),
    /// The processor's host state fails the VM-entry checks, so the processor left VMX operation
    /// again.
    Host,
}

/// Intel's software sequences that overwrite the branch history (Branch History Injection guidance,
/// ID 824191): the short one is enough on processors before Alder Lake, and the long one on every
/// processor that doesn't enumerate BHI_NO.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BhbClear {
    Short,
    Long,
}

impl BhbClear {
    /// The sequence's outer and inner loop counts, as Intel's guidance gives them.
    pub open spec fn spec_loops(self) -> (u32, u32) {
        match self {
            BhbClear::Short => (5, 5),
            BhbClear::Long => (12, 7),
        }
    }

    /// The sequence's outer and inner loop counts, as `spec_loops` says, both positive: hv's NMI
    /// entry reads 0 as no clear, and each inner run ends after its count.
    #[verifier::when_used_as_spec(spec_loops)]
    pub fn loops(self) -> (r: (u32, u32))
        ensures
            r == self.loops(),
            r.0 > 0,
            r.1 > 0,
    {
        match self {
            BhbClear::Short => (5, 5),
            BhbClear::Long => (12, 7),
        }
    }
}

/// The mitigations of speculative-execution attacks around this processor's guest runs, which
/// hv's policy chose for it (`Cpu::set_mitigations`). The ones for children apply only to child
/// blocks (`Placement::child`): hv trusts the root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mitigations {
    /// hv's IA32_SPEC_CTRL, which the processor holds whenever hv runs: every entry loads the
    /// guest's value instead, unless it's the same, and every exit saves the guest's and loads
    /// hv's again. `None` where the processor has no IA32_SPEC_CTRL.
    pub spec_ctrl: Option<u64>,
    /// Before a child's entry, write back and invalidate the L1 data cache (IA32_FLUSH_CMD).
    pub flush_l1d: bool,
    /// Last before a child's entry, overwrite the processor's buffers (VERW).
    pub verw: bool,
    /// After a child's exit, fill the return stack buffer with entries that lead to speculation
    /// barriers.
    pub fill_rsb: bool,
    /// After a child's exit, overwrite the branch history with this sequence.
    pub clear_bhb: Option<BhbClear>,
}

/// The selectors and bases of the processor's current GDT, IDT, and TSS, which VM exits load
/// (§30.5.2). hv's descriptor-table code knows them.
pub struct HostTables {
    pub cs: u16,
    pub ss: u16,
    pub ds: u16,
    pub es: u16,
    pub fs: u16,
    pub gs: u16,
    pub tr: u16,
    pub tr_base: u64,
    pub gdtr_base: u64,
    pub idtr_base: u64,
}

/// The value of MSR `msr` if `exists`, and 0 otherwise.
///
/// # Safety
///
/// If `exists`, the MSR exists and reads without side effects.
unsafe fn read_msr_if(exists: bool, msr: u32) -> u64 {
    if exists {
        // SAFETY: the caller guarantees that the MSR exists and that reading it is harmless.
        unsafe { msr::read(msr) }
    } else {
        0
    }
}

/// Reads what capability discovery needs on this processor, each MSR only where CPUID or another
/// capability MSR enumerates it. It writes nothing, so it leaves out what only a try tells
/// (`Raw::debugctl_freezes`).
pub fn read_raw() -> Raw {
    let max_leaf = cpuid(0, 0).eax;
    let max_extended = cpuid(0x8000_0000, 0).eax;
    let cpuid_1_ecx = cpuid(1, 0).ecx;
    let (leaf7_eax, cpuid_7_ebx, leaf7_ecx, cpuid_7_edx) = if max_leaf >= 7 {
        let leaf = cpuid(7, 0);
        (leaf.eax, leaf.ebx, leaf.ecx, leaf.edx)
    } else {
        (0, 0, 0, 0)
    };
    let cpuid_7_1_eax = if max_leaf >= 7 && leaf7_eax >= 1 {
        cpuid(7, 1).eax
    } else {
        0
    };
    let cpuid_80000001_edx = if max_extended >= 0x8000_0001 {
        cpuid(0x8000_0001, 0).edx
    } else {
        0
    };
    let cpuid_80000008_eax = if max_extended >= 0x8000_0008 {
        cpuid(0x8000_0008, 0).eax
    } else {
        0
    };
    let vmx = cpuid_1_ecx & 0x20 != 0;
    // SAFETY: capability MSRs read without side effects, and each one is read only where it's
    // enumerated: IA32_TME_ACTIVATE by CPUID.(EAX=07H,ECX=0):ECX[13]; IA32_ARCH_CAPABILITIES by
    // CPUID.(EAX=07H,ECX=0):EDX[29]; MSRs 480H to 48AH by CPUID.01H:ECX[5] (A.1); the TRUE MSRs by
    // IA32_VMX_BASIC[55] (A.2); IA32_VMX_PROCBASED_CTLS2 by bit 63 of IA32_VMX_PROCBASED_CTLS
    // (A.3.3); and IA32_VMX_EPT_VPID_CAP by bit 33 or 37 of that (A.10).
    unsafe {
        let basic = read_msr_if(vmx, 0x480);
        let controls = Controls {
            pinbased: read_msr_if(vmx, 0x481),
            procbased: read_msr_if(vmx, 0x482),
            exit: read_msr_if(vmx, 0x483),
            entry: read_msr_if(vmx, 0x484),
        };
        let has_true = basic & (1 << 55) != 0;
        let true_controls = Controls {
            pinbased: read_msr_if(has_true, 0x48d),
            procbased: read_msr_if(has_true, 0x48e),
            exit: read_msr_if(has_true, 0x48f),
            entry: read_msr_if(has_true, 0x490),
        };
        let procbased2 = read_msr_if(controls.procbased & (1 << 63) != 0, 0x48b);
        Raw {
            cpuid_1_ecx,
            cpuid_7_ebx,
            cpuid_7_edx,
            cpuid_7_1_eax,
            cpuid_80000001_edx,
            cpuid_80000008_eax,
            tme_activate: read_msr_if(leaf7_ecx & 0x2000 != 0, IA32_TME_ACTIVATE),
            arch_capabilities: read_msr_if(cpuid_7_edx & 0x2000_0000 != 0, IA32_ARCH_CAPABILITIES),
            basic,
            controls,
            true_controls,
            procbased2,
            ept_vpid_cap: read_msr_if(procbased2 & 0x22_0000_0000 != 0, 0x48c),
            misc: read_msr_if(vmx, 0x485),
            cr0_fixed0: read_msr_if(vmx, 0x486),
            cr0_fixed1: read_msr_if(vmx, 0x487),
            cr4_fixed0: read_msr_if(vmx, 0x488),
            cr4_fixed1: read_msr_if(vmx, 0x489),
            debugctl_freezes: 0,
        }
    }
}

/// `bit`, one IA32_DEBUGCTL bit or none, of `caps::DEBUGCTL_FREEZES`, if this processor takes a
/// write of it alone and then reads it back, and 0 otherwise. The register holds 0 afterwards, as
/// after every VM exit (§30.5.1).
///
/// # Safety
///
/// The processor runs on hv's IDT, whose #GP handler resumes at the fixups (`msr::try_write`).
unsafe fn try_debugctl(bit: u64) -> u64
    requires
        bit & !DEBUGCTL_FREEZES == 0,
{
    proof {
        assert(0u64 & !0x4800u64 == 0) by (bit_vector);
    }
    // SAFETY: as the caller guarantees, a #GP resumes at the fixups, and the freezes only stop
    // branch records and performance counters, neither of which hv runs on. 0 turns off every
    // facility that the register controls. Reading it has no side effect.
    let (taken, held) = unsafe {
        let taken = msr::try_write(IA32_DEBUGCTL, bit);
        let held = msr::try_read(IA32_DEBUGCTL);
        let _ = msr::try_write(IA32_DEBUGCTL, 0);
        (taken, held)
    };
    match held {
        Some(value) if taken && value == bit => bit,
        _ => 0,
    }
}

/// The freezes of IA32_DEBUGCTL that this processor takes (`caps::DEBUGCTL_FREEZES`), of those that
/// it says it has (`caps::listed_freezes`), whose CPUID.01H:ECX is `cpuid_1_ecx`.
///
/// # Safety
///
/// The processor runs on hv's IDT, whose #GP handler resumes at the fixups (`msr::try_write`).
unsafe fn try_freezes(cpuid_1_ecx: u32) -> u64 {
    let leaf_a_eax = if cpuid(0, 0).eax >= 0xa {
        cpuid(0xa, 0).eax
    } else {
        0
    };
    // CPUID.01H:ECX[15] enumerates IA32_PERF_CAPABILITIES, which a hypervisor may refuse even so.
    let capabilities = if cpuid_1_ecx & 0x8000 != 0 {
        // SAFETY: as the caller guarantees, a #GP resumes at the fixups, and the MSR reads without
        // side effects.
        let read = unsafe { msr::try_read(IA32_PERF_CAPABILITIES) };
        read.unwrap_or(0)
    } else {
        0
    };
    let listed = listed_freezes(leaf_a_eax, capabilities);
    proof {
        assert((listed & 0x800u64) & !0x4800u64 == 0) by (bit_vector);
        assert((listed & 0x4000u64) & !0x4800u64 == 0) by (bit_vector);
    }
    // SAFETY: as the caller guarantees.
    unsafe { try_debugctl(listed & FREEZE_LBRS_ON_PMI) | try_debugctl(listed & FREEZE_WHILE_SMM) }
}

/// Discovers this processor's VMX capabilities, trying the freezes of IA32_DEBUGCTL that it says it
/// has, and readies it for VMXON (`vmxon`): locks IA32_FEATURE_CONTROL with VMX enabled outside SMX
/// if firmware left it unlocked, and sets CR0.NE and CR4.VMXE.
///
/// # Safety
///
/// The processor runs on hv's IDT, whose #GP handler resumes at the fixups (`msr::try_write`).
pub unsafe fn prepare() -> Result<Caps, Unusable> {
    let raw = read_raw();
    // SAFETY: as the caller guarantees.
    let debugctl_freezes = unsafe { try_freezes(raw.cpuid_1_ecx) };
    let caps = match discover(&Raw { debugctl_freezes, ..raw }) {
        Ok(caps) => caps,
        Err(missing) => return Err(Unusable::Missing(missing)),
    };
    // SAFETY: VMX enumerates IA32_FEATURE_CONTROL, which reads without side effects.
    let value = unsafe { msr::read(IA32_FEATURE_CONTROL) };
    match feature_control(value) {
        Ok(FeatureControl::Ready) => {},
        Ok(FeatureControl::Lock(locked)) => {
            // SAFETY: the MSR is unlocked, so it takes the write, which only enables VMX outside
            // SMX and locks the MSR; it holds none of hv's running state.
            unsafe { msr::write(IA32_FEATURE_CONTROL, locked) };
        },
        Err(blocked) => return Err(Unusable::Blocked(blocked)),
    }
    match control_registers(&caps, cr::read_cr0(), cr::read_cr4()) {
        Ok((cr0, cr4)) => {
            // SAFETY: CPUID reports VMX, so the processor supports CR4.VMXE, and the new values
            // only add CR0.NE (native x87 error reporting) and CR4.VMXE, which change none of hv's
            // running state.
            unsafe {
                cr::write_cr0(cr0);
                cr::write_cr4(cr4);
            }
            Ok(caps)
        },
        Err(blocked) => Err(Unusable::Blocked(blocked)),
    }
}

/// Enters VMX root operation on the processor whose hold on the hardware is `core`, with the VMXON
/// region at physical address `region`, which the hardware owns for one, as `receipt` says.
///
/// # Safety
///
/// `prepare` succeeded on this processor, with capabilities `caps`, and `region` is a 4-KByte
/// frame that starts with `caps.revision()`, which nothing else uses until VMXOFF.
pub unsafe fn enable(core: &mut Core, region: u64, Tracked(receipt): Tracked<&Receipt>) -> (r:
    Result<(), Unusable>)
    requires
        receipt.base() == region,
        receipt.region().purpose == Purpose::Vmxon,
        receipt.region().size >= PAGE,
    ensures
        final(core).cpu() == old(core).cpu(),
        final(core).written() == old(core).written(),
{
    // SAFETY: the caller guarantees that VMX operation can start and that the region is hv's.
    match unsafe { core.vmxon(region, Tracked(receipt)) } {
        Ok(()) => Ok(()),
        Err(failed) => Err(Unusable::Vmxon(failed)),
    }
}

/// The machine's name for hv's CPU with index `index` (`hv_intrinsics::hardware::CpuId`): the
/// processor whose hold on the hardware (`Core`) that CPU's data keeps.
pub uninterp spec fn machine_cpu(index: u32) -> CpuId;

/// The machine's name for the processor on which hv's record says that a VMCS is active, `cpu`, by
/// hv's index of the CPU, if any (`machine_cpu`).
pub open spec fn machine_active(cpu: Option<u32>) -> Option<CpuId> {
    match cpu {
        Some(index) => Some(machine_cpu(index)),
        None => None,
    }
}

/// A processor's hold on the hardware (`Core`), through which it executes its VMX instructions,
/// with hv's index of the processor.
pub struct Hold {
    pub(crate) core: Core,
    pub(crate) index: u32,
}

impl Hold {
    /// The hold is that of the CPU with its index.
    #[verifier::type_invariant]
    pub open(crate) spec fn inv(&self) -> bool {
        self.core.cpu() == machine_cpu(self.index)
    }

    /// hv's index of the processor.
    pub open(crate) spec fn spec_index(&self) -> u32 {
        self.index
    }

    /// The fields that the processor wrote to its current VMCS, which it still holds
    /// (`Core::written`).
    pub open(crate) spec fn spec_written(&self) -> Map<u32, u64> {
        self.core.written()
    }
}

/// A 4-KByte region in hv's memory that starts with the VMCS revision identifier: a VMXON region
/// or a VMCS region (§27.2, §27.11.5).
#[repr(C, align(4096))]
pub struct Region(pub [u32; 1024]);

/// Stops this processor for good: hv found it in a state that its contracts rule out, such as a
/// VMX instruction that failed although its operands are sound.
#[verifier::exec_allows_no_decreases_clause]
pub(crate) fn stall()
    ensures
        false,
{
    loop {
        hv_intrinsics::cpu::halt();
    }
}

/// A processor in VMX root operation (`enter`), with the host state that its VMCSs return to. It's
/// hv-virt's `Processor` for VMX (`processor`).
pub struct Cpu {
    pub(crate) caps: Caps,
    pub(crate) vmxon: u64,
    /// The processor's hold on the hardware, through which it executes its VMX instructions, and
    /// hv's index of the processor.
    pub(crate) hold: Hold,
    /// The receipt for the VMXON region, which the hardware owns while the processor is in VMX
    /// operation.
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    pub(crate) receipt: Tracked<Receipt>,
    pub(crate) host: VmcsHost,
    pub(crate) host_sysenter_cs: u32,
    /// The capabilities that every CPU shares (`offer::meet`), which hv-virt's generic code sees:
    /// this processor's own until hv narrows them (`share`).
    pub(crate) shared: virt::Caps,
    /// The physical address of the current VMCS.
    pub(crate) current: Option<u64>,
    /// The EPT roots and the VPIDs under which the processor may cache translations
    /// (`Processor::cached`, `Processor::linear`).
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    pub(crate) cached: Tracked<Cached>,
    /// The processor's gate (`set_gate`), if it has one.
    pub(crate) gate: Option<&'static AtomicU32>,
    /// The mitigations around the processor's guest runs (`set_mitigations`).
    pub(crate) mitigations: Mitigations,
    /// WRMSR's record of `set_mitigations`' last write of IA32_SPEC_CTRL here, which gave the MSR
    /// the value that `mitigations` has for it, if there's one.
    // Only ghost code reads it, and plain builds erase ghost code.
    #[allow(dead_code)]
    pub(crate) written: Tracked<Option<msr::Written>>,
    /// Whose CR2, DR0 to DR3, and DR6 the processor holds (`run::run`).
    pub(crate) soft: SoftSwitch<CpuRegFile>,
    /// The exit with which the processor's last entry ended unsupported, if an exit reached it
    /// (`refused`).
    pub(crate) refused: Option<Refused>,
}

impl Cpu {
    /// Every `Cpu` keeps `processor::spec::cpu_ok`: hv's requirements, capabilities for hv-virt
    /// within its own offer (`share`), and host state that passes the VM-entry checks (`enter`,
    /// `rehost`). And hv wrote the IA32_SPEC_CTRL that its mitigations have, if any, to the MSR
    /// (`set_mitigations`).
    #[verifier::type_invariant]
    pub open(crate) spec fn inv(&self) -> bool {
        &&& crate::processor::spec::cpu_ok(
            self.caps@,
            self.caps.spec_keyid_bits(),
            self.caps.spec_hypervisor(),
            self.shared,
            self.host,
        )
        &&& spec::wrote(self.written@, self.mitigations.spec_ctrl)
    }

    /// WRMSR's record of `set_mitigations`' last write of IA32_SPEC_CTRL on the processor, in
    /// specifications.
    pub open(crate) spec fn spec_written(&self) -> Option<msr::Written> {
        self.written@
    }

    /// The mitigations around the processor's guest runs, in specifications.
    pub open(crate) spec fn spec_mitigations(&self) -> Mitigations {
        self.mitigations
    }

    /// The guests' runs on the processor so far, in specifications.
    pub open(crate) spec fn spec_runs(&self) -> Seq<crate::run::Run> {
        self.soft.runs()
    }

    /// The host state that the processor's VMCSs return to, in specifications.
    pub open(crate) spec fn spec_host(&self) -> VmcsHost {
        self.host
    }

    /// The processor's VMX capabilities.
    pub fn caps(&self) -> &Caps {
        &self.caps
    }

    /// The physical address of the processor's VMXON region.
    pub fn vmxon(&self) -> u64 {
        self.vmxon
    }

    /// hv's index of the processor.
    pub fn index(&self) -> u32 {
        self.hold.index
    }

    /// What the processor kept of the exit with which its last entry (`Processor::enter`) ended
    /// unsupported: `None` if that entry ended otherwise, or if no exit reached the processor,
    /// since the shadow failed the entry checks. hv logs the root's as it stops.
    pub fn refused(&self) -> Option<Refused> {
        self.refused
    }

    /// The host state that the processor's VMCSs return to, and its IA32_SYSENTER_CS.
    pub fn host(&self) -> (VmcsHost, u32) {
        (copy_host(&self.host), self.host_sysenter_cs)
    }

    /// Takes the processor's host state again (`host_state`), with `tables`: hv calls this when
    /// it changes CR3 or its descriptor tables. A host state that fails the VM-entry checks would
    /// have every exit return into it, so the processor stops there instead.
    pub fn rehost(&mut self, tables: &HostTables)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            crate::processor::spec::soft_held(*old(self), *final(self)),
    {
        proof {
            use_type_invariant(&*self);
        }
        let host = host_state(tables);
        if !host_ok(&self.caps, &host) {
            stall();
        }
        self.host = host;
        self.host_sysenter_cs = host_sysenter_cs();
    }

    /// Narrows the capabilities that hv-virt sees to `shared`, the ones that every CPU shares
    /// (`offer::meet`), and the IA32_DEBUGCTL bits that a guest may run with to those in
    /// `debugctl`, the ones that every CPU takes (`Caps::narrow_debugctl`), before any guest runs
    /// here. They meet the processor's own, which leaves the ones that every CPU shares as they
    /// are. With the narrowed bits, CPUs that `Caps::same_entry_caps` finds alike have the same
    /// entry capabilities (`caps::proofs::lemma_narrowed`), as hv-virt requires of them.
    pub fn share(&mut self, shared: virt::Caps, debugctl: u64)
        ensures
            final(self).spec_entry_caps() == crate::caps::spec::narrowed(
                old(self).spec_entry_caps(),
                debugctl,
            ),
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            crate::processor::spec::soft_held(*old(self), *final(self)),
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(&self.caps);
        }
        let own = self.caps.offer();
        let met = offer::meet(&shared, &own);
        proof {
            assert forall|x: virt::Intercepts| #[trigger] met.allows(x) implies own.allows(x) by {
                offer::proofs::lemma_meet_allows(shared, own, x);
            }
        }
        self.shared = met;
        proof {
            crate::processor::proofs::lemma_narrowed_cpu(
                self.caps@,
                self.caps.spec_keyid_bits(),
                self.caps.spec_hypervisor(),
                self.shared,
                self.host,
                debugctl,
            );
        }
        self.caps.narrow_debugctl(debugctl);
    }

    /// Makes `gate` the processor's gate: from then on, `Processor`'s entries enter a guest only
    /// while it holds 0 (`vmx::vmlaunch`). hv's work for the processor that must come before the
    /// next entry sets it, and the entry's restartable window checks it last, so that hv takes
    /// that work first.
    pub fn set_gate(&mut self, gate: &'static AtomicU32)
        ensures
            final(self).spec_mitigations() == old(self).spec_mitigations(),
            crate::processor::spec::soft_held(*old(self), *final(self)),
    {
        proof {
            use_type_invariant(&*self);
        }
        self.gate = Some(gate);
    }

    /// The mitigations around the processor's guest runs.
    pub fn mitigations(&self) -> (m: Mitigations)
        ensures
            m == self.spec_mitigations(),
    {
        self.mitigations
    }

    /// Makes `m` the mitigations around the processor's guest runs, and loads hv's IA32_SPEC_CTRL,
    /// if `m` has one, which the processor then holds whenever hv runs.
    ///
    /// # Safety
    ///
    /// The processor supports what `m` turns on: IA32_SPEC_CTRL, which accepts `m.spec_ctrl` and
    /// every value that a guest can give it, and IA32_FLUSH_CMD for `m.flush_l1d`. Nothing else in
    /// hv changes IA32_SPEC_CTRL while `m.spec_ctrl` holds, or it restores the value it found,
    /// such as an NMI handler that runs with hv's value. While `m.spec_ctrl` holds, an NMI that
    /// arrives between an entry's write of the guest's IA32_SPEC_CTRL and the VM entry, or between
    /// the VM exit and the write of hv's back, finds the guest's value. So hv's NMI handler loads
    /// hv's before it runs anything else (smp-bringup's `nmi::protect_spec_ctrl`, #668), or no NMI
    /// arrives while this processor runs guests.
    pub unsafe fn set_mitigations(&mut self, m: Mitigations)
        ensures
            final(self).spec_mitigations() == m,
            spec::wrote(final(self).spec_written(), m.spec_ctrl),
            final(self).spec_host() == old(self).spec_host(),
            crate::processor::spec::soft_held(*old(self), *final(self)),
    {
        proof {
            use_type_invariant(&*self);
        }
        if let Some(value) = m.spec_ctrl {
            // SAFETY: the caller guarantees that the MSR exists and accepts the value, which hv
            // runs with.
            let Tracked(w) = unsafe { msr::write(IA32_SPEC_CTRL, value) };
            // The old value goes before its record does.
            self.mitigations.spec_ctrl = None;
            self.written = Tracked(Some(w));
        }
        self.mitigations = m;
    }

    /// What the trampoline does around a run of a guest on this processor, beside switching its
    /// general-purpose registers (`vmx::Switch`): `child` tells whether the guest is a child's, and
    /// `spec_ctrl` is the guest's IA32_SPEC_CTRL. VERW checks hv's data segment, a writable one, for
    /// speed. A run with it needs only that the processor supports what `set_mitigations` turned
    /// on.
    pub fn switch(&self, child: bool, spec_ctrl: u64) -> (s: vmx::Switch)
        ensures
            s == spec::switch(self.spec_mitigations(), self.spec_host().ds, child, spec_ctrl),
            s.spec_ctrl ==> spec::wrote(self.spec_written(), Some(s.host_spec_ctrl)),
    {
        proof {
            use_type_invariant(self);
        }
        let m = self.mitigations;
        let (bhb_outer, bhb_inner) = match m.clear_bhb {
            Some(clear) => clear.loops(),
            None => (0, 0),
        };
        let (host_spec_ctrl, switch_spec_ctrl) = match m.spec_ctrl {
            Some(value) => (value, true),
            None => (0, false),
        };
        vmx::Switch {
            guest_spec_ctrl: spec_ctrl,
            host_spec_ctrl,
            bhb_outer,
            bhb_inner,
            verw_selector: self.host.ds,
            spec_ctrl: switch_spec_ctrl,
            flush_l1d: child && m.flush_l1d,
            verw: child && m.verw,
            fill_rsb: child && m.fill_rsb,
            clear_bhb: child && bhb_outer != 0,
        }
    }

    /// Runs the root's guest of `vmcs`, a VMCS shadow of the caller's, whose VMCS this processor
    /// made current (`vmptrld`), until its next exit, without a gate (`run::run`, with the
    /// processor's capabilities and its hold on the hardware): vmx-smoke's runs from a shadow.
    /// Its controls make the guest's NMIs exit and name `filter`'s bitmaps.
    ///
    /// # Safety
    ///
    /// As for `run::run`, of a guest that isn't a child's: `vmcs`'s EPT is none of hv's children's.
    pub unsafe fn run_shadow(
        &mut self,
        vmcs: &mut Vmcs,
        filter: &Filter,
        switch: &mut vmx::Switch,
        soft: &mut SoftSwitch<CpuRegFile>,
        Tracked(check): Tracked<Refreshed<'_>>,
        held: &mut Tracked<Held>,
    ) -> (r: Result<run::Exit, run::NotRun>)
        requires
            old(vmcs).checked.controls.eptp == ept_pointer(check.root()),
            old(vmcs).checked.controls.nmi_exiting(),
            filter.named_by(old(vmcs).checked.controls),
    {
        proof {
            reveal(run::spec::interrupts_exit);
        }
        // SAFETY: as the caller guarantees.
        unsafe {
            run::run(
                &self.caps,
                &mut self.hold,
                vmcs,
                filter,
                None,
                switch,
                soft,
                false,
                Tracked(check),
                held,
            )
        }
    }

    /// The VM-instruction error number of the processor's current VMCS, after a VMfailValid
    /// (`run::instruction_error`).
    pub fn instruction_error(&self) -> Result<u64, VmFail> {
        run::instruction_error(&self.hold.core)
    }
}

/// A copy of host state `h`.
pub fn copy_host(h: &VmcsHost) -> (r: VmcsHost)
    ensures
        r == *h,
{
    VmcsHost {
        cr0: h.cr0,
        cr3: h.cr3,
        cr4: h.cr4,
        rip: h.rip,
        cs: h.cs,
        ss: h.ss,
        ds: h.ds,
        es: h.es,
        fs: h.fs,
        gs: h.gs,
        tr: h.tr,
        fs_base: h.fs_base,
        gs_base: h.gs_base,
        tr_base: h.tr_base,
        gdtr_base: h.gdtr_base,
        idtr_base: h.idtr_base,
        sysenter_esp: h.sysenter_esp,
        sysenter_eip: h.sysenter_eip,
        pat: h.pat,
        efer: h.efer,
    }
}

/// Enters VMX root operation on this processor, hv's CPU `index`, whose hold on the hardware is
/// `core`: readies it (`prepare`), stamps `region`, whose physical address is `pa`, with the VMCS
/// revision identifier, gives it to the hardware with `perm`, executes VMXON with it, and then
/// drops every translation that the processor caches from EPT. It takes the processor's host state
/// with its tables, `tables`. A processor that hv can't use stays outside VMX operation, and the
/// error says why, with the hold back. A usable one has no current VMCS, and no EPT root under which
/// it may cache translations.
///
/// # Safety
///
/// hv runs on this processor at CPL 0 in 64-bit mode, outside VMX operation, with the descriptor
/// tables in `tables` loaded, an IDT whose #GP handler resumes at the fixups (`msr::try_write`)
/// among them, and its GS base at its per-CPU data, and `pa` is the physical address of `region`,
/// which nothing else uses while the processor is in VMX operation. hv uses the `Cpu` on this
/// processor alone, and once it enters a guest with it, nothing else of hv's enters one there, or
/// writes CR2, DR0 to DR3, or DR6 there.
pub unsafe fn enter(
    region: &mut Region,
    pa: u64,
    index: u32,
    tables: &HostTables,
    core: Core,
    Tracked(perm): Tracked<PointsToRaw>,
) -> (r: Result<Cpu, (Unusable, Core)>)
    requires
        core.cpu() == machine_cpu(index),
        perm.is_range(pa as int, PAGE as int),
        perm.provenance() == physical(),
    ensures
        r is Ok ==> r->Ok_0.spec_current() is None && r->Ok_0.spec_cached() == Set::<u64>::empty()
            && r->Ok_0.spec_linear() == Set::<u64>::empty(),
        r matches Err((_, back)) ==> back.cpu() == core.cpu(),
{
    let mut core = core;
    // SAFETY: as the caller guarantees.
    let caps = match unsafe { prepare() } {
        Ok(caps) => caps,
        Err(why) => return Err((why, core)),
    };
    region.0[0] = caps.revision();
    let Tracked(receipt) = core.handle().give(
        Tracked(perm),
        Ghost(pa),
        Ghost(Purpose::Vmxon),
        Ghost(PAGE as nat),
    );
    // SAFETY: `prepare` succeeded, the region starts with the revision identifier, and the caller
    // guarantees that it's hv's.
    if let Err(why) = unsafe { enable(&mut core, pa, Tracked(&receipt)) } {
        return Err((why, core));
    }
    // VMXON keeps what the processor cached from EPT paging structures in an earlier spell of VMX
    // operation, which the SDM's guidelines for INVEPT say to drop right after VMXON.

    let cached = match cached::drop_all(&core) {
        Ok(cached) => cached,
        Err(failed) => {
            // SAFETY: the processor is in VMX root operation, and no VMCS is current yet.
            let _ = unsafe { core.vmxoff() };
            return Err((Unusable::Invept(failed), core));
        },
    };
    let shared = caps.offer();
    let host = host_state(tables);
    if !host_ok(&caps, &host) {
        // SAFETY: the processor is in VMX root operation, and no VMCS is current yet.
        let _ = unsafe { core.vmxoff() };
        return Err((Unusable::Host, core));
    }
    proof {
        use_type_invariant(&caps);
    }
    Ok(
        Cpu {
            caps,
            vmxon: pa,
            hold: Hold { core, index },
            receipt: Tracked(receipt),
            host,
            host_sysenter_cs: host_sysenter_cs(),
            shared,
            current: None,
            cached,
            gate: None,
            mitigations: Mitigations {
                spec_ctrl: None,
                flush_l1d: false,
                verw: false,
                fill_rsb: false,
                clear_bhb: None,
            },
            written: Tracked(None),
            // SAFETY: as the caller guarantees of the `Cpu`, which holds this one.
            soft: SoftSwitch::new(unsafe { CpuRegFile::new() }),
            refused: None,
        },
    )
}

/// Whether host state `h` passes the VM-entry checks on a processor with capabilities `caps`
/// with the controls that hv's entries use there, whatever the block (`processor::spec::host_ok`):
/// the host checks read only the exit controls, which hv's entries take from the processor and
/// hv alone (`vmcs::adopt`).
fn host_ok(caps: &Caps, h: &VmcsHost) -> (ok: bool)
    ensures
        ok == crate::processor::spec::host_ok(caps@, *h),
{
    let choice = Choice {
        external_interrupts: false,
        idle_exits: false,
        ia32e: false,
        root_vp: false,
        eptp: 0,
        vpid: 0,
        io_bitmap_a: 0,
        io_bitmap_b: 0,
        msr_bitmap: 0,
    };
    let c = vmcs::adopt(caps, &vmcs::controls(caps, &choice), 0, 0, false);
    crate::checks::host::host_state_ok(caps, &c, h)
}

/// This processor's host state for a VMCS: its control registers, the tables in `tables`, the MSRs
/// that VM exits load, and `exit_rip()` as the host RIP (§27.5).
pub fn host_state(tables: &HostTables) -> VmcsHost {
    // SAFETY: these architectural MSRs exist on every processor with VMX and read without side
    // effects.
    unsafe {
        VmcsHost {
            cr0: cr::read_cr0(),
            cr3: cr::read_cr3(),
            cr4: cr::read_cr4(),
            rip: vmx::exit_rip(),
            cs: tables.cs,
            ss: tables.ss,
            ds: tables.ds,
            es: tables.es,
            fs: tables.fs,
            gs: tables.gs,
            tr: tables.tr,
            fs_base: msr::read(IA32_FS_BASE),
            gs_base: msr::read(IA32_GS_BASE),
            tr_base: tables.tr_base,
            gdtr_base: tables.gdtr_base,
            idtr_base: tables.idtr_base,
            sysenter_esp: msr::read(IA32_SYSENTER_ESP),
            sysenter_eip: msr::read(IA32_SYSENTER_EIP),
            pat: msr::read(IA32_PAT),
            efer: msr::read(IA32_EFER),
        }
    }
}

/// This processor's IA32_SYSENTER_CS, which VM exits load from the host state (§30.5.1).
pub fn host_sysenter_cs() -> u32 {
    // SAFETY: IA32_SYSENTER_CS exists on every processor with VMX and reads without side effects.
    unsafe { msr::read(IA32_SYSENTER_CS) as u32 }
}

} // verus!
