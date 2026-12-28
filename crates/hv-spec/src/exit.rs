// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! VM exits (§4.6, and the root's intercepts of §4.3) and event injection.
use vstd::prelude::*;

#[cfg(verus_only)]
use hv_abi_verus::policy::{MSR_GUEST_OS_ID, hypercall_msr};
#[cfg(verus_only)]
use hv_abi_verus::register::register_name;
#[cfg(verus_only)]
use hv_hwspec::insn::Mode;
use hv_hwspec::insn::mov::Mov;
#[cfg(verus_only)]
use hv_hwspec::insn::mov::{encodes, store_value};
use hv_hwspec::lapic::access::{Apic, Effect};
#[cfg(verus_only)]
use hv_hwspec::lapic::access::{read_allows, reserved_access_allows, write_allows};
#[cfg(verus_only)]
use hv_hwspec::lapic::ipi::send_allows;
#[cfg(verus_only)]
use hv_hwspec::lapic::local::error_allows;
#[cfg(verus_only)]
use hv_hwspec::lapic::mode::{msr_interface, page_interface};
#[cfg(verus_only)]
use hv_hwspec::lapic::regs::{Reg, rdmsr_faults, wrmsr_faults, x2apic_reg, xapic_reg};
use hv_hwspec::lapic::timer::Count;
#[cfg(verus_only)]
use hv_hwspec::lapic::timer::{
    count_after_allows, count_expire_allows, count_read_allows, count_write_allows, deadline_after,
    deadline_read_allows, deadline_write_allows, due, expire_allows,
};
#[cfg(verus_only)]
use hv_hwspec::lapic::{Lapic, cr8_from_tpr, tpr_from_cr8};
#[cfg(verus_only)]
use hv_hwspec::msr::{apic_base_write_faults, apic_mode};
#[cfg(verus_only)]
use vstd::arithmetic::power2::pow2;

#[cfg(verus_only)]
use crate::abi::apic::{
    MSR_APIC_BASE, MSR_TSC_DEADLINE, VERSION, apic_msr, apic_of, base, base_change, count,
    count_change, deadline, irr, timer_clock, with_vlapic_regs, written_regs,
};
#[cfg(verus_only)]
use crate::abi::{field, long_mode, past_vmcall, reg, reg_value, segment, table};
use crate::prim::*;
#[cfg(verus_only)]
use crate::state::*;

#[cfg(verus_keep_ghost)]
pub mod flush;
#[cfg(verus_keep_ghost)]
pub mod handled;
#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod time;

verus! {

/// What the VMCS reports about an exit beyond its `Exit`, as hv-hwspec models it. hv's handling
/// of an exit may depend on it: a control-register access on the register and direction in its
/// qualification, for example, and every emulated instruction on its length.
pub struct ExitInfo {
    /// The basic exit reason.
    pub reason: nat,
    pub qualification: nat,
    pub instruction_length: nat,
    pub instruction_info: nat,
    /// For an exit on an exception or an interrupt, which one it is (the VM-exit interruption
    /// information), and the exception's error code, if it has one.
    pub interruption_info: nat,
    pub interruption_error_code: nat,
    /// For an exit during the delivery of an event, that event and its error code (the
    /// IDT-vectoring information). hv reflects an exception that interrupted a delivery as the
    /// processor would combine the two: an exception during a double fault's delivery combines into
    /// a triple fault, which hv reports as `Exit::TripleFault`. An event that a forwarded exit
    /// interrupted waits as the VP's pending interruption (`saved`).
    pub idt_vectoring_info: nat,
    pub idt_vectoring_error_code: nat,
    /// For an EPT violation, the guest-physical address that the access used, whose frame is
    /// `Exit::Mmio`'s `gfn`. The exit message carries it, byte offset included.
    pub guest_physical_address: nat,
    /// For an EPT violation, the guest-linear address that the access used, when the
    /// qualification says that it's valid. The exit message carries it, so that the VMM walks the
    /// child's page tables from it.
    pub guest_linear_address: nat,
}

/// What the CPU answered while hv handled one of the root's intercepts (`Exit::RootIntercept`),
/// as hv-vp's `root::Observed` records it: whether the CPU took a WRMSR or an RDMSR that hv made
/// for the root (`taken`), what that RDMSR read (`read`), what an IN that hv made for it read
/// (`input`), and what the firmware's SMI handler left in the registers at an access to the SMI
/// command port (`smi`). An exit uses at most one of them. CPUID's results, which `root::Observed`
/// also records, are `Exit::Cpuid`'s (`root_cpuid`).
pub struct Observed {
    pub taken: bool,
    pub read: nat,
    pub input: nat,
    pub smi: Option<SmiRegs>,
}

/// The registers through which a command's caller and the firmware's SMI handler talk: the
/// general-purpose ones, as instructions number them, of which RSP's isn't used, and RFLAGS.CF.
pub struct SmiRegs {
    pub gpr: Seq<nat>,
    pub carry: bool,
}

/// A VM exit of the VP that a CPU runs. A triple fault of the root, or an INIT at its bootstrap
/// processor, resets the platform (§4.3), which ends the system, so neither has a step.
pub enum Exit {
    /// CPUID, for `leaf` and `subleaf`, answered with `cpuid_result`.
    Cpuid { leaf: nat, subleaf: nat },
    Xsetbv,
    /// An access to control register `cr` (implicitly CR0 for CLTS and LMSW). A stage B VP's
    /// MOV from or to CR8 is `Apic` instead.
    CrAccess { cr: nat },
    /// An access to an MSR that the partition's policy covers: a WRMSR, of EDX:EAX, if `write`,
    /// else a RDMSR. `tsc` is the host's TSC as hv handles the access, an input that the model
    /// leaves free, as it leaves memory's contents (`FastCall`): only a read of the reference
    /// counter depends on it (`time::time_access`), and the model says nothing of how it moves
    /// from one access to the next. A stage B VP's APIC MSRs are `Apic` even if they are in its
    /// policy.
    Msr { msr: nat, write: bool, tsc: nat },
    /// A VMX instruction, ENCLS where the processor lets hv intercept it, or under SVM one of
    /// INVLPGB, RDPRU, and the SVM instructions other than VMMCALL: hv injects #UD.
    VmxInstruction,
    /// The VMX preemption timer.
    PreemptionTimer,
    /// One of the root's other intercepts (§4.3, §4.7): MTRR accesses, microcode loads
    /// (blocked), ACPI sleep requests (refused), GETSEC, INVD, the hidden ports of hv's serial
    /// console, ICR writes, which hv emulates, accesses to frames that hv keeps, and the HLT,
    /// MWAIT, and MONITOR exits that nested VMX forces (hv resumes the root halted, and hides
    /// MONITOR and MWAIT), plus PAUSE and WBINVD where enabled. `observed` is what the CPU
    /// answered while hv handled the exit, an input that the model leaves free, as it leaves
    /// `Msr`'s `tsc`: a port read returns what the CPU read, for example.
    RootIntercept { observed: Observed },
    /// Any other exit that hv handles itself. At a child: MONITOR, MWAIT, and GETSEC, which CPUID
    /// hides, so they get #UD; RDPMC, which gets #GP, since children have no PMU; and INVD,
    /// WBINVD, and PAUSE (the root's are `RootIntercept`). At the root or a child: the exceptions
    /// that hv intercepts and reflects (#AC and #DB, against the benign-exception denial of
    /// service, and #MC).
    Local,
    /// INIT, at a root VP other than root VP 0, which runs on the bootstrap processor (§4.2). INIT
    /// and SIPI are hv-level signals on every platform: hv delivers them when it emulates the
    /// root's ICR writes, and parks APs itself instead of relying on the wait-for-SIPI activity
    /// state, which nested VMX lacks.
    Init,
    /// SIPI, at a root VP that waits for one, also delivered by hv's ICR emulation. Its vector is
    /// the ICR's 8-bit vector field.
    Sipi { vector: nat },
    /// A physical interrupt while a child runs: the CPU returns to the root, which takes the
    /// interrupt when it re-enables interrupts (§4.4).
    ExternalInterrupt,
    /// An NMI while a child runs: the CPU returns to the root, and hv then handles the NMI, or
    /// re-injects it into the root if no mailbox explains it (`env::platform_nmi`, §4.3). At the
    /// root, hv handles NMIs without an exit step.
    Nmi,
    /// A child's triple fault, reported to the VMM.
    TripleFault,
    /// Port I/O, forwarded to the VMM with the instruction bytes that hv fetched through the guest
    /// page-table walker for a string instruction (INS, OUTS), as for MMIO; empty for the others.
    PortIo { insn: Seq<u8> },
    /// An access to a guest frame that the child's address space doesn't translate with the
    /// rights the access needs (MMIO), or an access at an address that the processor refuses,
    /// whatever the space maps there (`refused`), forwarded with the instruction bytes that hv
    /// fetched through the guest page-table walker.
    Mmio { gfn: Gfn, access: Perms, refused: bool, insn: Seq<u8> },
    /// An access to an MSR that neither the policy nor the child's vLAPIC covers, forwarded.
    UnknownMsr { msr: nat },
    /// VMCALL other than a hypercall: a child's, which is a Hyper-V hypercall that hv forwards to
    /// its VMM (OpenVMM's hv1 emulator), or one from the root outside CPL 0, such as from its user
    /// mode, which gets #UD. Only the root's kernel calls hv (`hypercall::hypercall`). For a child
    /// whose hypercall page hv keeps, the calls that the TLFS refuses exit as `VmcallRefused`, and
    /// the calls in the child's hypercall policy exit as `FastCall`, so neither reaches the VMM.
    /// Under SVM, VMMCALL takes VMCALL's place, here and in the hypercalls.
    Vmcall,
    /// A child's VMCALL that the TLFS refuses, while hv keeps the child's hypercall page
    /// (`keeps_page`): outside protected mode, above CPL 0, or with the page disabled
    /// (`refused`). hv raises #UD itself, as the TLFS says, and the VP keeps running.
    VmcallRefused,
    /// A child's VMCALL of a call in its hypercall policy, while hv keeps the child's hypercall
    /// page and the TLFS doesn't refuse it: hv handles the call itself (`flush::fast_call`), with
    /// the input that it read from the child's input page (`flush::child_call`). A VP whose
    /// remote flush is still in progress makes no call: it stays in hv until `FlushDone`.
    FastCall { input: Option<Seq<u8>> },
    /// hv completes a child's remote flush once none of its targets can still use a guest
    /// translation cached before it (`flush::flushed`), and resumes the VP past its VMCALL.
    FlushDone,
    /// HLT, which hv completes and forwards, in stage A, where the VMM keeps a child's halts.
    Hlt,
    /// HLT in stage B (`Partition::apic`), where hv keeps the child's halts: hv completes it, and
    /// `decision` is what it decides then (`halt_decision`), which the step carries as `inject`
    /// carries its event, since it depends on the VP's registers.
    StageBHlt { decision: Halt },
    /// A stage B VP's access to its vLAPIC (`Partition::apic`), which hv handles whatever the
    /// partition's MSR policy holds (docs/architecture/vlapic.md): `op`, with `result`, what the
    /// vLAPIC makes of it (`apic_allows`), which the step carries, since it depends on the VP's
    /// registers. `tsc` is the host's TSC as hv handles the access, an input as `Msr`'s is, which
    /// the timer's clock follows (`abi::apic::timer_clock`). A write's EOI of a level-triggered
    /// vector ends the run with the EOI's message for the VMM (`X64_APIC_EOI`).
    Apic { op: ApicAccess, result: ApicResult, tsc: nat },
    /// An interrupt or NMI window that the child's VMM asked for opened: the CPU returns to the
    /// root, with an interruption-deliverable message (§4.6, stage A). Windows that hv opens for
    /// the events it injects itself are part of `inject`.
    Deliverable,
    /// hv returns a child's CPU to the root on its own, right after an exit that it handled (owner
    /// decision). It does so after it reflects an exception whose exit interrupted another event
    /// delivery, and after 64 consecutive exits that it handled itself, so a child can never pin
    /// a CPU in hv. `info` is the VMCS's report of that exit. The child's state stays as hv left
    /// it: the reflected exception, and any event whose delivery it cut short, wait in the VP's
    /// registers (the ABI's pending-interruption state, which that exit's `handled_effect` set)
    /// until the VMM dispatches the VP again.
    Yield,
    /// hv's checks before a VM entry refuse the child's VP, so it doesn't run, and the CPU returns
    /// to the root with a message for the VMM (`INVALID_VP_REGISTER_VALUE`). The VP stays as hv left
    /// it, and a delivery that the entry was to make waits as its pending interruption.
    EntryRefused,
}

/// What hv does with a stage B VP that is halted, or waits for a SIPI, when it would enter it: at
/// the VP's HLT, and at a dispatch of such a VP (docs/abi.md, "Stage B", halts).
pub enum Halt {
    /// The VP has a latched INIT or SIPI: at its HLT, the run ends `interrupted`, and its next
    /// dispatch applies the latch. A dispatch applies the latches before it decides, so it never
    /// finds one.
    Interrupt,
    /// The VP is halted and its registers hold a delivery that VM entry makes now, or, with no
    /// pending interruption, it has an event that it can take and that its vLAPIC lets through
    /// (`wakes`): hv enters it again active, and VM entry's delivery or the injection (`inject`)
    /// is what wakes it.
    Wake,
    /// Otherwise, the VMM asked for the interrupt window, no pending interruption waits, and the
    /// VP could take the PIC's interrupt: the dispatch ends with the window's exit, for the VMM to
    /// inject it.
    Window,
    /// Otherwise the dispatch ends `halted`, and the VP sleeps in `hvdrv` until a wake.
    Sleep,
}

/// A stage B VP's access to its vLAPIC (`Exit::Apic`): an RDMSR or a WRMSR, of EDX:EAX
/// (`wrmsr_value`), of one of the APIC's MSRs (`abi::apic::apic_msr`), a MOV from or to CR8,
/// whose general register the exit reports, or a MOV between its xAPIC page and a general register
/// or an immediate (`Page`).
pub enum ApicAccess {
    Read { msr: nat },
    Write { msr: nat },
    Cr8Read,
    Cr8Write,
    /// A MOV of register `index` of the xAPIC page, at offset `16 * index`, which faulted where
    /// the partition doesn't map the page: `insn`, the bytes that hv fetched at the VP's RIP after
    /// the exit, begin with `mov`, `len` bytes long, in the VP's code (`code_mode`), as hv-hwspec's
    /// `insn::mov::encodes` relates them. The partition's other VPs may change the bytes after the
    /// exit, so the MOV is one that the VP could have run there.
    Page { index: nat, mov: Mov, len: nat, insn: Seq<u8> },
}

/// What the vLAPIC makes of an access (`apic_allows`): #GP, the value that a read gives, or the
/// APIC, IA32_APIC_BASE, IA32_TSC_DEADLINE, and the timer's count that a write leaves, with what it
/// does besides (hv-hwspec's `access::Effect`): an EOI broadcast, an IPI, or a timer write.
pub enum ApicResult {
    Fault,
    Read { value: u64 },
    Written { apic: Apic, base: u64, deadline: u64, count: Count, effect: Effect },
}

/// The effect of an exit that hv handles: a function of the exit, what the VMCS reports about it,
/// the VP's own state, which includes what CPUID reports to it (`cpuid`, from `cpuid_view`), its
/// partition's MSR policy, the platform's backend, and whether the VP is the root's, only (T6).
/// CPUID says which features the VP has, and so which writes hv accepts, such as the XCR0 bits
/// that XSETBV may set. The backend says which MSRs the processors have, such as AMD's SYSCFG.
/// hv answers some exits of the root and a child differently: a WRMSR of BTF to IA32_DEBUGCTL sets
/// the root's, and leaves a child's 0 (`abi::DEBUGCTL`). Two states that T6 compares have the same
/// platform, and the VP is the same in both. A child's effect is `handled::child_effect`, which
/// world-switch defines against hv-hwspec (#2232). The root's is `handled::root_effect`, which
/// root-vmx defines (#2788).
#[verifier::opaque]
pub open spec fn handled_effect(
    exit: Exit,
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
    policy: Policy,
    backend: Backend,
    root: bool,
) -> Regs {
    if root {
        handled::root_effect(exit, info, regs, cpuid, policy, backend)
    } else {
        handled::child_effect(exit, info, regs, cpuid, policy, backend)
    }
}

/// The hypervisor CPUID range, 0x4000_0000 to 0x4FFF_FFFF, which holds hv's discovery leaves.
pub open spec fn hypervisor_leaf(leaf: nat) -> bool {
    0x4000_0000 <= leaf < 0x5000_0000
}

/// hv's discovery leaves (§4.8): its vendor signature, version, features, privileges, and limits,
/// with the partition cap that hv set at boot, and the TSC frequency that hv calibrated then, both
/// the platform's, whatever the subleaf (`abi::discovery`).
#[verifier::opaque]
pub open spec fn discovery(platform: Platform, leaf: nat, subleaf: nat) -> (nat, nat, nat, nat) {
    crate::abi::discovery(platform, leaf)
}

/// What CPUID reports to the root VP on `cpu` outside the hypervisor range (§4.3): the CPU's own
/// results, without VMX, the hypervisor bit, and the features hv can't support. root-vmx defines
/// it.
#[verifier::opaque]
pub open spec fn root_cpuid(cpu: CpuId, leaf: nat, subleaf: nat) -> (nat, nat, nat, nat) {
    arbitrary::<spec_fn(CpuId, nat, nat) -> (nat, nat, nat, nat)>()(cpu, leaf, subleaf)
}

/// `base`, CPUID's results for `leaf` and `subleaf`, with the bits that reflect the VP's state
/// `regs` as a processor reports them: OSXSAVE and OSPKE from CR4, and the XSAVE area sizes in
/// leaf 0Dh from XCR0 and IA32_XSS, in the CPU's XSAVE layout (`abi::cpuid::dynamic`).
#[verifier::opaque]
pub open spec fn cpuid_dynamic(base: (nat, nat, nat, nat), regs: Regs, leaf: nat, subleaf: nat) -> (
    nat,
    nat,
    nat,
    nat,
) {
    crate::abi::cpuid::dynamic(base, regs, leaf, subleaf)
}

/// CPUID's results (EAX, EBX, ECX, EDX) for VP `v`. The root gets hv's discovery leaves in the
/// hypervisor range, and elsewhere its CPU's own results minus what hv hides. A child VP gets what
/// its CPUID table, which its VMM sets, holds for the leaf and subleaf, or else for the leaf and
/// any subleaf, the hypervisor range included, and zeros where the table is silent. So hv's
/// discovery leaves are the root's alone. Either way, the bits that reflect the VP's state come
/// from its registers.
pub open spec fn cpuid_result(s: State, v: VpRef, leaf: nat, subleaf: nat) -> (nat, nat, nat, nat) {
    let table = s.vp(v).cpuid;
    let exact = CpuidKey { leaf, subleaf: Some(subleaf) };
    let any = CpuidKey { leaf, subleaf: None };
    let base = if v.partition == ROOT {
        if hypervisor_leaf(leaf) {
            discovery(s.platform, leaf, subleaf)
        } else {
            root_cpuid(v.index, leaf, subleaf)
        }
    } else if table.contains_key(exact) {
        table[exact]
    } else if table.contains_key(any) {
        table[any]
    } else {
        (0, 0, 0, 0)
    };
    cpuid_dynamic(base, s.vp(v).regs, leaf, subleaf)
}

/// The 64-bit value of a general register to which an instruction writes doubleword `value`'s
/// bits 31:0: CPUID and RDMSR clear the upper 32 bits of the registers that they write, in every
/// mode (Intel SDM Vol. 2A, CPUID; Vol. 2B, RDMSR).
pub open spec fn dword(value: nat) -> int {
    field(value, 0, pow2(32)) as int
}

/// A VP's state after CPUID returns `result`: EAX, EBX, ECX, and EDX hold its four parts, each
/// zero-extended (`dword`), and hv completes the instruction (`handled::completed`): the delivery
/// that the exit cut short, if any, waits, and RIP is past the instruction, whose length `info`
/// reports.
#[verifier::opaque]
pub open spec fn cpuid_return(regs: Regs, result: (nat, nat, nat, nat), info: ExitInfo) -> Regs {
    use register_name::*;
    handled::completed(
        regs.insert(reg(RAX), dword(result.0)).insert(reg(RBX), dword(result.1)).insert(
            reg(RCX),
            dword(result.2),
        ).insert(reg(RDX), dword(result.3)),
        info,
    )
}

/// A VP's state after RDMSR returns `value`: EDX:EAX hold its bits 63:0, EAX the low half and
/// EDX the high half, each zero-extended (`dword`), and hv completes the instruction
/// (`handled::completed`), whose length `info` reports.
#[verifier::opaque]
pub open spec fn msr_read(regs: Regs, value: nat, info: ExitInfo) -> Regs {
    use register_name::*;
    handled::completed(
        regs.insert(reg(RAX), dword(value)).insert(reg(RDX), dword(value / pow2(32))),
        info,
    )
}

/// A VP's state after hv completes its WRMSR (`handled::completed`): the delivery that the exit
/// cut short, if any, waits, and RIP is past the instruction, whose length `info` reports.
#[verifier::opaque]
pub open spec fn msr_written(regs: Regs, info: ExitInfo) -> Regs {
    handled::completed(regs, info)
}

/// A VP's state after hv refuses its RDMSR, WRMSR, or MOV to CR8 with #GP(0), which the VP takes at
/// its next entry, with RIP still at the instruction (`handled::raised`). The refusal doesn't
/// depend on what `info` reports.
#[verifier::opaque]
pub open spec fn msr_refused(regs: Regs, info: ExitInfo) -> Regs {
    handled::raised(regs, handled::GP_VECTOR, Some(0))
}

/// The general register of a MOV to or from CR8, in the processor's encoding (0 for RAX, 1 for RCX,
/// and so on), that the qualification of the exit that `info` reports names (hv-hwspec's
/// `vmx::exit_info::cr_access`), as `handled::cr::cr_effect` reads it.
pub open spec fn cr8_gpr(info: ExitInfo) -> nat {
    hv_hwspec::vmx::exit_info::cr_access(field(info.qualification, 0, pow2(64)) as u64).gpr as nat
}

/// The value that a MOV to CR8 writes, from the general register that the exit reports with
/// `info` (`cr8_gpr`): the register's low 32 bits outside 64-bit mode, as for any control register
/// (`handled::cr::source`).
#[verifier::opaque]
pub open spec fn cr8_source(regs: Regs, info: ExitInfo) -> u64 {
    handled::cr::source(regs, cr8_gpr(info))
}

/// A VP's state after a MOV from CR8 gives `value`: the general register that the exit reports
/// with `info` (`cr8_gpr`) holds it, and hv completes the instruction (`handled::completed`): the
/// delivery that the exit cut short, if any, waits, and RIP is past the instruction, whose length
/// `info` reports.
#[verifier::opaque]
pub open spec fn cr8_read(regs: Regs, value: nat, info: ExitInfo) -> Regs {
    handled::completed(regs.insert(handled::cr::gpr(cr8_gpr(info)), value as int), info)
}

/// A VP's state after hv completes its MOV to CR8 (`handled::completed`): the delivery that the
/// exit cut short, if any, waits, and RIP is past the instruction, whose length `info` reports.
#[verifier::opaque]
pub open spec fn cr8_written(regs: Regs, info: ExitInfo) -> Regs {
    handled::completed(regs, info)
}

/// A VP's state after its load `mov`, `len` bytes long, reads `value` from its xAPIC page: the
/// general register that the load names (`handled::cr::gpr`) holds the value's bits 31:0,
/// zero-extended (`dword`), and hv completes the instruction as it completes every one that it
/// emulates (`abi::past_vmcall`), past the length that hv decoded, since the exit doesn't report
/// it. The vLAPIC takes only 4-byte MOVs (`Exit::Apic`), and a 4-byte load leaves its register so
/// in 64-bit code, as hv-hwspec's `insn::mov::load_writes` says, which leaves bits 63:32 open
/// elsewhere. The completion redoes no delivery that the exit cut short, as `handled::completed`
/// would: hv serves no access to the page that cut one short (hv-vp's `child::vlapic_access`).
#[verifier::opaque]
pub open spec fn page_loaded(regs: Regs, mov: Mov, len: nat, value: nat) -> Regs {
    let loaded = match mov {
        Mov::Load { dst, .. } => regs.insert(handled::cr::gpr(dst.index as nat), dword(value)),
        _ => regs,
    };
    past_vmcall(loaded, len)
}

/// A VP's state after hv completes its store to its xAPIC page, `len` bytes long, as it completes
/// every instruction that it emulates (`abi::past_vmcall`), past the length that hv decoded, and
/// with no delivery to redo (`page_loaded`).
#[verifier::opaque]
pub open spec fn page_stored(regs: Regs, len: nat) -> Regs {
    past_vmcall(regs, len)
}

/// The code that a VP with registers `regs` runs, as hv-hwspec's `insn::Mode` has it: 64-bit code
/// with IA32_EFER.LMA and CS.L (`abi::long_mode`), and otherwise code whose default operand size
/// CS.D, bit 14 of CS's attributes, chooses.
pub open spec fn code_mode(regs: Regs) -> Mode {
    if long_mode(regs) {
        Mode::Long
    } else {
        Mode::Legacy { d: field(reg_value(regs, reg(register_name::CS)) as nat, 126, 2) == 1 }
    }
}

/// The value of general-purpose register `index`, 0 to 15, in the order of ModRM and REX (RAX,
/// RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8 to R15), which the TLFS's register names follow from RAX.
pub open spec fn gpr_value(regs: Regs, index: nat) -> u64 {
    reg_value(regs, reg(register_name::RAX) + index) as u64
}

/// The size, in bytes, of MOV `mov`'s memory access.
pub open spec fn mov_size(mov: Mov) -> nat {
    match mov {
        Mov::Load { size, .. } => size as nat,
        Mov::Store { size, .. } => size as nat,
        Mov::StoreImm { size, .. } => size as nat,
    }
}

/// The rights that MOV `mov` needs of the page that it accesses: read for a load, write for a
/// store.
pub open spec fn mov_rights(mov: Mov) -> Perms {
    Perms { read: mov is Load, write: !(mov is Load), execute: false }
}

/// The value that store `mov` writes from registers `regs`: its register's, as hv-hwspec's
/// `insn::mov::store_value` takes it, or its immediate. A load writes nothing, so 0.
pub open spec fn page_operand(regs: Regs, mov: Mov) -> u64 {
    match mov {
        Mov::Store { size, src } => store_value(
            size as nat,
            src,
            gpr_value(regs, src.index as nat),
        ),
        Mov::StoreImm { imm, .. } => imm,
        Mov::Load { .. } => 0,
    }
}

/// The guest-physical address of register `index` of the xAPIC page of a VP whose IA32_APIC_BASE
/// holds `base`: the page that bits (MAXPHYADDR-1):12 give, which a write keeps below MAXPHYADDR
/// (`msr::apic_base_write_faults`), and offset `16 * index`.
pub open spec fn page_address(base: u64, index: nat) -> nat {
    (base as nat / 4096) * 4096 + 16 * index
}

/// The value that WRMSR writes from registers `regs`: EDX:EAX.
pub open spec fn wrmsr_value(regs: Regs) -> nat {
    field(reg_value(regs, reg(register_name::RDX)) as nat, 0, pow2(32)) * pow2(32) + field(
        reg_value(regs, reg(register_name::RAX)) as nat,
        0,
        pow2(32),
    )
}

/// Hypercall MSR value `msr` enables the hypercall page.
pub open spec fn page_enabled(msr: nat) -> bool {
    msr as u64 & hypercall_msr::ENABLE != 0
}

/// The guest page that hypercall MSR value `msr` names.
pub open spec fn page_gfn(msr: nat) -> Gfn {
    (msr as u64 >> hypercall_msr::PAGE_SHIFT) as nat
}

/// Partition `part` takes `msr` into its hypercall MSR, as the TLFS and OpenVMM's emulator do: it
/// sets no reserved bit, and the MSR isn't locked. And the page stays where the partition maps a
/// guest page that it can write (`page_mapped`).
pub open spec fn page_write_valid(part: Partition, msr: nat) -> bool {
    let old = part.hypercall_page.msr;
    &&& msr as u64 & hypercall_msr::RESERVED == 0
    &&& old as u64 & hypercall_msr::LOCKED == 0
    &&& page_mapped(part, msr)
}

/// Hypercall MSR value `msr`, if it enables partition `part`'s page or moves an enabled one, names
/// a guest page that the partition maps with write access, where hv writes the page's code. hv
/// writes only bytes that the child could write itself, so a page that it maps without write
/// access takes no page (an orchestrator decision, 2026-12-06).
pub open spec fn page_mapped(part: Partition, msr: nat) -> bool {
    let old = part.hypercall_page.msr;
    page_enabled(msr) && !(page_enabled(old) && page_gfn(old) == page_gfn(msr)) ==> {
        &&& part.aspace.contains_key(page_gfn(msr))
        &&& part.aspace[page_gfn(msr)].perms.write
    }
}

/// VP `v`'s access to MSR `msr` of the hypercall page, which hv keeps for the partition as a whole.
/// RDMSR reads the partition's value. WRMSR sets the guest OS ID to any value, and the hypercall
/// MSR to a value that the partition takes (`page_write_valid`), or else raises #GP and changes
/// nothing. hv writes the page's code into the guest page that an enabled MSR names when that page
/// changes; the model leaves memory contents out.
pub open spec fn page_access(s: State, v: VpRef, msr: nat, write: bool, info: ExitInfo) -> State {
    let part = s.partitions[v.partition];
    let page = part.hypercall_page;
    let regs = s.vp(v).regs;
    let value = wrmsr_value(regs);
    if !write {
        let read = if msr == MSR_GUEST_OS_ID as nat {
            page.guest_os_id
        } else {
            page.msr
        };
        s.with_vp(v, Vp { regs: msr_read(regs, read, info), ..s.vp(v) })
    } else if msr != MSR_GUEST_OS_ID as nat && !page_write_valid(part, value) {
        s.with_vp(v, Vp { regs: msr_refused(regs, info), ..s.vp(v) })
    } else {
        let page = if msr == MSR_GUEST_OS_ID as nat {
            HypercallPage { guest_os_id: value, ..page }
        } else {
            HypercallPage { msr: value, ..page }
        };
        let t = s.with_partition(v.partition, Partition { hypercall_page: page, ..part });
        t.with_vp(v, Vp { regs: msr_written(regs, info), ..s.vp(v) })
    }
}

/// The TLFS refuses a VMCALL from a VP with registers `regs`, of a partition whose hypercall page
/// is `page`, with #UD: outside protected mode, above CPL 0, or while the page is disabled.
pub open spec fn refused(regs: Regs, page: HypercallPage) -> bool {
    ||| field(reg_value(regs, reg(register_name::CR0)) as nat, 0, 2) == 0
    ||| crate::hypercall::cpl(regs) != 0
    ||| !page_enabled(page.msr)
}

/// hv keeps partition `part`'s hypercall page: its MSR policy holds the page's MSRs.
pub open spec fn keeps_page(part: Partition) -> bool {
    crate::hypercall::fast_path::page_msrs().subset_of(part.policy.msrs)
}

/// hv handles accesses to the MSRs in `part`'s policy and, in stage B, to its vLAPIC's MSRs.
pub open spec fn covers(part: Partition, msr: nat) -> bool {
    part.policy.msrs.contains(msr) || (part.apic && apic_msr(msr))
}

/// Exit `exit` of VP `v` is a child's access to the hypercall page's MSRs (`page_access`).
pub open spec fn page_exit(v: VpRef, exit: Exit) -> bool {
    match exit {
        Exit::Msr { msr, .. } => v.partition != ROOT
            && crate::hypercall::fast_path::page_msrs().contains(msr),
        _ => false,
    }
}

/// A VP's state after INIT (§4.2), on a processor whose signature (CPUID.01H:EAX) is `signature`:
/// the architectural INIT state of SDM Vol. 3A Table 12-1, as hv-hwspec's `init` models it and
/// hv-vp sets it. EDX holds the signature, and the other general registers 0; RIP is FFF0H and
/// RFLAGS 2; CR0 has ET and keeps CD and NW, and has NE too, since VMX operation fixes it to 1 and
/// the root sees it on every backend; CR2, CR3, CR4, and CR8 are 0; DR0 to DR3 are 0, DR6
/// FFFF_0FF0H, and DR7 400H; IA32_EFER is 0; CS is F000H with base FFFF_0000H and attributes `cs`,
/// the other segment registers 0 with base 0, all with limit FFFFH, attributes 93H for the data
/// segments, 82H for LDTR, and 8BH for TR; GDTR and IDTR have base 0 and limit FFFFH; and nothing
/// is pending or blocked, no event and no debug exception. Everything else is kept: the XMM and
/// other XSAVE state, XCR0, the other MSRs, the MTRRs, and the TSC. INIT also clears MPX's state,
/// which the root never has, since its CPUID view hides MPX.
#[verifier::opaque]
pub open spec fn init_state(regs: Regs, signature: nat, cs: nat) -> Regs {
    use register_name::*;
    let cr0 = reg_value(regs, reg(CR0)) as nat;
    let data = |attributes: nat| segment(0, 0xffff, 0, attributes);
    regs.union_prefer_right(
        map![
            reg(RAX) => 0,
            reg(RCX) => 0,
            reg(RDX) => signature as int,
            reg(RBX) => 0,
            reg(RSP) => 0,
            reg(RBP) => 0,
            reg(RSI) => 0,
            reg(RDI) => 0,
            reg(R8) => 0,
            reg(R9) => 0,
            reg(R10) => 0,
            reg(R11) => 0,
            reg(R12) => 0,
            reg(R13) => 0,
            reg(R14) => 0,
            reg(R15) => 0,
            reg(RIP) => 0xfff0,
            reg(RFLAGS) => 2,
            reg(CR0) => (0x30 + field(cr0, 29, 4) * pow2(29)) as int,
            reg(CR2) => 0,
            reg(CR3) => 0,
            reg(CR4) => 0,
            reg(CR8) => 0,
            reg(DR0) => 0,
            reg(DR1) => 0,
            reg(DR2) => 0,
            reg(DR3) => 0,
            reg(DR6) => 0xffff_0ff0,
            reg(DR7) => 0x400,
            reg(EFER) => 0,
            reg(CS) => segment(0xffff_0000, 0xffff, 0xf000, cs),
            reg(SS) => data(0x93),
            reg(DS) => data(0x93),
            reg(ES) => data(0x93),
            reg(FS) => data(0x93),
            reg(GS) => data(0x93),
            reg(LDTR) => data(0x82),
            reg(TR) => data(0x8b),
            reg(GDTR) => table(0, 0xffff),
            reg(IDTR) => table(0, 0xffff),
            reg(PENDING_INTERRUPTION) => 0,
            reg(INTERRUPT_STATE) => 0,
            reg(PENDING_EVENT0) => 0,
            reg(PENDING_EVENT1) => 0,
            reg(PENDING_DEBUG_EXCEPTION) => 0,
        ],
    )
}

/// A VP's state after a SIPI with `vector`, which reaches it while it waits for one: real mode at
/// physical address `vector << 12`, with CS selector `vector << 8`, CS base `vector << 12`, the
/// limit and attributes that INIT gave CS, `cs`, and IP 0.
#[verifier::opaque]
pub open spec fn sipi_state(regs: Regs, vector: nat, cs: nat) -> Regs {
    regs.insert(
        reg(register_name::CS),
        segment(vector * 0x1000, 0xffff, vector * 0x100, cs),
    ).insert(reg(register_name::RIP), 0)
}

/// The attributes of the root's CS after INIT and SIPI on backend `backend`: 93H under VMX, and
/// 9BH under SVM, whose VMCB gives back a code segment's attributes in that form after every exit
/// (smp-bringup).
pub open spec fn root_code_attributes(backend: Backend) -> nat {
    if backend is Svm {
        0x9b
    } else {
        0x93
    }
}

/// The attributes of a child's CS after INIT and SIPI, on every backend: 9BH, as a new VP's reset
/// CS has them (`abi::reset_value`), which SVM's VMCB keeps and VMX's real mode takes.
pub spec const CHILD_CODE_ATTRIBUTES: nat = 0x9b;

/// A child VP's state after its latched INIT applies (stage B): the INIT state (`init_state`), but
/// with CR0.NE clear, as on a processor: hv owns NE and the child reads it from its shadow, as from
/// its reset state's CR0 (world-switch), and with CS's attributes the child's
/// (`CHILD_CODE_ATTRIBUTES`). INIT clears the pending interruption, and so its PIC origin, hv's own
/// register (`register_name::PENDING_INTERRUPTION_ORIGIN`).
pub open spec fn child_init_state(regs: Regs, signature: nat) -> Regs {
    let cr0 = reg_value(regs, reg(register_name::CR0)) as nat;
    init_state(regs, signature, CHILD_CODE_ATTRIBUTES).insert(
        reg(register_name::CR0),
        (0x10 + field(cr0, 29, 4) * pow2(29)) as int,
    ).insert(reg(register_name::PENDING_INTERRUPTION_ORIGIN), 0)
}

/// The interrupt state's bit for an interrupt shadow, after STI or MOV SS (TLFS
/// `interrupt_state::INTERRUPT_SHADOW`, bit 0).
pub spec const INTERRUPT_SHADOW_BIT: nat = 0;

/// The interrupt state's bit for NMIs masked (TLFS `interrupt_state::NMI_MASKED`, bit 1).
pub spec const NMI_MASKED_BIT: nat = 1;

/// RFLAGS.IF, which lets the VP take interrupts (bit 9).
pub spec const RFLAGS_IF_BIT: nat = 9;

/// The vector that stands for an NMI in the model's events (`Event::vector`).
pub spec const NMI_VECTOR: nat = 2;

/// The vector that stands for a latched INIT in a stage B VP's pending events: above every
/// interrupt vector, so no injection takes it (`is_signal`).
pub spec const INIT_SIGNAL: nat = 0x100;

/// The first of the vectors that stand for a latched SIPI, with the SIPI's vector added
/// (`sipi_event`).
pub spec const SIPI_SIGNAL: nat = 0x200;

/// An INIT from VP `from`'s IPI, which latches until the receiver's next dispatch applies it
/// (stage B, docs/abi.md).
pub open spec fn init_event(from: VpRef) -> Event {
    Event { source: IrqSource::Vp { from }, vector: INIT_SIGNAL }
}

/// A SIPI with `vector` from VP `from`'s IPI, which latches as an INIT does.
pub open spec fn sipi_event(from: VpRef, vector: nat) -> Event {
    Event { source: IrqSource::Vp { from }, vector: SIPI_SIGNAL + vector }
}

/// Event `e` is a latched INIT or SIPI, which hv applies at a dispatch, and never injects: its
/// vector is above every interrupt's (`delivers`).
pub open spec fn is_signal(e: Event) -> bool {
    e.vector >= INIT_SIGNAL
}

/// Event `e` is a latched INIT.
pub open spec fn is_init(e: Event) -> bool {
    e.vector == INIT_SIGNAL
}

/// Event `e` is a latched SIPI.
pub open spec fn is_sipi(e: Event) -> bool {
    SIPI_SIGNAL <= e.vector < SIPI_SIGNAL + 0x100
}

/// Whether a VP with registers `regs` and activity `activity` can take event `e` now, as hv-virt's
/// `Interruptibility::can_take` decides from the registers that hold what blocks events (§4.6). An
/// active or halted VP with no interrupt shadow takes an NMI once NMIs aren't masked, and an
/// interrupt once RFLAGS.IF is set. A halted VP is one of a stage B partition, which hv keeps
/// halted after its HLT, and the event wakes it (`inject`). In stage A the VMM keeps a child's
/// halts, so a VP that it keeps halted is active here. A VP that waits for a SIPI or shut down
/// takes nothing. Until the VP can take it, the event stays pending. Each test reads one bit:
/// `field(value, k, 2)` is bit `k` of `value`, since a field below 2 is one bit wide.
#[verifier::opaque]
pub open spec fn can_take(regs: Regs, activity: Activity, e: Event) -> bool {
    let state = reg_value(regs, reg(register_name::INTERRUPT_STATE)) as nat;
    let rflags = reg_value(regs, reg(register_name::RFLAGS)) as nat;
    &&& activity is Active || activity is Halted
    &&& field(state, INTERRUPT_SHADOW_BIT, 2) == 0
    &&& if e.vector == NMI_VECTOR {
        field(state, NMI_MASKED_BIT, 2) == 0
    } else {
        field(rflags, RFLAGS_IF_BIT, 2) == 1
    }
}

/// The pending-interruption value (hv-abi's `PendingInterruption`) that queues event `e`: pending,
/// with `e`'s vector, no error code and no instruction length, as an NMI (type 2) for vector 2,
/// and as an external interrupt (type 0) otherwise.
pub open spec fn interruption_of(e: Event) -> int {
    use hv_abi_verus::register::pending_interruption as pending;
    let kind = if e.vector == NMI_VECTOR {
        pending::NMI
    } else {
        pending::EXTERNAL_INTERRUPT
    };
    1 + 2 * kind as int + 0x1_0000 * e.vector as int
}

/// A VP's registers once hv injects event `e` into it: `e` queued as its pending interruption
/// (`delivery_pending`, `interruption_of`), which its next VM entry delivers. A run that ends before
/// that entry, because hv's entry gate holds it back or the entry checks refuse it, keeps `e` there,
/// as hv's delivery to redo. The pending interruption's PIC origin, hv's own register, which a
/// child's VP holds (`child_init_state`), marks it the PIC's exactly for the PIC's event, which
/// the run page leaves (`IrqSource::Pic`). It neither reads nor writes the APIC's registers
/// (`abi::apic`): the vLAPIC's own part of an injection in stage B is `inject`'s (`taken_regs`).
#[verifier::opaque]
pub open spec fn injected(regs: Regs, e: Event) -> Regs {
    let origin = reg(register_name::PENDING_INTERRUPTION_ORIGIN);
    let queued = regs.insert(reg(register_name::PENDING_INTERRUPTION), interruption_of(e));
    if regs.contains_key(origin) {
        queued.insert(
            origin,
            if e.source is Pic {
                1
            } else {
                0
            },
        )
    } else {
        queued
    }
}

/// The root VP's state as DispatchVp returns: its own state, with the call's result and its
/// outcome, and RIP past its VMCALL, `len` bytes long (`abi::dispatch_return`). The exit message of
/// child VP `vp`, from `exit` and what the VMCS reports about it, `info`, names the VP and may carry
/// its state `child`, since the root is the VMM (§4.3, §4.6); it goes to the run page, root memory,
/// which the model leaves out.
#[verifier::opaque]
pub open spec fn dispatch_return(
    root: Regs,
    vp: VpRef,
    exit: Exit,
    info: ExitInfo,
    child: Regs,
    len: nat,
) -> Regs {
    crate::abi::dispatch_return(root, exit, len)
}

/// The VP that CPU `cpu` runs takes `exit`, which the VMCS reports with `info`.
pub open spec fn exit(pre: State, post: State, cpu: CpuId, exit: Exit, info: ExitInfo) -> bool {
    let v = pre.running(cpu);
    let part = pre.partitions[v.partition];
    let a = pre.aspace(v.partition);
    &&& pre.cpus.contains_key(cpu)
    &&& match exit {
        Exit::Cpuid { leaf, subleaf } => {
            let result = cpuid_result(pre, v, leaf, subleaf);
            post == pre.with_vp(
                v,
                Vp { regs: cpuid_return(pre.vp(v).regs, result, info), ..pre.vp(v) },
            )
        },
        Exit::Msr { msr, write, tsc } => {
            &&& part.policy.msrs.contains(msr)
            &&& !(part.apic && apic_msr(msr))
            &&& post == if page_exit(v, exit) {
                page_access(pre, v, msr, write, info)
            } else if time::time_exit(v, exit) {
                time::time_access(pre, v, msr, write, tsc, info)
            } else {
                handled(pre, v, exit, info)
            }
        },
        Exit::CrAccess { cr } => {
            &&& cr == 8 ==> !part.apic
            &&& post == handled(pre, v, exit, info)
        },
        Exit::RootIntercept { .. } => v.partition == ROOT && post == handled(pre, v, exit, info),
        Exit::Init => {
            &&& v.partition == ROOT
            &&& v.index != 0
            &&& post == pre.with_vp(
                v,
                Vp {
                    regs: init_state(
                        pre.vp(v).regs,
                        root_cpuid(cpu, 1, 0).0,
                        root_code_attributes(pre.platform.backend),
                    ),
                    activity: Activity::WaitForSipi,
                    ..pre.vp(v)
                },
            )
        },
        Exit::Sipi { vector } => {
            &&& v.partition == ROOT
            &&& vector < 0x100
            &&& pre.vp(v).activity is WaitForSipi
            &&& post == pre.with_vp(
                v,
                Vp {
                    regs: sipi_state(
                        pre.vp(v).regs,
                        vector,
                        root_code_attributes(pre.platform.backend),
                    ),
                    activity: Activity::Active,
                    ..pre.vp(v)
                },
            )
        },
        Exit::Mmio { gfn, access, refused, insn: _ } => {
            &&& v.partition != ROOT
            &&& refused || !(a.contains_key(gfn) && access.within(a[gfn].perms))
            &&& post == to_root(pre, cpu, exit, info)
        },
        Exit::UnknownMsr { msr } => {
            &&& v.partition != ROOT
            &&& !covers(part, msr)
            &&& post == to_root(pre, cpu, exit, info)
        },
        Exit::ExternalInterrupt => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::Nmi => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::TripleFault => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::PortIo { insn: _ } => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::Vmcall => {
            let part = pre.partitions[v.partition];
            let regs = pre.vp(v).regs;
            if v.partition == ROOT {
                crate::hypercall::cpl(regs) != 0 && post == handled(pre, v, exit, info)
            } else {
                // While hv keeps the page, it refuses the calls that the TLFS refuses
                // (`VmcallRefused`), and handles those that the hypercall policy names.
                &&& !(keeps_page(part) && (refused(regs, part.hypercall_page)
                    || part.hypercall_policy.contains(crate::hypercall::child_code(regs))))
                &&& post == to_root(pre, cpu, exit, info)
            }
        },
        Exit::VmcallRefused => {
            let part = pre.partitions[v.partition];
            &&& v.partition != ROOT
            &&& keeps_page(part)
            &&& refused(pre.vp(v).regs, part.hypercall_page)
            &&& post == handled(pre, v, exit, info)
        },
        Exit::FastCall { input } => {
            let part = pre.partitions[v.partition];
            let regs = pre.vp(v).regs;
            &&& v.partition != ROOT
            &&& keeps_page(part)
            &&& !refused(regs, part.hypercall_page)
            &&& part.hypercall_policy.contains(crate::hypercall::child_code(regs))
            &&& !part.flushes.contains_key(v.index)
            &&& post == flush::fast_call(pre, v, flush::child_call(regs, input), info)
        },
        Exit::FlushDone => {
            let part = pre.partitions[v.partition];
            &&& v.partition != ROOT
            &&& part.flushes.contains_key(v.index)
            &&& flush::flushed(part, v.index)
            &&& post == flush::flush_done(pre, v, info)
        },
        Exit::Hlt => {
            &&& v.partition != ROOT
            &&& !pre.partitions[v.partition].apic
            &&& post == to_root(pre, cpu, exit, info)
        },
        Exit::StageBHlt { decision } => {
            &&& v.partition != ROOT
            &&& pre.partitions[v.partition].apic
            &&& decision == halt_decision(hlt_vp(pre, cpu, info))
            &&& post == after_halt(pre, cpu, decision, info)
        },
        Exit::Apic { op: access, result, tsc } => {
            let vp = pre.vp(v);
            &&& v.partition != ROOT
            &&& part.apic
            &&& match access {
                ApicAccess::Read { msr } => apic_msr(msr),
                ApicAccess::Write { msr } => apic_msr(msr),
                ApicAccess::Page { index, mov, len, insn } => {
                    let gpa = info.guest_physical_address;
                    &&& index < 256
                    &&& gpa == page_address(base(vp.regs), index)
                    &&& !(a.contains_key(gpa / 4096) && mov_rights(mov).within(a[gpa / 4096].perms))
                    &&& mov_size(mov) == 4
                    &&& encodes(code_mode(vp.regs), insn, mov, len)
                },
                _ => true,
            }
            &&& vp_apic_allows(vp, access, result, info, tsc)
            &&& post == apic_served(pre, cpu, exit, access, result, info)
        },
        Exit::Deliverable => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::Yield => v.partition != ROOT && post == to_root(pre, cpu, exit, info),
        Exit::EntryRefused => {
            &&& v.partition != ROOT
            &&& refusable(pre, v)
            &&& post == to_root(pre, cpu, exit, info)
        },
        _ => post == handled(pre, v, exit, info),
    }
}

/// hv handles an exit of VP `v`, which keeps running: only `v`'s own state changes.
pub open spec fn handled(s: State, v: VpRef, exit: Exit, info: ExitInfo) -> State {
    let policy = s.partitions[v.partition].policy;
    let regs = handled_effect(
        exit,
        info,
        s.vp(v).regs,
        cpuid_view(s, v),
        policy,
        s.platform.backend,
        v.partition == ROOT,
    );
    s.with_vp(v, Vp { regs, ..s.vp(v) })
}

/// The vLAPIC's result for `vp`'s access, using the MOV's source for a CR8 write, the store's
/// register or immediate for the xAPIC page (`page_operand`), and EDX:EAX for a WRMSR, with the
/// timer's clock where it stands when the host's TSC reads `tsc`. Reads do not depend on the
/// operand.
pub open spec fn vp_apic_allows(
    vp: Vp,
    access: ApicAccess,
    result: ApicResult,
    info: ExitInfo,
    tsc: nat,
) -> bool {
    let operand = match access {
        ApicAccess::Cr8Write => cr8_source(vp.regs, info),
        ApicAccess::Page { mov, .. } => page_operand(vp.regs, mov),
        _ => wrmsr_value(vp.regs) as u64,
    };
    apic_allows(
        apic_of(vp),
        base(vp.regs),
        deadline(vp.regs),
        count(vp.regs),
        timer_clock(vp.regs, tsc),
        maxphyaddr(vp),
        access,
        operand,
        result,
    )
}

/// Whether a read of register `r` of APIC `a` may give `value` as far as the timer's count `c`
/// goes, with the timer's clock at `now` (`abi::apic::timer_clock`): of the initial count, the
/// current count, and the divide configuration register, what hv-hwspec's
/// `timer::count_read_allows` says. No other register reads the count.
pub open spec fn count_reads(a: Apic, c: Count, now: nat, r: Reg, value: u64) -> bool {
    r is InitialCount || r is CurrentCount || r is Dcr ==> count_read_allows(a, c, r, now, value)
}

/// Whether a register write with effect `e`, which takes the APIC from `a` to `b`, may take the
/// timer's count from `c` to `after`, with the timer's clock at `now` (`abi::apic::timer_clock`): a
/// write of the initial count or the divide configuration register, which the effect carries, as
/// hv-hwspec's `timer::count_write_allows` says, and any other as its `timer::count_after_allows`
/// does.
pub open spec fn count_writes(
    a: Apic,
    b: Apic,
    c: Count,
    now: nat,
    e: Effect,
    after: Count,
) -> bool {
    match e {
        Effect::Timer(r, value) => count_write_allows(a, c, r, now, value, after),
        _ => count_after_allows(a, b, c, now, after),
    }
}

/// The sender after the register write, before it raises its error interrupt, in x2APIC mode if
/// `x2apic` and in xAPIC mode otherwise. Sending changes only its errors, even when the IPI
/// addresses no VP.
pub open spec fn send_errors(written: Apic, icr: u64, x2apic: bool, sent: Apic) -> bool {
    &&& send_allows(written.ints.errors, icr, x2apic, true, sent.ints.errors)
    &&& sent == (Apic { ints: Lapic { errors: sent.ints.errors, ..written.ints }, ..written })
}

/// The local effect of a register write, in x2APIC mode if `x2apic` and in xAPIC mode otherwise.
/// An ICR write records the sender's error exactly once, as part of this access; each receiver's
/// subsequent delivery has its own `env::ipi` step.
pub open spec fn write_errors(
    before: u32,
    written: Apic,
    e: Effect,
    x2apic: bool,
    post: Apic,
) -> bool {
    match e {
        Effect::Ipi(icr) => exists|sent: Apic|
            #![trigger error_allows(written.ints.errors, sent, post)]
            send_errors(written, icr, x2apic, sent) && error_allows(
                written.ints.errors,
                sent,
                post,
            ),
        _ => error_allows(before, written, post),
    }
}

/// What the vLAPIC with APIC state `a`, IA32_APIC_BASE `base`, IA32_TSC_DEADLINE `deadline`, and
/// the timer's count `count`, with the timer's clock at `now`, makes of `access`, with `operand`,
/// the value that a write writes, on a VP whose physical-address width is `maxphyaddr`: hv-vlapic's
/// contracts, over hv-hwspec's APIC model.
/// - IA32_APIC_BASE: a read gives it; a write faults as `msr::apic_base_write_faults` says, for an
///   APIC with x2APIC support and without the x2APIC lock, and otherwise changes the mode
///   (`abi::apic::base_change`), which disarms the timer if its mode changes
///   (`timer::deadline_after`), and stops its count to or from the disabled state
///   (`abi::apic::count_change`).
/// - IA32_TSC_DEADLINE: as hv-hwspec's timer model reads and writes it.
/// - The x2APIC registers: #GP outside x2APIC mode, and where RDMSR or WRMSR faults in it
///   (`regs::rdmsr_faults`, `regs::wrmsr_faults`); otherwise as `access::read_allows` and
///   `access::write_allows` say, with send errors and the error interrupt (`write_errors`), and the
///   timer disarmed if its mode changes. The timer's registers read and write its count
///   (`count_reads`, `count_writes`), and a write of its LVT entry may stop it.
/// - The xAPIC page: only in xAPIC mode (`mode::page_interface`), outside which the vLAPIC allows
///   no access, and never #GP. A load reads its register's 32 bits as `access::read_allows` says,
///   and a store writes its operand there as `access::write_allows` says in xAPIC mode, with send
///   errors and the error interrupt, the timer disarmed if its mode changes, and its count read and
///   written as in x2APIC mode. At a reserved offset, a load gives any 32 bits, 0 from hv's vLAPIC,
///   and a store changes nothing but the illegal-register-address error that it may record
///   (`access::reserved_access_allows`), with the error interrupt, and a masked count, whose ends may
///   take effect there as at any other write (`count_writes`); hv's vLAPIC records no error.
/// - CR8: a read gives the TPR's class; a write sets the TPR from it, or faults if it sets one of
///   bits 63:4, whatever IA32_APIC_BASE's EN flag says.
pub open spec fn apic_allows(
    a: Apic,
    base: u64,
    deadline: u64,
    count: Count,
    now: nat,
    maxphyaddr: nat,
    access: ApicAccess,
    operand: u64,
    result: ApicResult,
) -> bool {
    let x2 = msr_interface(apic_mode(base));
    match access {
        ApicAccess::Read { msr } => if msr == MSR_APIC_BASE {
            result == (ApicResult::Read { value: base })
        } else if msr == MSR_TSC_DEADLINE {
            result is Read && deadline_read_allows(a, deadline, result->value)
        } else if !x2 || rdmsr_faults(VERSION, msr as u32) {
            result is Fault
        } else {
            &&& result is Read
            &&& x2apic_reg(VERSION, msr as u32) is Some
            &&& read_allows(a, x2apic_reg(VERSION, msr as u32)->0, true, result->value)
            &&& count_reads(a, count, now, x2apic_reg(VERSION, msr as u32)->0, result->value)
        },
        ApicAccess::Write { msr } => if msr == MSR_APIC_BASE {
            if apic_base_write_faults(true, false, maxphyaddr as u64, base, operand) {
                result is Fault
            } else {
                let c = base_change(a, base, operand);
                result == (ApicResult::Written {
                    apic: c,
                    base: operand,
                    deadline: deadline_after(a, c, deadline),
                    count: count_change(count, base, operand),
                    effect: Effect::None,
                })
            }
        } else if msr == MSR_TSC_DEADLINE {
            &&& result is Written
            &&& result->apic == a && result->base == base && result->effect is None
            &&& result->count == count
            &&& deadline_write_allows(a, deadline, operand, result->deadline)
        } else if !x2 || wrmsr_faults(VERSION, msr as u32, operand) {
            result is Fault
        } else {
            &&& result is Written
            &&& x2apic_reg(VERSION, msr as u32) is Some
            &&& result->base == base
            &&& result->deadline == deadline_after(a, result->apic, deadline)
            &&& count_writes(a, result->apic, count, now, result->effect, result->count)
            &&& exists|mid: Apic| #[trigger]
                write_allows(
                    a,
                    mid,
                    x2apic_reg(VERSION, msr as u32)->0,
                    true,
                    operand,
                    result->effect,
                ) && write_errors(a.ints.errors, mid, result->effect, true, result->apic)
        },
        ApicAccess::Cr8Read => result == (ApicResult::Read { value: cr8_from_tpr(a.ints.tpr) }),
        ApicAccess::Cr8Write => if operand >> 4u64 != 0 {
            result is Fault
        } else {
            result == (ApicResult::Written {
                apic: Apic { ints: Lapic { tpr: tpr_from_cr8(operand), ..a.ints }, ..a },
                base,
                deadline,
                count,
                effect: Effect::None,
            })
        },
        ApicAccess::Page { index, mov, .. } => {
            let r = xapic_reg(VERSION, index as u64);
            &&& page_interface(apic_mode(base))
            &&& if mov is Load {
                &&& result is Read
                &&& result->value <= 0xffff_ffff
                &&& r matches Some(reg) ==> read_allows(a, reg, false, result->value)
                    && count_reads(a, count, now, reg, result->value)
            } else {
                &&& result is Written
                &&& result->base == base
                &&& result->deadline == deadline_after(a, result->apic, deadline)
                &&& count_writes(a, result->apic, count, now, result->effect, result->count)
                &&& match r {
                    Some(reg) => exists|mid: Apic| #[trigger]
                        write_allows(a, mid, reg, false, operand, result->effect) && write_errors(
                            a.ints.errors,
                            mid,
                            result->effect,
                            false,
                            result->apic,
                        ),
                    None => {
                        &&& result->effect is None
                        &&& exists|mid: Apic|
                            #![trigger error_allows(a.ints.errors, mid, result->apic)]
                            reserved_access_allows(a, mid) && error_allows(
                                a.ints.errors,
                                mid,
                                result->apic,
                            )
                    },
                }
            }
        },
    }
}

/// The physical-address width that VP `vp`'s vLAPIC checks IA32_APIC_BASE's writes against, the
/// guest's and the VMM's (`abi::decode::vp::apic_entry`): its CPUID's
/// (`abi::registers::physical_width`), capped at 63, as hv-vlapic's `set_apic_base` needs, for a
/// table that claims a width that no processor has.
pub open spec fn maxphyaddr(vp: Vp) -> nat {
    let width = crate::abi::registers::physical_width(vp.cpuid);
    if width > 63 {
        63
    } else {
        width
    }
}

/// The pending events `events` of VP `v` once a write leaves its APIC as `a`, whose IRR they then
/// hold (`abi::apic::irr`): a vector that the IRR gained, from a SELF IPI or the error interrupt,
/// pends with the VP itself as its source, as `env::ipi` gives a self-IPI, and the vLAPIC's events
/// of a vector that the IRR lost go, as a change to or from the disabled state clears the IRR
/// (`abi::apic::base_change`). The PIC's events, the NMI, and the latched INIT and SIPI stay.
pub open spec fn written_events(events: Set<Event>, a: Apic, v: VpRef) -> Set<Event> {
    events.filter(
        |e: Event|
            e.source is Pic || e.vector < 16 || e.vector >= 256 || a.ints.irr[e.vector as int],
    ).union(
        Set::<nat>::range(16, 256).filter(
            |vector: nat| a.ints.irr[vector as int] && !irr(events)[vector as int],
        ).map_by(
            |vector: nat| Event { source: IrqSource::Vp { from: v }, vector },
            |e: Event| e.vector,
        ),
    )
}

/// A VP's registers `regs` once hv serves its vLAPIC access `access` with `result`, which the exit
/// reports with `info`: #GP(0) for a fault (`msr_refused`); a read completes with its value; and a
/// write completes, an xAPIC page's MOV past the length that hv decoded (`page_loaded`,
/// `page_stored`). The completion leaves the vLAPIC's registers as they were
/// (`abi::apic::with_vlapic_regs`, as `taken_regs` keeps them across an injection), and a write
/// then sets those that it leaves (`abi::apic::written_regs`), so the vLAPIC holds exactly what
/// `apic_allows` accepted.
pub open spec fn apic_regs(
    regs: Regs,
    access: ApicAccess,
    result: ApicResult,
    info: ExitInfo,
) -> Regs {
    let cr8 = access is Cr8Read || access is Cr8Write;
    let done = match result {
        ApicResult::Fault => msr_refused(regs, info),
        ApicResult::Read { value } => match access {
            ApicAccess::Page { mov, len, .. } => page_loaded(regs, mov, len, value as nat),
            _ => if cr8 {
                cr8_read(regs, value as nat, info)
            } else {
                msr_read(regs, value as nat, info)
            },
        },
        ApicResult::Written { .. } => match access {
            ApicAccess::Page { len, .. } => page_stored(regs, len),
            _ => if cr8 {
                cr8_written(regs, info)
            } else {
                msr_written(regs, info)
            },
        },
    };
    let kept = with_vlapic_regs(done, regs);
    match result {
        ApicResult::Written { apic, base, deadline, count, .. } => written_regs(
            kept,
            apic,
            base,
            deadline,
            count,
        ),
        _ => kept,
    }
}

/// A write's EOI of a level-triggered vector, which the vLAPIC broadcasts (`Effect::EoiBroadcast`).
pub open spec fn eoi_broadcast(result: ApicResult) -> bool {
    result is Written && result->effect is EoiBroadcast
}

/// The pending events `events` of VP `v` once hv serves a vLAPIC access with `result`: a write's
/// (`written_events`). An EOI changes no IRR bit, so an EOI broadcast leaves them as they are, as
/// reads and faults do.
pub open spec fn apic_events(events: Set<Event>, result: ApicResult, v: VpRef) -> Set<Event> {
    if result is Written && !eoi_broadcast(result) {
        written_events(events, result->apic, v)
    } else {
        events
    }
}

/// The state after the stage B VP that CPU `cpu` runs makes vLAPIC access `access`, which `exit`
/// reports with `info`, with `result` (`apic_allows`): the VP's registers and events change as
/// `apic_regs` and `apic_events` say. An ICR write changes only the ICR: each delivery of its IPI is
/// its own step (`env::ipi`). An EOI broadcast then ends the run with its message for the VMM, as
/// `halt_stop` returns to the root.
pub open spec fn apic_served(
    s: State,
    cpu: CpuId,
    exit: Exit,
    access: ApicAccess,
    result: ApicResult,
    info: ExitInfo,
) -> State {
    let v = s.running(cpu);
    let vp = s.vp(v);
    let after = Vp {
        regs: apic_regs(vp.regs, access, result, info),
        events: apic_events(vp.events, result, v),
        ..vp
    };
    if eoi_broadcast(result) {
        let root = s.vp(VpRef { partition: ROOT, index: cpu }).regs;
        let len = s.cpus[cpu].mode->vmcall_len;
        halt_stop(s, cpu, after, dispatch_return(root, v, exit, info, after.regs, len))
    } else {
        s.with_vp(v, after)
    }
}

/// hv expires the timer of stage B VP `vp`, which leaves the VP's APIC as `apic`, its deadline as
/// `after`, and its timer's count as `left` (docs/architecture/vlapic.md, "The timer"). It does so
/// before it enters the VP, and before it decides whether a halted VP wakes: at the VP's dispatch,
/// and at a stage B HLT. The timer is due in the mode that it's in, and the vLAPIC takes the LVT
/// timer entry's vector unless the entry is masked (`timer_expires`). An illegal vector's error
/// raises the error interrupt (`local::error_allows`), as hv-vlapic's `expire` and `expire_count`
/// ensure. A vector that becomes pending pends from the VP itself (`written_events`).
pub open spec fn expire(
    pre: State,
    post: State,
    vp: VpRef,
    apic: Apic,
    after: u64,
    left: Count,
) -> bool {
    let x = pre.vp(vp);
    &&& pre.has_vp(vp)
    &&& vp.partition != ROOT
    &&& pre.partitions[vp.partition].apic
    &&& exists|mid: Apic| #[trigger]
        timer_expires(x, mid, after, left) && error_allows(apic_of(x).ints.errors, mid, apic)
    &&& post == pre.with_vp(vp, expired(x, vp, apic, after, left))
}

/// The timer of stage B VP `x` may expire, which takes the VP's APIC to `mid`, before any error
/// interrupt, its deadline to `after`, and its timer's count to `left`:
/// - In TSC-deadline mode, where the timer is armed (hv-hwspec's `timer::due`): it disarms
///   (`timer::expire_allows`). hv found the deadline passed in the guest's TSC, which the model
///   leaves out, so the step may come whenever the timer is armed.
/// - In the one-shot and periodic modes, where a count ended and its interrupt isn't masked
///   (`timer::count_due`): the count goes on or stops (`timer::count_expire_allows`), as of the
///   timer's clock at some value of the host's TSC (`abi::apic::timer_clock`), which the model
///   leaves out too.
pub open spec fn timer_expires(x: Vp, mid: Apic, after: u64, left: Count) -> bool {
    let (a, d, c) = (apic_of(x), deadline(x.regs), count(x.regs));
    ||| {
        &&& exists|tsc: u64| #[trigger] due(a, d, tsc)
        &&& expire_allows(a, d, mid, after)
        &&& left == c
    }
    ||| {
        &&& exists|tsc: u64|
            count_expire_allows(a, c, #[trigger] timer_clock(x.regs, tsc as nat), mid, left)
        &&& after == d
    }
}

/// VP `x`, VP `vp`, once its timer's expiry leaves its APIC as `apic`, its deadline as `after`, and
/// its timer's count as `left` (`expire`): its registers hold them as a write leaves them
/// (`abi::apic::written_regs`), with no instruction to complete, and its events hold the IRR
/// (`written_events`).
pub open spec fn expired(x: Vp, vp: VpRef, apic: Apic, after: u64, left: Count) -> Vp {
    Vp {
        regs: written_regs(x.regs, apic, base(x.regs), after, left),
        events: written_events(x.events, apic, vp),
        ..x
    }
}

/// What CPUID reports to VP `v` in `s`, by leaf and subleaf (`cpuid_result`).
pub open spec fn cpuid_view(s: State, v: VpRef) -> spec_fn(nat, nat) -> (nat, nat, nat, nat) {
    |leaf: nat, subleaf: nat| cpuid_result(s, v, leaf, subleaf)
}

/// The TLFS pending-interruption value (hv-abi's `PendingInterruption`) of the event whose
/// delivery the exit that `info` reports cut short, or 0 if none. `info`'s IDT-vectoring
/// information (Intel SDM Vol. 3C, "Information for VM Exits During Event Delivery") holds it: bit
/// 31 set, the vector in bits 7:0, the interruption type in bits 10:8, which the TLFS value holds
/// in bits 3:1, and an error code (`idt_vectoring_error_code`) if bit 11 is set. hv delivers the
/// event again as it decodes it (hv-vmx's `exits::event`, hv-vp's `vps::regs::spec::interruption`):
/// an external interrupt (type 0) with its vector, an NMI (type 2) as vector 2, a hardware
/// exception (type 3) with its vector and error code, and a software interrupt (type 4) or
/// exception (type 5 for INT1's vector 1, and 6 for the others) with its vector and the
/// instruction's length, which the exit reports, or 0 if that doesn't fit bits 8:5. Types 1 and
/// 7, which the information doesn't use, stand for no event.
pub open spec fn cut_short(info: ExitInfo) -> int {
    use hv_abi_verus::register::pending_interruption as pending;
    let v = info.idt_vectoring_info;
    let vector = field(v, 0, 0x100) as int;
    let kind = field(v, 8, 8);
    let code = field(info.idt_vectoring_error_code, 0, 0x1_0000_0000) as int;
    if field(v, 31, 2) == 0 || kind == 1 || kind == 7 {
        0
    } else if kind == pending::EXTERNAL_INTERRUPT as nat {
        1 + 0x1_0000 * vector
    } else if kind == pending::NMI as nat {
        1 + 2 * pending::NMI as int + 0x1_0000 * NMI_VECTOR as int
    } else if kind == pending::EXCEPTION as nat {
        let error = if field(v, 11, 2) == 1 {
            0x10 + 0x1_0000_0000 * code
        } else {
            0
        };
        1 + 2 * pending::EXCEPTION as int + 0x1_0000 * vector + error
    } else {
        let len = if info.instruction_length <= 15 {
            info.instruction_length as int
        } else {
            0
        };
        let soft = if kind == pending::SOFTWARE_INTERRUPT as nat {
            pending::SOFTWARE_INTERRUPT
        } else if vector == 1 {
            pending::PRIVILEGED_SOFTWARE_EXCEPTION
        } else {
            pending::SOFTWARE_EXCEPTION
        };
        1 + 2 * soft as int + 0x20 * len + 0x1_0000 * vector
    }
}

/// A child VP's registers as hv saves them when the VP's CPU returns to the root after `exit`,
/// which the VMCS reports with `info`, from `regs`, those that the VP ran to the exit with:
/// - an event whose delivery the exit cut short (`cut_short`) becomes the VP's pending
///   interruption, which hv delivers again at the VP's next entry, so the event isn't lost and the
///   VMM sees it, as after an exit that hv handles (`handled::redo`). Its PIC origin, hv's own
///   register, which a child's VP holds (`child_init_state`), stays the PIC's only if the pending
///   interruption was the PIC's, and the exit cut that same interruption short; otherwise it's
///   clear (hv-vp's `child::Pic`);
/// - hv completes a HLT as it completes every instruction that it emulates (`abi::past_vmcall`):
///   RIP past the instruction, whose length `info` reports, no blocking by STI or MOV SS, RFLAGS.RF
///   clear, and the single step that it raises pending, so the VP doesn't execute it again when the
///   VMM dispatches it after a wakeup (§4.6).
///
/// hv-vp's `switch::stage_b::hlt` proves that hv's completion of a HLT (`root::complete`) saves it
/// so, and `switch::stage_b::halted` that hv's run of the HLT is `Exit::StageBHlt` (#2231).
#[verifier::opaque]
pub open spec fn saved(exit: Exit, regs: Regs, info: ExitInfo) -> Regs {
    let kept = handled::redo(regs, info);
    if exit is Hlt {
        past_vmcall(kept, info.instruction_length)
    } else {
        kept
    }
}

/// hv's checks before a VM entry may refuse child VP `v` of state `s`: the platform can't enter the
/// VP in its state (`Platform::enterable`), or the VP has a pending interruption, which the entry
/// was to deliver, and which the checks read too. It's opaque: no theorem reads it, and the proofs
/// that unfold `exit` would split on its halves.
#[verifier::opaque]
pub open spec fn refusable(s: State, v: VpRef) -> bool {
    let vp = s.vp(v);
    ||| !s.platform.enterable.contains((vp.regs, vp.activity))
    ||| field(reg_value(vp.regs, reg(register_name::PENDING_INTERRUPTION)) as nat, 0, 2) == 1
}

/// The child VP on `cpu` stops, and the CPU returns to its root VP, which resumes from
/// DispatchVp with the exit message, past the VMCALL whose length the CPU kept (§4.4, §4.6). hv
/// saves the VP's state (`saved`), except after a yield or a refused entry, which keep the state that
/// hv left, and a triple fault shuts the VP down. Entering the root, the CPU flushes the root's
/// translations if its flushed generation is behind, since a deposit may have run meanwhile.
pub open spec fn to_root(s: State, cpu: CpuId, exit: Exit, info: ExitInfo) -> State {
    let v = s.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    let len = s.cpus[cpu].mode->vmcall_len;
    let activity = if exit is TripleFault {
        Activity::Shutdown
    } else {
        s.vp(v).activity
    };
    let regs = if exit is Yield || exit is EntryRefused {
        s.vp(v).regs
    } else {
        saved(exit, s.vp(v).regs, info)
    };
    let stopped = s.with_vp(
        v,
        Vp { run: RunState::Idle, activity, regs, window: false, ..s.vp(v) },
    );
    let resumed = stopped.with_vp(
        r,
        Vp { regs: dispatch_return(s.vp(r).regs, v, exit, info, regs, len), ..s.vp(r) },
    );
    let back = Cpu { mode: CpuMode::Root, ..s.cpus[cpu] };
    State { cpus: s.cpus.insert(cpu, back.catch_up(ROOT, s.partitions[ROOT].ept_gen)), ..resumed }
}

/// The VP that CPU `cpu` runs, once hv completes its HLT in stage B: past the instruction, as hv
/// saves it after the exit (`saved`), and halted.
pub open spec fn hlt_vp(s: State, cpu: CpuId, info: ExitInfo) -> Vp {
    let v = s.running(cpu);
    Vp { regs: saved(Exit::Hlt, s.vp(v).regs, info), activity: Activity::Halted, ..s.vp(v) }
}

/// Stage B VP `vp` can wake now: it's halted, and its registers hold a delivery that VM entry makes
/// now (`delivery_pending`), or it has an event that it can take now and that its vLAPIC lets
/// through, and no pending interruption. That register's delivery goes first: while the VP can't
/// take it yet, hv's entry plan holds it back and injects none of the VP's events (hv-virt's
/// `event::plan`), so they don't wake the VP. A VP that waits for a SIPI keeps such a delivery
/// until the SIPI's entry, since VM entry injects nothing in wait-for-SIPI, and INIT clears those
/// registers.
pub open spec fn wakes(vp: Vp) -> bool {
    ||| vp.activity is Halted && delivery_pending(vp.regs)
    ||| field(reg_value(vp.regs, reg(register_name::PENDING_INTERRUPTION)) as nat, 0, 2) == 0
        && exists|e: Event| #[trigger]
        vp.events.contains(e) && can_take(vp.regs, vp.activity, e) && delivers(true, vp, e)
}

/// Registers `regs` hold a delivery that the VP's next VM entry makes, before any other event
/// (docs/architecture/vlapic.md, "Injection"): an interruption whose delivery an exit cut short, or
/// that the VMM set (PENDING_INTERRUPTION), once the VP can take it (`interruption_deliverable`),
/// or the exception that the VMM asked for (PENDING_EVENT0), with its pending bit, bit 0, set; or,
/// outside an interrupt shadow, a pending debug exception that VM entry delivers
/// (PENDING_DEBUG_EXCEPTION, `debug_delivered`), such as the single-step trap that hv's completion
/// of an HLT under RFLAGS.TF leaves. Under a shadow (INTERRUPT_STATE bit 0), VM entry may hold the
/// #DB back until the next instruction, as blocking by MOV SS does: hv's backend keeps a shadow by
/// MOV SS where RFLAGS.IF is clear, or where the processor last saved one (hv-vmx's
/// `view::blocking`), so such a debug exception wakes nothing. Once DispatchVp's checks passed, VM
/// entry can make the delivery (`Platform::enterable`).
pub open spec fn delivery_pending(regs: Regs) -> bool {
    ||| interruption_deliverable(regs)
    ||| field(reg_value(regs, reg(register_name::PENDING_EVENT0)) as nat, 0, 2) == 1
    ||| field(reg_value(regs, reg(register_name::INTERRUPT_STATE)) as nat, 0, 2) == 0
        && debug_delivered(
        reg_value(regs, reg(register_name::PENDING_DEBUG_EXCEPTION)) as nat,
        reg_value(regs, reg(register_name::DR7)) as nat,
    )
}

/// Registers `regs` hold a pending interruption (PENDING_INTERRUPTION, with its pending bit, bit
/// 0, set) that VM entry delivers now, since the VP can take it, as hv-virt's
/// `Interruptibility::can_take` decides for hv's delivery to redo and `can_take` does for events:
/// an external interrupt (TLFS type 0, in bits 3:1) once RFLAGS.IF is set, and an NMI (type 2) once
/// NMIs aren't masked (INTERRUPT_STATE bit 1), each outside an interrupt shadow; an exception, or a
/// software interrupt or exception, whatever these say. VM entry rejects the injection of anything
/// else (VMX), so hv's entry plan holds such a delivery back until the VP can take it.
pub open spec fn interruption_deliverable(regs: Regs) -> bool {
    let pending = reg_value(regs, reg(register_name::PENDING_INTERRUPTION)) as nat;
    let state = reg_value(regs, reg(register_name::INTERRUPT_STATE)) as nat;
    let rflags = reg_value(regs, reg(register_name::RFLAGS)) as nat;
    let kind = field(pending, 1, 8);
    let external = hv_abi_verus::register::pending_interruption::EXTERNAL_INTERRUPT as nat;
    let nmi = hv_abi_verus::register::pending_interruption::NMI as nat;
    &&& field(pending, 0, 2) == 1
    &&& kind == external ==> field(state, INTERRUPT_SHADOW_BIT, 2) == 0 && field(
        rflags,
        RFLAGS_IF_BIT,
        2,
    ) == 1
    &&& kind == nmi ==> field(state, INTERRUPT_SHADOW_BIT, 2) == 0 && field(
        state,
        NMI_MASKED_BIT,
        2,
    ) == 0
}

/// Pending debug exceptions `pending`, in hv-abi's `PendingDebugException` format, that VM entry
/// delivers as a #DB under DR7 `dr7`: a single step (bit 4), or a breakpoint among bits 3:0 that
/// DR7 enables, locally or globally (its bit 2i or 2i + 1), as VMX's pending debug exceptions need
/// (SDM Vol. 3C, 29.7.3). A breakpoint that DR7 doesn't enable stays pending without waking the
/// VP.
pub open spec fn debug_delivered(pending: nat, dr7: nat) -> bool {
    ||| field(pending, 4, 2) == 1
    ||| field(pending, 0, 2) == 1 && field(dr7, 0, 4) != 0
    ||| field(pending, 1, 2) == 1 && field(dr7, 2, 4) != 0
    ||| field(pending, 2, 2) == 1 && field(dr7, 4, 4) != 0
    ||| field(pending, 3, 2) == 1 && field(dr7, 6, 4) != 0
}

/// Stage B VP `vp`'s interrupt window would open for its VMM's PIC: the VMM asked for the window,
/// no pending interruption holds the VP's events back (`wakes`), and the VP could take the PIC's
/// interrupt now (`can_take`, `accepts_pic`), whatever its vector, since the TPR doesn't hold the
/// PIC back. hv-vp's run keeps the VMM's windows closed while it holds a delivery back too.
pub open spec fn window_opens(vp: Vp) -> bool {
    &&& vp.window
    &&& field(reg_value(vp.regs, reg(register_name::PENDING_INTERRUPTION)) as nat, 0, 2) == 0
    &&& can_take(vp.regs, vp.activity, Event { source: IrqSource::Pic, vector: 0x20 })
    &&& accepts_pic(vp)
}

/// Stage B VP `vp` has a latched INIT or SIPI (`is_init`, `is_sipi`), which its next dispatch
/// applies (`hypercall::vp::apply_latches`). Another event above the interrupt vectors, which no
/// dispatch would consume, isn't one.
pub open spec fn latched(vp: Vp) -> bool {
    exists|e: Event| #[trigger] vp.events.contains(e) && (is_init(e) || is_sipi(e))
}

/// What hv does with stage B VP `vp`, halted or waiting for a SIPI, when it would enter it
/// (`Halt`): a latched INIT or SIPI ends the run `interrupted`, so that the next dispatch applies
/// it; otherwise the VP wakes if a delivery or an event waits for it (`wakes`), ahead of the
/// window, and otherwise its dispatch ends with the window's exit if that window would open, or
/// `halted`. It's opaque, since it reads the whole vLAPIC, and DispatchVp's output would bring that
/// into every proof that unfolds the calls' outputs.
#[verifier::opaque]
pub open spec fn halt_decision(vp: Vp) -> Halt {
    if latched(vp) {
        Halt::Interrupt
    } else if wakes(vp) {
        Halt::Wake
    } else if window_opens(vp) {
        Halt::Window
    } else {
        Halt::Sleep
    }
}

/// The state after stage B's HLT on `cpu` with `decision` (`hlt_vp`): the VP stays on its CPU,
/// which enters it again active, for the delivery or the injection that wakes it, or the CPU
/// returns to the root, past the VMCALL that the CPU kept (`halt_stop`): `interrupted` for a latch,
/// as hv's own returns do (`Exit::Yield`), or with the window's exit, or `halted`.
pub open spec fn after_halt(s: State, cpu: CpuId, decision: Halt, info: ExitInfo) -> State {
    let v = s.running(cpu);
    let root = s.vp(VpRef { partition: ROOT, index: cpu }).regs;
    let h = hlt_vp(s, cpu, info);
    let len = s.cpus[cpu].mode->vmcall_len;
    match decision {
        Halt::Interrupt => halt_stop(
            s,
            cpu,
            h,
            dispatch_return(root, v, Exit::Yield, info, h.regs, len),
        ),
        Halt::Wake => s.with_vp(v, Vp { activity: Activity::Active, ..h }),
        Halt::Window => halt_stop(
            s,
            cpu,
            h,
            dispatch_return(root, v, Exit::Deliverable, info, h.regs, len),
        ),
        Halt::Sleep => halt_stop(s, cpu, h, halted_return(root, len)),
    }
}

/// The child VP on `cpu` stops as `vp`, idle, and the CPU returns to its root VP, whose registers
/// become `root`, flushing the root's translations if its flushed generation is behind, as
/// `to_root` does.
pub open spec fn halt_stop(s: State, cpu: CpuId, vp: Vp, root: Regs) -> State {
    let v = s.running(cpu);
    let r = VpRef { partition: ROOT, index: cpu };
    let stopped = s.with_vp(v, Vp { run: RunState::Idle, window: false, ..vp });
    let resumed = stopped.with_vp(r, Vp { regs: root, ..s.vp(r) });
    let back = Cpu { mode: CpuMode::Root, ..s.cpus[cpu] };
    State { cpus: s.cpus.insert(cpu, back.catch_up(ROOT, s.partitions[ROOT].ept_gen)), ..resumed }
}

/// The root VP's registers once DispatchVp returns `halted` (`abi::halted_return`), past its
/// VMCALL, `len` bytes long. The VP's deadline goes to the run page, which the model leaves out.
#[verifier::opaque]
pub open spec fn halted_return(root: Regs, len: nat) -> Regs {
    crate::abi::halted_return(root, len)
}

/// hv injects a pending event into the VP that CPU `cpu` runs, as hv enters the VP or at an
/// interrupt or NMI window (§4.6): of the pending events that the VP can take now, one that comes
/// first in hv's order (`first`). The injection takes every pending event in the event's slot,
/// from whatever source, as an IRR bit, the pending NMI, or the run page's PIC vector stands for
/// them all, and the other events stay pending (`untaken`). In stage B, the vLAPIC must let the
/// event through (`delivers`), and the injection of its vector moves that vector into its ISR
/// (`taken_regs`). In stage A, a child's fixed interrupt must be above the VP's CR8 (`above_cr8`).
/// `first` doesn't ask that of the events that outrank `e`: all but the PIC's, which hv leaves no
/// stage A child, are above CR8 whenever `e` is (`proofs::lemma_outranks_above_cr8`), so one that
/// CR8 holds back never holds back one that it doesn't. A halted VP wakes: it's active once it
/// takes the event.
pub open spec fn inject(pre: State, post: State, cpu: CpuId, e: Event) -> bool {
    let v = pre.running(cpu);
    let apic = pre.partitions[v.partition].apic;
    &&& pre.cpus.contains_key(cpu)
    &&& pre.vp(v).events.contains(e)
    &&& can_take(pre.vp(v).regs, pre.vp(v).activity, e)
    &&& delivers(apic, pre.vp(v), e)
    &&& v.partition != ROOT && !apic ==> above_cr8(pre.vp(v).regs, e)
    &&& first(apic, pre.vp(v), e)
    &&& post == pre.with_vp(
        v,
        Vp {
            regs: taken_regs(apic, pre.vp(v), e),
            activity: Activity::Active,
            events: untaken(pre.vp(v).events, e),
            ..pre.vp(v)
        },
    )
}

/// Whether hv may inject event `e` into VP `vp` now, as far as the VP's vLAPIC is concerned, in a
/// partition whose APICs hv keeps if `apic` (stage B, docs/abi.md): the PIC's interrupt only while
/// the vLAPIC accepts the PIC's interrupts (`accepts_pic`), and the vLAPIC's own interrupt only as
/// the vector that it dispatches, its highest pending one above its processor priority (hv-hwspec's
/// `lapic::pending`). An NMI waits only for the VP (`can_take`), and so does every event in stage A,
/// where the VMM keeps the APIC, but for a child's CR8 (`above_cr8`).
pub open spec fn delivers(apic: bool, vp: Vp, e: Event) -> bool {
    if !apic || e.vector == NMI_VECTOR {
        true
    } else if e.source is Pic {
        accepts_pic(vp)
    } else {
        e.vector < 256 && hv_hwspec::lapic::pending(crate::abi::apic::lapic_of(vp)) == Some(
            e.vector as u8,
        )
    }
}

/// CR8 of a VP with registers `regs`: its task-priority class.
pub open spec fn cr8(regs: Regs) -> int {
    reg_value(regs, reg(register_name::CR8))
}

/// CR8 lets a VP with registers `regs` take event `e`, as the processor's APIC decides for its own
/// interrupts (SDM Vol. 3A §13.8.3.1): a fixed interrupt while CR8 is below its vector's class, the
/// vector's bits 7:4, and an NMI always. hv decides so for a child in stage A, whose VMM keeps the
/// APIC while hv holds the events that wait for the VP (`inject`). In stage B the vLAPIC decides
/// (`delivers`), and the root's interrupts are those that its physical APIC let through. It's
/// opaque, since only the proofs about hv's plan of an entry read it.
#[verifier::opaque]
pub open spec fn above_cr8(regs: Regs, e: Event) -> bool {
    e.vector == NMI_VECTOR || cr8(regs) < e.vector / 16
}

/// The vLAPIC of VP `vp` accepts the PIC's interrupts: LINT0's LVT entry passes an ExtINT, or the
/// APIC is globally disabled (hv-hwspec's `lint_allows`, as hv-vlapic's `accepts_pic` decides).
pub open spec fn accepts_pic(vp: Vp) -> bool {
    let a = crate::abi::apic::apic_of(vp);
    hv_hwspec::lapic::local::lint_allows(
        a,
        crate::abi::apic::mode(vp.regs),
        hv_hwspec::lapic::local::Pin::Lint0,
        a,
        Some(hv_hwspec::lapic::local::Signal::ExtInt),
    )
}

/// VP `vp`'s registers once hv injects event `e` into it (`injected`). In stage B (`apic`), the
/// vLAPIC's registers are its own: an injection keeps them as they were (`apic::with_vlapic_regs`),
/// but that of the vLAPIC's vector, which moves the vector into its ISR, as the processor's
/// dispatch does (hv-hwspec's `lapic::dispatch`); the IRR is the events', which `untaken` drops.
pub open spec fn taken_regs(apic: bool, vp: Vp, e: Event) -> Regs {
    let regs = injected(vp.regs, e);
    if apic {
        let kept = crate::abi::apic::with_vlapic_regs(regs, vp.regs);
        if e.vector != NMI_VECTOR && !(e.source is Pic) {
            let l = hv_hwspec::lapic::dispatch(crate::abi::apic::lapic_of(vp), e.vector as u8);
            kept.union_prefer_right(crate::abi::apic::isr_regs(l.isr))
        } else {
            kept
        }
    } else {
        regs
    }
}

/// The events of `events` that stay pending once hv injects `e`: those outside `e`'s slot. hv
/// keeps a VP's pending events per vector, so injecting a vector takes all of its events at once,
/// but the PIC's vector is apart from the vLAPIC's (`IrqSource::Pic`), so injecting either one
/// leaves the other's events of the same vector pending.
pub open spec fn untaken(events: Set<Event>, e: Event) -> Set<Event> {
    events.filter(|f: Event| f.vector != e.vector || (f.source is Pic) != (e.source is Pic))
}

/// hv puts event `e` back among the pending events of the VP that CPU `cpu` runs: an NMI or an
/// interrupt that hv took (`inject`), and that an exit's handling displaces before the guest ran
/// any of its handler. The event waited as the VP's delivery to redo, or its delivery was the one
/// that the exit cut short, and a delivery that goes first takes its place: the guest's own
/// software interrupt or fault that the exit cut short, or an exception that hv reflects or raises
/// (hv-vp's `keep` and `reassert`, and the root's exit loop for the NMIs and external interrupts
/// that hv owes the root). The step comes right before that exit's, while the VP still runs on
/// `cpu`. The event is still owed, so it pends again, from a source that the VP may have: hv pends
/// a stage B VP's as the VMM's, since the injection took every event of its slot. If an event of
/// its slot is pending already, the next injection takes both (`untaken`): one delivery for two
/// requests, as an IRR bit coalesces them, and the guest, which got none for the first, sees at
/// least one.
/// The step changes no register but the vLAPIC's ISR (`untaken_regs`): the VP's pending
/// interruption is the exit's to set (`saved`, `handled_effect`). The PIC's event goes back only as
/// the VP's only one, with an external interrupt's vector (`pic_lone`), as DispatchVp's input leaves
/// it (`hypercall::vp::input_events`): a stage B VP's run gives the PIC's vector back to the run
/// page, which holds one vector, only when that holds none or the same one (hv-vp's
/// `Pic::handled`).
pub open spec fn untake(pre: State, post: State, cpu: CpuId, e: Event) -> bool {
    let v = pre.running(cpu);
    &&& pre.cpus.contains_key(cpu)
    &&& pre.permitted_source(v, e.source)
    &&& e.source is Pic ==> pic_lone(pre.vp(v).events.insert(e), e)
    &&& post == pre.with_vp(
        v,
        Vp {
            regs: untaken_regs(pre.partitions[v.partition].apic, pre.vp(v), e),
            events: pre.vp(v).events.insert(e),
            ..pre.vp(v)
        },
    )
}

/// VP `vp`'s registers once hv puts event `e` back (`untake`). In stage B (`apic`), a vLAPIC vector
/// leaves the ISR, which undoes its injection's dispatch (`taken_regs`) as hv-vlapic's `undispatch`
/// does; the events, which are the IRR, hold it again. Its ISR bit may be clear already, if guest
/// code ended the highest vector's service with an EOI while the event waited. NMIs and the PIC's
/// vectors have no ISR bit, nor has a vector past the APIC's 256, which no injection dispatched
/// (`delivers`), and in stage A the VMM keeps the APIC, so the registers stay as they are.
pub open spec fn untaken_regs(apic: bool, vp: Vp, e: Event) -> Regs {
    if apic && e.vector != NMI_VECTOR && !(e.source is Pic) && e.vector < 256 {
        let l = crate::abi::apic::lapic_of(vp);
        vp.regs.union_prefer_right(crate::abi::apic::isr_regs(l.isr.update(e.vector as int, false)))
    } else {
        vp.regs
    }
}

/// Event `f` comes before `e` in the order in which hv injects a VP's pending events, the ABI's:
/// an NMI (vector 2) first, then the PIC's interrupt (stage B, as KVM orders them), then the
/// other fixed interrupts by vector, the highest first. The model doesn't bound vectors, so the
/// NMI test comes before any vectors are compared: no vector outranks an NMI.
pub open spec fn outranks(f: Event, e: Event) -> bool {
    if e.vector == 2 {
        false
    } else if f.vector == 2 {
        true
    } else if e.source is Pic {
        false
    } else {
        f.source is Pic || f.vector > e.vector
    }
}

/// No event pending at VP `vp` that it can take now, and that its vLAPIC lets through in stage B
/// (`apic`, `delivers`), outranks `e`.
pub open spec fn first(apic: bool, vp: Vp, e: Event) -> bool {
    forall|f: Event| #[trigger]
        vp.events.contains(f) && can_take(vp.regs, vp.activity, f) && delivers(apic, vp, f)
            ==> !outranks(f, e)
}

} // verus!
