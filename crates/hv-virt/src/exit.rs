// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Exits, normalized across backends, and where hv routes them
//! (docs/architecture/exits-and-interrupts.md). These are hv's own exit reasons; the exit
//! messages that hv sends a child's VMM use the TLFS layouts instead (hv-abi).

use vstd::prelude::*;

use crate::event::Injection;
use crate::nested::Rights;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// Why a guest exited.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    /// A physical interrupt arrived; it stays pending at the CPU (no acknowledge-on-exit).
    ExternalInterrupt,
    /// An NMI arrived: one of hv's kicks, or one for the root.
    Nmi,
    /// The guest can take the interrupt, or the NMI, that waited for this window.
    InterruptWindow,
    NmiWindow,
    /// The guest timer expired.
    TimerExpired,
    /// A native INIT signal. hv's own INITs and SIPIs are signals of its ICR emulation.
    Init,
    /// The guest triple-faulted (SVM: shutdown).
    TripleFault,
    /// An exception that hv intercepts: its vector, its error code if it pushes one, and the
    /// payload that delivering it records, which the exit leaves out (`reflect`): for #DB, the
    /// debug conditions, active high, in the layout of VMX's pending debug exceptions; for #PF,
    /// the faulting address, for CR2; 0 otherwise. `software` marks INT1, INT3, and INTO, which
    /// exit on the instruction itself, with neither an error code nor a payload.
    Exception { vector: u8, error_code: Option<u32>, payload: u64, software: bool },
    /// A machine check (crash diagnostics, option A, provisional): an exception exit with vector
    /// 18, which every child intercepts (`caps::CHILD_EXCEPTIONS`), or, with `entry`, one that
    /// failed the VM entry, at the root too (VMX: basic exit reason 41, after which the VMCS keeps
    /// its launch state, §29.8; SVM: none). A failed entry runs nothing, as a gated one doesn't:
    /// `ExitInfo::interrupted` holds the injection that the entry would have made.
    MachineCheck { entry: bool },
    Cpuid,
    Hlt,
    Mwait,
    Monitor,
    Pause,
    Invd,
    /// WBINVD or WBNOINVD.
    Wbinvd,
    /// RDPMC, which hv intercepts for every child (`Intercepts::child_safe`): the PMU is hidden
    /// from children, so hv injects #GP.
    Rdpmc,
    Xsetbv,
    /// GETSEC (VMX only; SVM's SKINIT is a virtualization instruction).
    Getsec,
    /// A virtualization instruction other than the hypercall instruction, or another instruction
    /// that hv hides and refuses the same way (SVM: RDPRU, which reads APERF and MPERF at any CPL,
    /// past the MSR policy; VMX: ENCLS, where the processor lets hv intercept it): hv injects #UD.
    VirtInstruction,
    /// VMCALL (SVM: VMMCALL).
    Hypercall,
    CrAccess { cr: u8, op: CrOp },
    Msr { msr: u32, write: bool },
    /// Port I/O of `size` bytes (1, 2, or 4).
    PortIo { port: u16, size: u8, write: bool, string: bool, rep: bool },
    /// A guest-physical access that the nested tables don't allow (VMX: EPT violation; SVM:
    /// nested page fault), with the guest-linear address behind it if the backend reports one.
    /// `final_translation` says that `gpa` is the access's own address, the final translation of
    /// a linear address, rather than a guest paging-structure entry that translating one read, or
    /// an access without a linear address (VMX: the qualification's bits 7 and 8; SVM: EXITINFO1
    /// bit 32). Only such a fault is the guest's data access or instruction fetch at `gpa`.
    /// `reserved` says that the processor reports a reserved bit (SVM: EXITINFO1 bit 3): one that
    /// an entry of the nested tables sets, or one of an address that it refuses, which only the
    /// tables tell (hv-paging's `npt::fault`).
    NestedFault {
        gpa: u64,
        access: Rights,
        linear: Option<Linear>,
        final_translation: bool,
        reserved: bool,
    },
    /// A malformed nested paging structure (VMX: EPT misconfiguration, which no address causes).
    NestedMisconfig { gpa: u64 },
    /// The processor's gate held the entry back (`Processor::enter`): the guest didn't run, and
    /// `ExitInfo::interrupted` holds the injection that the entry would have made. hv has work
    /// for the CPU first, such as a kick whose NMI arrived while the CPU was in hv.
    Gated,
    /// An exit that hv never enables, by the backend's reason code.
    Unsupported { reason: u32 },
}

/// The guest-linear address behind a nested fault, which the VMM's exit message carries, so that
/// its instruction emulator needn't walk the guest's page tables for that access (hv-abi's memory
/// intercepts). VMX reports it when the exit qualification's bit 7 is set; SVM's nested page
/// faults don't report one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Linear {
    pub addr: u64,
    /// The fault's guest-physical address is the translation of `addr`, rather than a guest
    /// paging-structure entry that translating it accessed (VMX: the qualification's bit 8).
    pub translated: bool,
}

/// The operation of a control-register access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CrOp {
    /// MOV to the register from general register `gpr` (0 RAX, 1 RCX, …, 15 R15).
    Write { gpr: u8 },
    /// MOV from the register to general register `gpr`.
    Read { gpr: u8 },
    /// CLTS (CR0).
    Clts,
    /// LMSW with this source operand (CR0).
    Lmsw { source: u16 },
}

/// An exit that a backend gave up, on which hv acts all the same (`Processor::given_up`). `enter`
/// reports an unsupported exit in its place. No other exit needs more than that: a physical
/// interrupt stays pending, hv drops an INIT's exit (`route`), and hv's proofs rule out the exit of
/// a malformed nested table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GivenUp {
    /// An NMI's exit that consumed the NMI: hv's NMI handler still has to take it, as after
    /// `Exit::Nmi`.
    Nmi,
    /// A machine check's exit: hv stops, as after `Exit::MachineCheck`. The state that such an exit
    /// saved is the likeliest to be bad.
    MachineCheck,
}

/// An exit and what the backend saved with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitInfo {
    pub exit: Exit,
    /// The length of the instruction that exited, which hv skips when it completes it. For an exit
    /// that cut a software event's delivery short (`interrupted`) instead, it's that event's
    /// (`event::spec::cut_len`), which hv-spec's report of the exit holds (`ExitInfo::reports`).
    pub insn_len: u8,
    /// The event whose delivery the exit interrupted, which hv redelivers (`event::plan`): some
    /// exactly when the exit interrupted a delivery (VMX: the IDT-vectoring information is valid;
    /// SVM: EXITINTINFO is). After it reflects an exception whose exit interrupted a delivery,
    /// hv returns a child's CPU to the root (`reflect::reflection`).
    pub interrupted: Option<Injection>,
    /// The backend's raw exit reason, which hv counts in its exit statistics: VMX's exit-reason
    /// field, with bit 31 for a failed entry; SVM's exit code; 0 for an exit that never reached
    /// the processor (`Exit::Gated`).
    pub reason: u32,
}

/// The most exits of a child's VP in a row that hv handles itself in one dispatch: then it returns
/// the CPU to the root, with DispatchVp's interrupted outcome, and the root dispatches the VP
/// again (owner decision, 2026-12-02). Beside the return after an exception that interrupted a
/// delivery (`reflect::reflection`), this bounds the time that a child can keep a CPU in hv, with
/// its interrupts off, whatever loop of exits the child finds.
pub const HANDLED_LIMIT: u32 = 64;

/// What hv does with an exit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Disposition {
    /// hv handles it from the VP's own state and its partition's policy, then re-enters, unless
    /// it returns a child's CPU to the root (`HANDLED_LIMIT`, `reflect::reflection`). A stage B
    /// child's HLT is handled too, and hv never enters the halted VP: as hv decides (hv-spec's
    /// `halt_decision`), Wake re-enters it active, with the event that wakes it, and Window and
    /// Sleep end the run, with the window's exit or `halted` (hv-spec's `after_halt`). An EOI
    /// broadcast also ends the run, after hv completes the APIC write (`apic_served`).
    Handle,
    /// hv injects its own events that wait (`event::plan`), then re-enters, unless it returns a
    /// child's CPU to the root (`HANDLED_LIMIT`).
    Deliver,
    /// hv serves its mailbox and pends an NMI that no request explains for the root, then
    /// re-enters, unless it returns a child's CPU to the root (`HANDLED_LIMIT`, at a second NMI's
    /// exit in a row, or for what hv then finds, hv-vp's `child::run`). At the root, an entry that
    /// the gate held back (`Exit::Gated`) is a kick that came before the entry: hv serves its
    /// mailbox and enters again.
    Nmi,
    /// The CPU returns to the root: to take a physical interrupt or, as the child's VMM, to handle
    /// the exit, or to inject the event for which it asked for a window. After an entry that the
    /// gate held back, the root dispatches the VP again (DispatchVp's interrupted outcome).
    ToRoot,
    /// The root's hypercall: hv's dispatcher runs it, or injects #UD if the root's user mode
    /// issued it.
    Hypercall,
    /// hv ignores it and re-enters, unless it returns a child's CPU to the root
    /// (`HANDLED_LIMIT`).
    Drop,
    /// hv resets the platform: the root failed, or a child took a machine check, which hv reports
    /// first, or hv's tables failed, which the proofs rule out.
    Reset,
}

/// Where hv routes `exit` of a root VP (`root`) or a child VP. `covered` tells whether the
/// partition's MSR policy or stage B vLAPIC covers an MSR exit's MSR, `vmm_window` whether the
/// window is one that the child's VMM asked for (stage A), with no event of hv's own waiting for
/// it: the VMM owns its events, so the window goes to the VMM, `refused` whether a child's VMCALL
/// is one that the TLFS refuses while hv keeps the partition's hypercall page, which hv refuses
/// itself with #UD (hv-spec's `Exit::VmcallRefused`), and `vlapic` whether the child's partition
/// is in stage B, where hv keeps the child's halts (docs/architecture/vlapic.md), so its HLT stays
/// in hv. A machine check follows option A of crash diagnostics (provisional): the root takes its
/// own, which hv injects as #MC (`reflect::reflection`), and a child's ends in hv's report and a
/// reset, never at a VMM.
pub open spec fn spec_route(
    exit: Exit,
    root: bool,
    covered: bool,
    vmm_window: bool,
    refused: bool,
    vlapic: bool,
) -> Disposition {
    match (exit, root) {
        (Exit::InterruptWindow, false) if vmm_window => Disposition::ToRoot,
        (Exit::NmiWindow, false) if vmm_window => Disposition::ToRoot,
        (Exit::InterruptWindow | Exit::NmiWindow | Exit::TimerExpired, _) => Disposition::Deliver,
        (Exit::Init, _) => Disposition::Drop,
        (Exit::NestedMisconfig { .. }, _) => Disposition::Reset,
        (Exit::MachineCheck { .. }, true) => Disposition::Handle,
        (Exit::MachineCheck { .. }, false) => Disposition::Reset,
        (Exit::ExternalInterrupt, true) => Disposition::Drop,
        (Exit::Nmi, _) | (Exit::Gated, true) => Disposition::Nmi,
        (Exit::Hypercall, true) => Disposition::Hypercall,
        (Exit::TripleFault | Exit::Unsupported { .. }, true) => Disposition::Reset,
        (Exit::Msr { .. }, false) if !covered => Disposition::ToRoot,
        (Exit::Hypercall, false) if refused => Disposition::Handle,
        (Exit::Hlt, false) if vlapic => Disposition::Handle,
        (
            Exit::ExternalInterrupt
            | Exit::Hypercall
            | Exit::TripleFault
            | Exit::Unsupported { .. }
            | Exit::Hlt
            | Exit::PortIo { .. }
            | Exit::NestedFault { .. }
            | Exit::Gated,
            false,
        ) => Disposition::ToRoot,
        _ => Disposition::Handle,
    }
}

#[verifier::when_used_as_spec(spec_route)]
pub fn route(
    exit: Exit,
    root: bool,
    covered: bool,
    vmm_window: bool,
    refused: bool,
    vlapic: bool,
) -> (d: Disposition)
    ensures
        d == route(exit, root, covered, vmm_window, refused, vlapic),
{
    match (exit, root) {
        (Exit::InterruptWindow, false) if vmm_window => Disposition::ToRoot,
        (Exit::NmiWindow, false) if vmm_window => Disposition::ToRoot,
        (Exit::InterruptWindow | Exit::NmiWindow | Exit::TimerExpired, _) => Disposition::Deliver,
        (Exit::Init, _) => Disposition::Drop,
        (Exit::NestedMisconfig { .. }, _) => Disposition::Reset,
        (Exit::MachineCheck { .. }, true) => Disposition::Handle,
        (Exit::MachineCheck { .. }, false) => Disposition::Reset,
        (Exit::ExternalInterrupt, true) => Disposition::Drop,
        (Exit::Nmi, _) | (Exit::Gated, true) => Disposition::Nmi,
        (Exit::Hypercall, true) => Disposition::Hypercall,
        (Exit::TripleFault | Exit::Unsupported { .. }, true) => Disposition::Reset,
        (Exit::Msr { .. }, false) if !covered => Disposition::ToRoot,
        (Exit::Hypercall, false) if refused => Disposition::Handle,
        (Exit::Hlt, false) if vlapic => Disposition::Handle,
        (
            Exit::ExternalInterrupt
            | Exit::Hypercall
            | Exit::TripleFault
            | Exit::Unsupported { .. }
            | Exit::Hlt
            | Exit::PortIo { .. }
            | Exit::NestedFault { .. }
            | Exit::Gated,
            false,
        ) => Disposition::ToRoot,
        _ => Disposition::Handle,
    }
}

} // verus!
