// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The SVM instructions that hv runs guests with (AMD64 APM Vol. 2, Chapter 15): VMRUN, which the
//! entry trampoline executes between a VMLOAD of the guest's state and a VMLOAD of hv's; VMSAVE,
//! which stores hv's state in each CPU's host VMCB for those VMLOADs; and CLGI, with which the run
//! path holds NMIs back from before it takes the CPU's TLB flush request until VMRUN.
//!
//! Unlike VMX's, these instructions report no failure in RFLAGS. A VMRUN that fails its consistency
//! checks exits at once with the exit code VMEXIT_INVALID (§15.5.1), and an instruction executed
//! with EFER.SVME clear, or with an address that it rejects, raises #UD or #GP, which hv treats as
//! fatal.
//!
//! The wrappers are in [`crate::hardware`], with every other privileged instruction's and the model
//! of what each one does. They take the hardware's token, which `hardware::machine` keeps in an
//! atomic invariant: hv executes them through its `Core`s and `Handle`, which keep the isolation
//! theorems that `hardware::State::inv` states at each one. Only the files that docs/TRUSTED.md
//! lists may use `vmrun_guest` ("Restricted names").

use core::sync::atomic::AtomicBool;
use vstd::prelude::*;

verus! {

/// What a VMRUN through the trampoline did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    /// The guest ran until its next #VMEXIT, or VMRUN's checks failed (VMEXIT_INVALID).
    Exited,
    /// The gate wasn't 0, so hv didn't enter the guest.
    Gated,
}

/// A guest's general-purpose registers by number: RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, and R8
/// to R15. The trampoline loads them before VMRUN and saves them after #VMEXIT, except RAX and
/// RSP, which the VMCB's state-save area holds, and whose entries here it leaves alone.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Gprs {
    pub regs: [u64; 16],
}

/// What `vmrun_guest` does around a guest's run beside switching its general-purpose registers and
/// the state that VMLOAD and VMSAVE move: the mitigations of speculative-execution attacks across
/// VMRUN and #VMEXIT that hv chose for the processor and the guest, and the guest's IA32_DEBUGCTL.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Switch {
    /// The guest's IA32_SPEC_CTRL, with `spec_ctrl`: the entry loads it unless it's hv's, and the
    /// exit saves the guest's value here.
    pub guest_spec_ctrl: u64,
    /// hv's IA32_SPEC_CTRL, with `spec_ctrl`, which the processor holds whenever hv runs: the exit
    /// loads it.
    pub host_spec_ctrl: u64,
    /// The guest's IA32_DEBUGCTL, with `debugctl`: the entry loads it, and the exit saves the
    /// guest's value here and loads hv's, 0, back. The guest's writes to the MSR exit, so only its
    /// #DBs change the value: a delivered #DB, an injected one included, clears BTF (APM Vol. 2
    /// §13.1.6.2, §15.20). §15.12.2 is silent on the MSR for a #DB that hv intercepts, but none runs
    /// with BTF loaded: the root intercepts #DB only while hv's own single step is armed, which
    /// loads BTF clear and so switches nothing, and a child's value is 0.
    pub guest_debugctl: u64,
    /// The selector that VERW checks, with `verw`: one of hv's GDT's. The trampoline clears its
    /// table indicator, since VERW runs with the guest's LDTR loaded. Any GDT selector works, and a
    /// writable data segment's is the fastest.
    pub verw_selector: u16,
    /// Switch IA32_SPEC_CTRL between the guest's value and hv's.
    pub spec_ctrl: bool,
    /// Switch IA32_DEBUGCTL between the guest's value and hv's, 0, where the guest's isn't 0.
    pub debugctl: bool,
    /// Before the entry, divide 0 by 1, so that the guest's first division can't return a quotient
    /// of hv's (AMD's DIV0 erratum).
    pub clear_divider: bool,
    /// Last before the entry, overwrite the processor's buffers (VERW with a memory operand).
    pub verw: bool,
    /// After the exit, last, after the IBPB, fill the return stack buffer with 32 entries that lead
    /// to speculation barriers.
    pub fill_rsb: bool,
    /// After the exit, flush the indirect branch predictors (IBPB, through IA32_PRED_CMD).
    pub ibpb: bool,
}

/// A CPU's self-kick, which makes a guest exit as soon as VMRUN has entered it, once VMRUN has
/// delivered the event that it injects (docs/architecture/svm-events-and-paging.md, "Events
/// without virtual NMIs"). It's a kick like any other CPU's: `flag` is the CPU's kick flag, which
/// tells hv's NMI handler that the NMI is a kick, and `apic_id` is the CPU's own x2APIC ID, which
/// the trampoline sends the NMI to if the flag was clear.
#[repr(C)]
pub struct Kick<'a> {
    pub flag: &'a AtomicBool,
    pub apic_id: u32,
}

} // verus!
