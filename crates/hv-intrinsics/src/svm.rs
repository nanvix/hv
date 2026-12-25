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

use core::arch::{asm, naked_asm};
use core::mem::offset_of;
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicU32};
use vstd::prelude::*;

/// The MSRs that the trampoline writes: IA32_SPEC_CTRL; IA32_PRED_CMD, whose bit 0 (IBPB) flushes
/// the indirect branch predictors; IA32_DEBUGCTL; and the x2APIC's interrupt command register
/// (ICR).
const IA32_SPEC_CTRL: u32 = 0x48;
const IA32_PRED_CMD: u32 = 0x49;
const IA32_DEBUGCTL: u32 = 0x1d9;
const X2APIC_ICR: u32 = 0x830;

/// The low half of an ICR value that sends an NMI (delivery mode 100b, bits 10:8) to the x2APIC ID
/// in the high half, in physical destination mode and without a shorthand.
const ICR_NMI: u32 = 0x400;

/// A selector's table indicator (bit 2), which picks the LDT over the GDT.
const SELECTOR_TI: u32 = 1 << 2;

// The trampoline addresses register n of `Gprs` as `[reg + 8 * n]`: the registers are its only
// field, in register-number order.
const _: () = assert!(core::mem::size_of::<Gprs>() == 16 * 8 && offset_of!(Gprs, regs) == 0);

verus! {

/// Runs the guest of the VMCB at physical address `vmcb` until its next #VMEXIT, unless the gate at
/// `gate` isn't 0 (a null `gate` is no gate), with the mitigations that `switch` turns on, and
/// with the self-kick at `kick`, if it isn't null. Returns 0 after the #VMEXIT and 1 for a gate
/// that isn't 0. It keeps `gprs`, `vmcb`, `host`, `switch`, and the selector for VERW in a frame
/// at RSP, which VMRUN saves in the host save area and #VMEXIT restores, with RAX, which holds
/// `vmcb` then; the other general-purpose registers come back with the guest's values. The labels
/// avoid the digits 0 and 1, which Intel syntax reads as binary in `1b`-style references.
///
/// With GIF clear (CLGI), NMIs, interrupts, INIT, and SMIs wait (§15.17, Table 15-10), so nothing
/// interrupts the trampoline from the gate's check to the end, and a kick that comes after the
/// check makes the guest exit as soon as VMRUN has entered it. In order, it:
/// - checks the gate, and doesn't enter if it isn't 0;
/// - with `kick`, kicks the CPU itself as another CPU would: it sets the CPU's kick flag, and if
///   the flag was clear, sends an NMI to the CPU's own x2APIC ID, which waits until VMRUN has
///   entered the guest. If it was set, a kick is in flight already, and its NMI does the same;
/// - with `switch.spec_ctrl`, loads the guest's IA32_SPEC_CTRL unless it's hv's: the MSR then
///   holds hv's value already, which the caller guarantees and every exit writes back. With
///   `switch.clear_divider`, it divides 0 by 1, which leaves no quotient of hv's in the divider for
///   the guest's first division to return (AMD's DIV0 erratum, CVE-2023-20588);
/// - with `switch.debugctl`, loads the guest's IA32_DEBUGCTL, `switch.guest_debugctl`: VMRUN and
///   #VMEXIT leave the MSR alone without LBR virtualization (§15.6, §15.23.1). Of hv's own
///   branches, only VERW's skip below runs with it before VMRUN;
/// - VMLOADs the guest's state from `vmcb`, loads the guest's general-purpose registers, and sets
///   RFLAGS.IF, which VMRUN saves as hv's: with V_INTR_MASKING, it lets physical interrupts make
///   the guest exit (§15.21.1), while GIF still holds them here;
/// - with `switch.verw`, runs VERW, last before VMRUN, on the selector with its table indicator
///   cleared, so that it reads hv's GDT rather than the guest's LDT.
///
/// After the #VMEXIT, which clears GIF, it saves the guest's registers in `gprs`, and, with
/// `switch.debugctl`, saves the guest's IA32_DEBUGCTL in `switch`, where a #DB in the guest may
/// have cleared BTF (§13.1.6.2), and loads hv's, 0, before any taken branch of hv's. It then clears
/// the guest's registers from the processor's, VMSAVEs the guest's state to `vmcb`, VMLOADs hv's
/// from `host`, and clears RFLAGS.IF. Then, before hv's first return or indirect branch, it saves
/// the guest's IA32_SPEC_CTRL in `switch` and loads hv's with `switch.spec_ctrl`, whatever the two
/// values are, runs IBPB with `switch.ibpb`, and fills the return stack buffer with 32 entries that
/// lead to speculation barriers with `switch.fill_rsb`. The fill comes last: a call that the guest
/// trained the processor to predict at an earlier step may leave an entry in the return address
/// predictor (SRSO), and AMD's IBPB keeps that predictor unless CPUID Fn8000_0008_EBX[30]
/// (IBPB_RET) says it clears it (APM Vol. 2 §3.2.9). After an IBPB that drops the predicted branch
/// types, no later step is predicted as a call from the guest's training, so the fill's entries are
/// the last before hv's return. Both paths, entered or gated, run an LFENCE, so that a check that
/// the processor mispredicted resolves before hv's return, then set GIF (STGI), which lets in what
/// waited: an SMI, which SMM handles in hv's context, an NMI, which hv's NMI handler takes, and an
/// INIT, which raises #SX, since hv's processors set VM_CR.R_INIT (`hv_svm::cpu::enable`), and so
/// stops hv. An interrupt waits on until hv sets RFLAGS.IF. An LFENCE serializes dispatch on AMD's
/// processors where CPUID Fn8000_0021_EAX[2] says so, or once DE_CFG's bit 1 is set, which the
/// mitigations' glue does before a CPU's first VMRUN.
///
/// # Safety
///
/// As for its caller, `vmrun_guest`.
#[verifier::external]
// `#[unsafe(naked)]`, spelled so that verusfmt 0.7.4 can parse it.
#[cfg_attr(all(), unsafe(naked))]
unsafe extern "sysv64" fn svm_enter(
    gprs: *mut Gprs,
    vmcb: u64,
    host: u64,
    gate: *const AtomicU32,
    switch: *mut Switch,
    kick: *const Kick<'_>,
) -> u64 {
    naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        // VERW takes its selector from memory, which the entry reads at RSP. It runs after the
        // VMLOAD of the guest's LDTR, so the selector's table indicator (bit 2) is cleared: VERW
        // reads only hv's GDT, never the guest's LDT through hv's page tables.
        "movzx eax, word ptr [r8 + {verw_selector}]",
        "and eax, {gdt_only}",
        "push rax",
        "push r8",
        "push rdx",
        "push rsi",
        "push rdi",
        "clgi",
        "test rcx, rcx",
        "jz 2f",
        "cmp dword ptr [rcx], 0",
        "jne 9f",
        "2:",
        "test r9, r9",
        "jz 3f",
        "mov rax, [r9 + {flag}]",
        "mov dl, 1",
        "xchg byte ptr [rax], dl",
        "test dl, dl",
        "jnz 3f",
        "mov edx, [r9 + {apic_id}]",
        "mov eax, {icr_nmi}",
        "mov ecx, {x2apic_icr}",
        "wrmsr",
        "3:",
        "mov rsi, [rsp + 24]",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 4f",
        "mov rax, [rsi + {guest_spec_ctrl}]",
        "cmp rax, [rsi + {host_spec_ctrl}]",
        "je 4f",
        "mov rdx, rax",
        "shr rdx, 32",
        "mov ecx, {ia32_spec_ctrl}",
        "wrmsr",
        "4:",
        // No division follows this one before VMRUN.
        "cmp byte ptr [rsi + {clear_divider}], 0",
        "je 5f",
        "xor eax, eax",
        "xor edx, edx",
        "mov ecx, 1",
        "div ecx",
        "5:",
        // The guest's IA32_DEBUGCTL: of hv's branches, only VERW's skip runs with it.
        "cmp byte ptr [rsi + {debugctl}], 0",
        "je 25f",
        "mov eax, [rsi + {guest_debugctl}]",
        "mov edx, [rsi + {guest_debugctl} + 4]",
        "mov ecx, {ia32_debugctl}",
        "wrmsr",
        "25:",
        "mov rax, [rsp + 8]",
        "vmload rax",
        // ZF says whether to skip VERW: the loads and STI keep it. RDI, the pointer, goes last, and
        // RAX keeps `vmcb` for VMRUN.
        "cmp byte ptr [rsi + {verw}], 0",
        "mov rdi, [rsp]",
        "mov rcx, [rdi + 8]",
        "mov rdx, [rdi + 16]",
        "mov rbx, [rdi + 24]",
        "mov rbp, [rdi + 40]",
        "mov rsi, [rdi + 48]",
        "mov r8, [rdi + 64]",
        "mov r9, [rdi + 72]",
        "mov r10, [rdi + 80]",
        "mov r11, [rdi + 88]",
        "mov r12, [rdi + 96]",
        "mov r13, [rdi + 104]",
        "mov r14, [rdi + 112]",
        "mov r15, [rdi + 120]",
        "mov rdi, [rdi + 56]",
        "sti",
        "jz 6f",
        "verw word ptr [rsp + 32]",
        "6:",
        "vmrun rax",
        // #VMEXIT: GIF is clear, RAX and RSP are hv's again, and the other registers the guest's.
        "mov rax, [rsp]",
        "mov [rax + 8], rcx",
        "mov [rax + 16], rdx",
        "mov [rax + 24], rbx",
        "mov [rax + 40], rbp",
        "mov [rax + 48], rsi",
        "mov [rax + 56], rdi",
        "mov [rax + 64], r8",
        "mov [rax + 72], r9",
        "mov [rax + 80], r10",
        "mov [rax + 88], r11",
        "mov [rax + 96], r12",
        "mov [rax + 104], r13",
        "mov [rax + 112], r14",
        "mov [rax + 120], r15",
        // The guest's IA32_DEBUGCTL, then hv's, 0, before any taken branch of hv's: the guest's
        // RSI is in `gprs`. RDMSR leaves ECX for the WRMSR.
        "mov rsi, [rsp + 24]",
        "cmp byte ptr [rsi + {debugctl}], 0",
        "je 26f",
        "mov ecx, {ia32_debugctl}",
        "rdmsr",
        "mov [rsi + {guest_debugctl}], eax",
        "mov [rsi + {guest_debugctl} + 4], edx",
        "xor eax, eax",
        "xor edx, edx",
        "wrmsr",
        "26:",
        "xor ecx, ecx",
        "xor edx, edx",
        "xor ebx, ebx",
        "xor ebp, ebp",
        "xor esi, esi",
        "xor edi, edi",
        "xor r8d, r8d",
        "xor r9d, r9d",
        "xor r10d, r10d",
        "xor r11d, r11d",
        "xor r12d, r12d",
        "xor r13d, r13d",
        "xor r14d, r14d",
        "xor r15d, r15d",
        "mov rax, [rsp + 8]",
        "vmsave rax",
        "mov rax, [rsp + 16]",
        "vmload rax",
        "cli",
        "mov rsi, [rsp + 24]",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 22f",
        "mov ecx, {ia32_spec_ctrl}",
        "rdmsr",
        "mov [rsi + {guest_spec_ctrl}], eax",
        "mov [rsi + {guest_spec_ctrl} + 4], edx",
        "mov eax, [rsi + {host_spec_ctrl}]",
        "mov edx, [rsi + {host_spec_ctrl} + 4]",
        "wrmsr",
        "22:",
        "cmp byte ptr [rsi + {ibpb}], 0",
        "je 23f",
        "mov ecx, {ia32_pred_cmd}",
        "mov eax, 1",
        "xor edx, edx",
        "wrmsr",
        "23:",
        // RSB stuffing, last, as the doc says: each call leaves an entry that leads a mispredicted
        // return to a speculation barrier.
        "cmp byte ptr [rsi + {fill_rsb}], 0",
        "je 7f",
        ".rept 32",
        "call 8f",
        "pause",
        "lfence",
        "8:",
        ".endr",
        "add rsp, 256",
        "7:",
        "xor ebx, ebx",
        // Both paths fence before they set GIF and return: a skip above that the processor
        // mispredicted resolves before hv's return.
        "24:",
        "lfence",
        "stgi",
        "mov eax, ebx",
        "add rsp, 40",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        // The gate isn't 0: no entry, and nothing changed.
        "9:",
        "mov ebx, 1",
        "jmp 24b",
        ia32_spec_ctrl = const IA32_SPEC_CTRL,
        ia32_pred_cmd = const IA32_PRED_CMD,
        ia32_debugctl = const IA32_DEBUGCTL,
        x2apic_icr = const X2APIC_ICR,
        icr_nmi = const ICR_NMI,
        guest_spec_ctrl = const offset_of!(Switch, guest_spec_ctrl),
        host_spec_ctrl = const offset_of!(Switch, host_spec_ctrl),
        guest_debugctl = const offset_of!(Switch, guest_debugctl),
        verw_selector = const offset_of!(Switch, verw_selector),
        gdt_only = const !SELECTOR_TI & 0xffff,
        spec_ctrl = const offset_of!(Switch, spec_ctrl),
        debugctl = const offset_of!(Switch, debugctl),
        clear_divider = const offset_of!(Switch, clear_divider),
        verw = const offset_of!(Switch, verw),
        fill_rsb = const offset_of!(Switch, fill_rsb),
        ibpb = const offset_of!(Switch, ibpb),
        flag = const offset_of!(Kick<'static>, flag),
        apic_id = const offset_of!(Kick<'static>, apic_id),
    );
}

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

/// Runs the guest of the VMCB at physical address `vmcb`, with its general-purpose registers from
/// `gprs` (§15.5), unless `gate` holds a value other than 0 (`None` for no gate), with the
/// mitigations that `switch` turns on, and kicking this CPU itself with `kick` (`None` for no
/// kick), as `svm_enter` describes. The names of both are restricted (docs/TRUSTED.md). Returns
/// `Gated` if the gate kept hv from entering, and otherwise `Exited` at the guest's next #VMEXIT
/// (§15.6), with:
/// - the guest's registers in `gprs`, but for RAX and RSP, which #VMEXIT saved in the VMCB;
/// - the state that VMLOAD and VMSAVE move (§15.5.2) saved in the VMCB, and hv's loaded back from
///   the VMCB at `host`;
/// - with `switch.spec_ctrl`, the guest's IA32_SPEC_CTRL in `switch.guest_spec_ctrl`;
/// - with `switch.debugctl`, the guest's IA32_DEBUGCTL in `switch.guest_debugctl`;
/// - IA32_DEBUGCTL at hv's value, 0, which it held before;
/// - RFLAGS.IF clear and GIF set, whatever GIF was on entry, since the trampoline sets it on both
///   paths.
///
/// A VMRUN that fails its consistency checks exits too, with the exit code VMEXIT_INVALID, and
/// the guest's registers in `gprs` as they were (§15.5.1). It may have rewritten the VMCB's
/// state-save area, as the SVM probe saw it change RIP, so the caller puts back the state from
/// before the entry (docs/architecture/svm-control-blocks.md, "Entry and exit").
///
/// # Safety
///
/// - EFER.SVME is set, VM_HSAVE_PA holds the physical address of this CPU's host save area, and
///   RFLAGS.IF is clear. GIF may be set, or clear after the run path's `clgi`, which the
///   trampoline's own CLGI then leaves as it is.
/// - `vmcb` is the 4-KByte-aligned physical address of a VMCB whose controls and state keep the
///   guest within what it may use, and which no other CPU uses until this returns. With `kick`,
///   its controls intercept NMIs. If they intercept SMIs, all of the guest's port I/O exits: with
///   an SMI pending that one of its I/O instructions raised, "the effect of executing STGI in the
///   hypervisor is undefined" (§15.22.3).
/// - `host` is the 4-KByte-aligned physical address of this CPU's host VMCB, which holds hv's
///   state as `vmsave` stored it on this CPU.
/// - The processor supports what `switch` turns on: IA32_SPEC_CTRL, which holds
///   `switch.host_spec_ctrl` and accepts `switch.guest_spec_ctrl`, for `spec_ctrl`, and
///   IA32_PRED_CMD for `ibpb`.
/// - IA32_DEBUGCTL holds 0, and, with `switch.debugctl`, accepts `switch.guest_debugctl`. The
///   VMCB's controls intercept the guest's writes to IA32_DEBUGCTL, which runs with the guest's
///   value only while the guest does.
/// - With `kick`, the local APIC is in x2APIC mode, `kick.apic_id` is its x2APIC ID, and
///   `kick.flag` is the CPU's kick flag.
#[verifier::external_body]
pub unsafe fn vmrun_guest(
    gprs: &mut Gprs,
    vmcb: u64,
    host: u64,
    gate: Option<&AtomicU32>,
    switch: &mut Switch,
    kick: Option<&Kick<'_>>,
) -> Entry
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that SVM is on with this CPU's host save area, that the
    // guest's VMCB is sound and that the guest gives the CPU back, that the host VMCB holds hv's
    // state, and that the processor supports what `switch` turns on; the trampoline saves and
    // restores hv's callee-saved registers, its state that VMLOAD and VMSAVE move, and its
    // IA32_SPEC_CTRL and IA32_DEBUGCTL, and it only reads the gate, atomically, and sets the kick
    // flag atomically.
    let r = unsafe {
        svm_enter(
            gprs,
            vmcb,
            host,
            gate.map_or(ptr::null(), ptr::from_ref),
            switch,
            kick.map_or(ptr::null(), ptr::from_ref),
        )
    };
    if r == 0 {
        Entry::Exited
    } else {
        Entry::Gated
    }
}

/// Stores the processor's state that VMLOAD loads in the VMCB at physical address `vmcb`
/// (§15.5.2): FS, GS, TR, and LDTR, with their hidden state, KernelGsBase, STAR, LSTAR, CSTAR,
/// SFMASK, and the SYSENTER MSRs. hv stores its own state in each CPU's host VMCB this way, for
/// the trampoline to load back after each #VMEXIT.
///
/// # Safety
///
/// EFER.SVME is set, and `vmcb` is the 4-KByte-aligned physical address of a page that holds a
/// VMCB of hv's, or that hv prepares as one, which no other CPU uses meanwhile. VMSAVE writes only
/// those fields of its state-save area.
#[verifier::external_body]
pub unsafe fn vmsave(vmcb: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that SVM is on and that the page is a VMCB of hv's, of which
    // VMSAVE writes only the fields above; the compiler orders memory accesses around it.
    unsafe {
        asm!("vmsave rax", in("rax") vmcb, options(nostack, preserves_flags));
    }
}

/// Clears the global interrupt flag (§15.17): NMIs, interrupts, INIT, and SMIs wait until VMRUN
/// enters a guest or STGI sets it again (Table 15-10). The run path clears it before it takes the
/// CPU's TLB flush request for its next VMRUN, so that no NMI can acknowledge a shootdown between
/// that take and VMRUN (docs/architecture/svm-events-and-paging.md, "T4's cache model over the
/// backends"). The trampoline's own CLGI then changes nothing, and its STGI sets the flag again on
/// every path.
///
/// # Safety
///
/// EFER.SVME is set, and the caller reaches `vmrun_guest` on every path from here, without waiting
/// for anything that an NMI, an interrupt, or an SMI would bring.
#[verifier::external_body]
pub unsafe fn clgi()
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that SVM is on and that the trampoline's STGI follows; the
    // compiler orders memory accesses around it, so the take that follows reads after it.
    unsafe {
        asm!("clgi", options(nostack, preserves_flags));
    }
}

} // verus!
