// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The VMX instructions (SDM Vol. 3C Chapter 33): entering and leaving VMX operation, managing
//! VMCSs, entering guests, and invalidating the translations that processors cache for them.
//!
//! VMX instructions report failure in RFLAGS (§33.2): CF for VMfailInvalid, when there's no current
//! VMCS to hold an error number, and ZF for VMfailValid, whose error number is in the current
//! VMCS's VM-instruction error field. An instruction executed outside VMX operation, or with
//! operands that it rejects outright, raises #UD or #GP instead, which hv treats as fatal.

use core::arch::{asm, naked_asm};
use core::mem::offset_of;
use core::ptr;
use core::sync::atomic::AtomicU32;
use vstd::prelude::*;

/// The VMCS field encoding of the host RSP (Appendix B.4.4), which the entry trampoline sets.
const HOST_RSP: u64 = 0x6c14;

/// The MSRs that the trampoline writes (SDM Vol. 4): IA32_SPEC_CTRL, and IA32_FLUSH_CMD, whose bit 0
/// (L1D_FLUSH) writes back and invalidates the L1 data cache.
const IA32_SPEC_CTRL: u32 = 0x48;
const IA32_FLUSH_CMD: u32 = 0x10b;

// The trampoline addresses register n of `Gprs` as `[rdi + 8 * n]`: the registers are its only
// field, in register-number order.
const _: () = assert!(core::mem::size_of::<Gprs>() == 16 * 8 && offset_of!(Gprs, regs) == 0);

verus! {

/// Enters the guest of the current VMCS, with VMLAUNCH if `resume` is 0 and VMRESUME if it's 1,
/// after loading its general-purpose registers from `gprs`, unless the gate at `gate` isn't 0 (a
/// null `gate` is no gate), and with the mitigations that `switch` turns on. Returns 1 on
/// VMfailInvalid, 2 on VMfailValid, and 3 for a gate that isn't 0. Otherwise the next VM exit
/// returns 0 from here through `vm_exit`, with the guest's registers saved in `gprs`: the
/// trampoline points the host RSP field at its own stack frame, which holds `gprs`, `resume`,
/// `gate`, the selector for VERW, `switch`, and hv's callee-saved registers. The labels avoid the
/// digits 0 and 1, which Intel syntax reads as binary in `1b`-style references.
///
/// The entry window, from `hv_entry_window_start` to `hv_entry_window_end`, is restartable: it
/// reads the gate, then loads the guest's IA32_SPEC_CTRL and flushes the L1 data cache if `switch`
/// says so, loads the guest's registers, runs VERW if `switch` says so, and enters. It reads what
/// it uses from the frame, at RSP, which it doesn't change, and from `switch`, and it stores
/// nothing in memory, and the MSRs that it writes take the same values each time. hv's NMI handler
/// moves an NMI that interrupts the window back to its start, so the gate's check repeats after
/// the NMI, and a gate that the NMI's handling set keeps hv from entering. A VMLAUNCH that failed
/// leaves its `jmp` in the window, and the repeat fails the same way. The paths that don't enter
/// load hv's IA32_SPEC_CTRL back, and fence before they return.
///
/// # Safety
///
/// As for its callers, `vmlaunch` and `vmresume`: the current VMCS's host-state fields hold this
/// processor's state, with `exit_rip()` in the host RIP field (this sets the host RSP field to its
/// own frame); its controls and guest state keep the guest within what it may use; `gprs` points
/// to the guest's registers, valid for reads and writes until it returns; `gate` is null or points
/// to a gate that stays valid for reads until it returns; and `switch` points to this processor's
/// mitigation switch, valid for reads and writes until it returns, whose mitigations the
/// processor supports.
#[verifier::external]
// `#[unsafe(naked)]`, spelled so that verusfmt 0.7.4 can parse it.
#[cfg_attr(all(), unsafe(naked))]
unsafe extern "sysv64" fn vm_enter(
    gprs: *mut Gprs,
    resume: u64,
    gate: *const AtomicU32,
    switch: *mut Switch,
) -> u64 {
    naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "push rcx",
        // VERW takes its selector from memory, which the window reads at RSP.
        "movzx eax, word ptr [rcx + {verw_selector}]",
        "push rax",
        "push rdx",
        "push rsi",
        "push rdi",
        "mov rax, {host_rsp}",
        "vmwrite rax, rsp",
        "jbe 3f",
        ".global hv_entry_window_start",
        "hv_entry_window_start:",
        "mov rax, [rsp + 16]",
        "test rax, rax",
        "jz 6f",
        "cmp dword ptr [rax], 0",
        "jne 5f",
        "6:",
        "mov rsi, [rsp + 32]",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 7f",
        "mov rax, [rsi + {guest_spec_ctrl}]",
        "cmp rax, [rsi + {host_spec_ctrl}]",
        "je 7f",
        "mov rdx, rax",
        "shr rdx, 32",
        "mov ecx, {ia32_spec_ctrl}",
        "wrmsr",
        "7:",
        "cmp byte ptr [rsi + {flush_l1d}], 0",
        "je 8f",
        "mov ecx, {ia32_flush_cmd}",
        "mov eax, 1",
        "xor edx, edx",
        "wrmsr",
        "8:",
        // ZF says whether to skip VERW, and BT puts `resume` in CF, which picks VMLAUNCH or
        // VMRESUME; BT and the loads keep ZF, and VERW keeps CF. RDI, the pointer, goes last.
        "cmp byte ptr [rsi + {verw}], 0",
        "bt qword ptr [rsp + 8], 0",
        "mov rdi, [rsp]",
        "mov rax, [rdi]",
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
        "jz 9f",
        "verw word ptr [rsp + 24]",
        "9:",
        "jc 2f",
        "vmlaunch",
        "jmp 3f",
        "2:",
        "vmresume",
        ".global hv_entry_window_end",
        "hv_entry_window_end:",
        // The entry failed: CF for VMfailInvalid, ZF for VMfailValid.
        "3:",
        "mov ebx, 1",
        "jc 4f",
        "mov ebx, 2",
        "jmp 4f",
        // The gate is closed: no entry.
        "5:",
        "mov ebx, 3",
        // No guest ran, but the window may have loaded its IA32_SPEC_CTRL.
        "4:",
        "mov rsi, [rsp + 32]",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 22f",
        "mov ecx, {ia32_spec_ctrl}",
        "mov eax, [rsi + {host_spec_ctrl}]",
        "mov edx, [rsi + {host_spec_ctrl} + 4]",
        "wrmsr",
        // Both paths fence: hv's return runs, even speculatively, only with hv's value in place
        // and once a skip of the write that the processor mispredicted has resolved.
        "22:",
        "lfence",
        "mov eax, ebx",
        "add rsp, 40",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        host_rsp = const HOST_RSP,
        ia32_spec_ctrl = const IA32_SPEC_CTRL,
        ia32_flush_cmd = const IA32_FLUSH_CMD,
        guest_spec_ctrl = const offset_of!(Switch, guest_spec_ctrl),
        host_spec_ctrl = const offset_of!(Switch, host_spec_ctrl),
        verw_selector = const offset_of!(Switch, verw_selector),
        spec_ctrl = const offset_of!(Switch, spec_ctrl),
        flush_l1d = const offset_of!(Switch, flush_l1d),
        verw = const offset_of!(Switch, verw),
    );
}

/// The exit path of `vm_enter`, which the host RIP field of every VMCS points at (`exit_rip`). A VM
/// exit arrives with RSP at `vm_enter`'s frame, so this saves the guest's registers in its `gprs`
/// and clears them from the processor's, so that no speculation uses them. Then, with the
/// mitigations that the frame's `switch` turns on, before hv's first return or indirect branch, it
/// fills the return stack buffer with 32 entries that lead to speculation barriers, saves the
/// guest's IA32_SPEC_CTRL in `switch` and loads hv's, and overwrites the branch history with Intel's
/// sequence. Every path then fences, so that a skip of these that the processor mispredicted
/// resolves before that first return. It restores hv's callee-saved registers and returns 0 to
/// `vm_enter`'s caller. It's never called.
#[verifier::external]
#[cfg_attr(all(), unsafe(naked))]
unsafe extern "sysv64" fn vm_exit() {
    naked_asm!(
        "push rdi",
        "mov rdi, [rsp + 8]",
        "mov [rdi], rax",
        "mov [rdi + 8], rcx",
        "mov [rdi + 16], rdx",
        "mov [rdi + 24], rbx",
        "mov [rdi + 40], rbp",
        "mov [rdi + 48], rsi",
        "mov [rdi + 64], r8",
        "mov [rdi + 72], r9",
        "mov [rdi + 80], r10",
        "mov [rdi + 88], r11",
        "mov [rdi + 96], r12",
        "mov [rdi + 104], r13",
        "mov [rdi + 112], r14",
        "mov [rdi + 120], r15",
        "pop rax",
        "mov [rdi + 56], rax",
        "xor eax, eax",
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
        "mov rsi, [rsp + 32]",
        // RSB stuffing (Intel's retpoline guidance, ID 758357): each call leaves an entry that
        // leads a mispredicted return to a speculation barrier.
        "cmp byte ptr [rsi + {fill_rsb}], 0",
        "je 32f",
        ".rept 32",
        "call 33f",
        "pause",
        "lfence",
        "33:",
        ".endr",
        "add rsp, 256",
        "32:",
        "cmp byte ptr [rsi + {spec_ctrl}], 0",
        "je 34f",
        "mov ecx, {ia32_spec_ctrl}",
        "rdmsr",
        "mov [rsi + {guest_spec_ctrl}], eax",
        "mov [rsi + {guest_spec_ctrl} + 4], edx",
        "mov eax, [rsi + {host_spec_ctrl}]",
        "mov edx, [rsi + {host_spec_ctrl} + 4]",
        "wrmsr",
        // No later instruction runs, even speculatively, before hv's value is in place.
        "lfence",
        "34:",
        // The BHB-clearing sequence (Intel's Branch History Injection guidance, ID 824191,
        // listings 1 and 2), with its loop counts from `switch`.
        "cmp byte ptr [rsi + {clear_bhb}], 0",
        "je 39f",
        "mov ecx, [rsi + {bhb_outer}]",
        "call 42f",
        "jmp 39f",
        ".balign 64",
        "42:",
        "call 43f",
        "ret",
        ".balign 64",
        "43:",
        "mov eax, [rsi + {bhb_inner}]",
        "44:",
        "jmp 45f",
        "nop",
        "45:",
        "sub eax, 1",
        "jnz 44b",
        "sub ecx, 1",
        "jnz 42b",
        "ret",
        // The sequence's LFENCE, which every path runs: a skip above that the processor
        // mispredicted, of the RSB fill, the IA32_SPEC_CTRL switch, or the sequence, resolves
        // before hv's first return.
        "39:",
        "lfence",
        "xor eax, eax",
        "add rsp, 40",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        ia32_spec_ctrl = const IA32_SPEC_CTRL,
        guest_spec_ctrl = const offset_of!(Switch, guest_spec_ctrl),
        host_spec_ctrl = const offset_of!(Switch, host_spec_ctrl),
        bhb_outer = const offset_of!(Switch, bhb_outer),
        bhb_inner = const offset_of!(Switch, bhb_inner),
        spec_ctrl = const offset_of!(Switch, spec_ctrl),
        fill_rsb = const offset_of!(Switch, fill_rsb),
        clear_bhb = const offset_of!(Switch, clear_bhb),
    );
}

/// How a VMX instruction failed (§33.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VmFail {
    /// VMfailInvalid (CF = 1): there's no current VMCS, or the operand isn't a valid region.
    Invalid,
    /// VMfailValid (ZF = 1): the current VMCS's VM-instruction error field holds the reason.
    Valid,
}

/// What a VM entry that didn't fail did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    /// The guest ran until its next VM exit.
    Exited,
    /// The gate wasn't 0, so hv didn't enter the guest.
    Gated,
}

/// Whether a VMCS may change field `f` across an entry through `vm_enter`, beside the guest-state
/// and VM-exit information fields:
/// - host RSP (0x6C14), which the trampoline sets;
/// - the VM-entry controls (0x4012) and the VM-entry interruption information (0x4016), which every
///   VM exit updates: "IA-32e mode guest" and the valid bit (§30.2);
/// - the EPTP index (0x0004) and the EPT pointer (0x201A, and 0x201B for its high half), which
///   VMFUNC's EPTP switching would change, were it on.
pub open spec fn volatile(f: u32) -> bool {
    f == 0x6c14 || f == 0x4012 || f == 0x4016 || f == 0x0004 || f == 0x201a || f == 0x201b
}

/// Whether a VMCS keeps field `f` across an entry through `vm_enter` and its exit, whatever the
/// outcome: a control or host-state field (bits 11:10 of its encoding are 0 or 3, Appendix B),
/// unless it's `volatile`.
pub open spec fn survives(f: u32) -> bool {
    let kind = (f as int / 1024) % 4;
    (kind == 0 || kind == 3) && !volatile(f)
}

/// The part of the record `fields` of what a VMCS holds that it keeps across an entry through
/// `vm_enter` and its exit (`survives`).
pub open spec fn kept(fields: Map<u32, u64>) -> Map<u32, u64> {
    fields.restrict(fields.dom().filter(|f: u32| survives(f)))
}

/// Whether the model records a VMREAD of field `f`: a whole field (bit 0 is 0, as for `writable`)
/// that isn't a read-only data field (bits 11:10 of its encoding are 1, Appendix B). VM exits write
/// those, such as the exit reason, and so does every VMX instruction that fails with VMfailValid,
/// in the VM-instruction error field (§33.2), so a read of one tells nothing that lasts.
pub open spec fn recorded(f: u32) -> bool {
    f as int % 2 == 0 && (f as int / 1024) % 4 != 1
}

/// Whether VMWRITE writes `value` to field `f` whole, so that the field then holds `value`
/// (§33.3 VMWRITE, Appendix B):
/// - `f` names a whole field: bit 0 is 0, where 1 names the high half of a 64-bit field;
/// - `value` fits the field's width, which bits 14:13 give: 16 bits for 0, 64 for 1, 32 for 2,
///   and the natural width, 64 bits in IA-32e mode, for 3. VMWRITE drops the bits beyond it.
pub open spec fn writable(f: u32, value: u64) -> bool {
    let width = (f as int / 8192) % 4;
    &&& f & 1 == 0
    &&& width == 0 ==> value < 0x1_0000
    &&& width == 2 ==> value < 0x1_0000_0000
}

/// `writable`.
pub fn is_writable(f: u32, value: u64) -> (r: bool)
    ensures
        r == writable(f, value),
{
    let width = (f / 8192) % 4;
    f & 1 == 0 && (width != 0 || value < 0x1_0000) && (width != 2 || value < 0x1_0000_0000)
}

/// What hv knows a VMCS to hold (ghost): the values of fields that hv wrote with `vmwrite` or read
/// with `vmread` since the model was made (`Held::unknown`), and that no entry through `vmlaunch`
/// or `vmresume` changed since (`kept`).
/// hv keeps one with each VMCS and passes it to every VMREAD, VMWRITE, and entry of that VMCS, so
/// that it follows the VMCS.
///
/// The model is trusted (docs/TRUSTED.md):
/// - VMWRITE writes the field, if the write is `writable`.
/// - VMREAD returns what the field holds, which the model then has, if the read is `recorded`.
/// - An entry, whether the guest runs and exits, the entry fails, or the gate holds it back, keeps
///   every control and host-state field but the `volatile` ones.
/// - VMCLEAR and VMPTRLD keep every field. That holds when another processor loads the VMCS too,
///   provided that the processor that last had it active cleared it first, as the SDM requires
///   before a VMCS moves (§27.11.1): `vmptrld`'s caller guarantees that.
pub struct Held {
    // Only ghost code reads the model, and plain builds erase it.
    #[allow(dead_code)]
    fields: Ghost<Map<u32, u64>>,
}

impl Held {
    /// The fields that hv knows the VMCS to hold, by encoding.
    pub closed spec fn fields(&self) -> Map<u32, u64> {
        self.fields@
    }

    /// The model of a VMCS that hv knows nothing of yet, which holds of any VMCS.
    pub fn unknown() -> (h: Held)
        ensures
            h.fields() == Map::<u32, u64>::empty(),
    {
        Held { fields: Ghost(Map::empty()) }
    }
}

/// A guest's general-purpose registers by number: RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, and R8
/// to R15. VM entries load them from here and VM exits save them here, except RSP, which the VMCS
/// holds.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Gprs {
    pub regs: [u64; 16],
}

/// What `vmlaunch` and `vmresume` do around a guest's run beside switching its general-purpose
/// registers: the mitigations of speculative-execution attacks across VM entries and exits that hv
/// chose for the processor and the guest.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Switch {
    /// The guest's IA32_SPEC_CTRL, with `spec_ctrl`: the entry loads it unless it's hv's, and the
    /// exit saves the guest's value here.
    pub guest_spec_ctrl: u64,
    /// hv's IA32_SPEC_CTRL, with `spec_ctrl`, which the processor holds whenever hv runs: the exit
    /// loads it, and so do the paths that don't enter.
    pub host_spec_ctrl: u64,
    /// The outer and inner loop counts of the BHB-clearing sequence, with `clear_bhb`: 5 and 5 for
    /// Intel's short sequence, and 12 and 7 for its long one.
    pub bhb_outer: u32,
    pub bhb_inner: u32,
    /// The selector that VERW checks, with `verw`. Any works, and a writable data segment's is the
    /// fastest.
    pub verw_selector: u16,
    /// Switch IA32_SPEC_CTRL between the guest's value and hv's.
    pub spec_ctrl: bool,
    /// Before the entry, write back and invalidate the L1 data cache (IA32_FLUSH_CMD).
    pub flush_l1d: bool,
    /// Last before the entry, overwrite the processor's buffers (VERW with a memory operand).
    pub verw: bool,
    /// After the exit, fill the return stack buffer with 32 entries that lead to speculation
    /// barriers.
    pub fill_rsb: bool,
    /// After the exit, overwrite the branch history.
    pub clear_bhb: bool,
}

/// The INVEPT types (§33.3 INVEPT).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InveptType {
    /// The translations derived from one EPT root, which the EPT pointer names.
    SingleContext,
    /// The translations derived from every EPT root.
    AllContext,
}

/// The INVVPID types (§33.3 INVVPID).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvvpidType {
    /// The translations of one linear address under one VPID.
    IndividualAddress,
    /// The translations under one VPID.
    SingleContext,
    /// The translations under every VPID but 0.
    AllContext,
    /// The translations under one VPID, except global ones.
    SingleContextRetainingGlobals,
}

/// The outcome that CF and ZF report after a VMX instruction.
fn status(cf: u8, zf: u8) -> Result<(), VmFail> {
    if cf != 0 {
        Err(VmFail::Invalid)
    } else if zf != 0 {
        Err(VmFail::Valid)
    } else {
        Ok(())
    }
}

/// Enters VMX root operation with the VMXON region at physical address `region` (§33.3 VMXON).
///
/// # Safety
///
/// CR0 and CR4 hold values that VMX operation supports, CR4.VMXE included, and
/// IA32_FEATURE_CONTROL is locked with VMX enabled outside SMX. `region` is a 4-KByte frame that
/// starts with the VMCS revision identifier, and nothing else uses it until VMXOFF.
#[verifier::external_body]
pub unsafe fn vmxon(region: u64) -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that VMX operation can start and that the region is hv's.
    unsafe {
        asm!(
            "vmxon qword ptr [{region}]",
            "setc {cf}",
            "setz {zf}",
            region = in(reg) &region,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    status(cf, zf)
}

/// Leaves VMX operation (§33.3 VMXOFF).
///
/// # Safety
///
/// The processor is in VMX root operation, and no VMCS that it may have cached is used again
/// without a VMCLEAR first.
#[verifier::external_body]
pub unsafe fn vmxoff() -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that the processor is in VMX root operation.
    unsafe {
        asm!(
            "vmxoff",
            "setc {cf}",
            "setz {zf}",
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    status(cf, zf)
}

/// Writes the VMCS at physical address `vmcs` back to its region, makes it inactive and not
/// current, and clears its launch state (§33.3 VMCLEAR). The VMCS keeps every field, so its model
/// (`Held`) stays true.
///
/// # Safety
///
/// The processor is in VMX root operation, and `vmcs` is a 4-KByte frame that holds a VMCS of hv's,
/// or that hv prepares as one: it starts with the revision identifier. The VMCS is clear, or
/// active on this processor only, and no other processor uses the region meanwhile: VMCLEAR
/// writes back only this processor's copy of a VMCS, so a copy that another processor holds could
/// later overwrite the region (SDM Vol. 3C §27.11.1).
#[verifier::external_body]
pub unsafe fn vmclear(vmcs: u64) -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that the frame is a VMCS region of hv's.
    unsafe {
        asm!(
            "vmclear qword ptr [{vmcs}]",
            "setc {cf}",
            "setz {zf}",
            vmcs = in(reg) &vmcs,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    status(cf, zf)
}

/// Makes the VMCS at physical address `vmcs` current and active on this processor (§33.3
/// VMPTRLD), with every field that it held, so its model (`Held`) stays true. That needs the
/// VMCS active nowhere else, which the safety condition gives: a processor that had it active
/// cleared it before this one loads it (§27.11.1).
///
/// # Safety
///
/// The processor is in VMX root operation, and `vmcs` is a VMCS region of hv's that's clear, or
/// active on this processor only.
#[verifier::external_body]
pub unsafe fn vmptrld(vmcs: u64) -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that the VMCS may become current here.
    unsafe {
        asm!(
            "vmptrld qword ptr [{vmcs}]",
            "setc {cf}",
            "setz {zf}",
            vmcs = in(reg) &vmcs,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    status(cf, zf)
}

/// Reads the field with encoding `field` of the current VMCS (§33.3 VMREAD, Appendix B), which
/// `held` models. A read changes no field. VMREAD returns what the field holds, zero-extended from
/// its width, so a read of a whole field gives a value that fits it (`writable`): for a `recorded`
/// read, that's `held`'s value for the field, if `held` has it, and `held` then has the field with
/// that value. Any other successful read leaves `held` as it was. After a failure, which may write
/// the VM-instruction error field, `held` claims nothing.
///
/// # Safety
///
/// `held` is the model of the current VMCS, if there is one (`vmwrite`).
#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub unsafe fn vmread(field: u32, held: &mut Held) -> (r: Result<u64, VmFail>)
    ensures
        r matches Ok(v) ==> (recorded(field) ==> {
            &&& writable(field, v)
            &&& old(held).fields().contains_key(field) ==> v == old(held).fields()[field]
            &&& final(held).fields() == old(held).fields().insert(field, v)
        }),
        r is Ok && !recorded(field) ==> final(held).fields() == old(held).fields(),
        r is Err ==> final(held).fields() == Map::<u32, u64>::empty(),
    opens_invariants none
    no_unwind
{
    let (value, cf, zf): (u64, u8, u8);
    // SAFETY: VMREAD reads only the current VMCS, which no Rust memory aliases.
    unsafe {
        asm!(
            "vmread {value}, {field}",
            "setc {cf}",
            "setz {zf}",
            value = out(reg) value,
            field = in(reg) u64::from(field),
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nomem, nostack),
        );
    }
    status(cf, zf).map(|()| value)
}

/// Writes `value` to the field with encoding `field` of the current VMCS (§33.3 VMWRITE,
/// Appendix B), which `held` models: `held` then has the field's new value, if the write is
/// `writable`. After any other write, which may write only part of a field or drop bits of
/// `value`, or after a failure, which writes no field, `held` claims nothing.
///
/// # Safety
///
/// The VMCS's host-state fields keep returning VM exits to hv's own state, and its controls and
/// guest-state fields keep every guest within what it may use: memory (EPT), ports and MSRs (the
/// bitmaps), and events. `held` is the model of the current VMCS: the VMCS holds every field that
/// `held` has, with its value.
#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub unsafe fn vmwrite(field: u32, value: u64, held: &mut Held) -> (r: Result<(), VmFail>)
    ensures
        r is Ok && writable(field, value) ==> final(held).fields() == old(held).fields().insert(
            field,
            value,
        ),
        r is Err || !writable(field, value) ==> final(held).fields() == Map::<u32, u64>::empty(),
    opens_invariants none
    no_unwind
{
    let (cf, zf): (u8, u8);
    // SAFETY: the caller guarantees that the new field value is sound.
    unsafe {
        asm!(
            "vmwrite {field}, {value}",
            "setc {cf}",
            "setz {zf}",
            field = in(reg) u64::from(field),
            value = in(reg) value,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nomem, nostack),
        );
    }
    status(cf, zf)
}

/// The address that VM exits return to, which the host RIP field of every VMCS holds (§30.5), so
/// that `vmlaunch` and `vmresume` return at the guest's next VM exit.
#[verifier::external_body]
pub fn exit_rip() -> u64
    opens_invariants none
    no_unwind
{
    vm_exit as *const () as usize as u64
}

/// Launches the guest of the current VMCS, whose launch state is clear, with its general-purpose
/// registers from `gprs` (§33.3 VMLAUNCH), unless `gate` holds a value other than 0 (`vm_enter`;
/// `None` for no gate), and with the mitigations that `switch` turns on. Returns `Exited` at the
/// next VM exit, with the guest's registers saved in `gprs` and, with `switch.spec_ctrl`, its
/// IA32_SPEC_CTRL in `switch.guest_spec_ctrl`, `Gated` if the gate kept hv from entering, or the
/// failure of an entry that didn't happen. An entry that fails the checks on the guest state also
/// exits, with bit 31 of the exit reason set (§29.8). Whatever the outcome, the VMCS keeps the
/// fields of `held`, its model, that survive an entry, and `held` keeps only those (`kept`).
///
/// # Safety
///
/// The current VMCS's host-state fields hold the processor's current state, with `exit_rip()` in
/// the host RIP field, so that the VM exit resumes hv; this wrapper sets the host RSP field. The
/// VMCS's controls and guest state keep the guest within what it may use. The processor supports
/// what `switch` turns on: IA32_SPEC_CTRL, which holds `switch.host_spec_ctrl` and accepts
/// `switch.guest_spec_ctrl`, for `spec_ctrl`, and IA32_FLUSH_CMD for `flush_l1d`. `held` is the
/// model of the current VMCS (`vmwrite`).
#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub unsafe fn vmlaunch(
    gprs: &mut Gprs,
    gate: Option<&AtomicU32>,
    switch: &mut Switch,
    held: &mut Held,
) -> Result<Entry, VmFail>
    ensures
        final(held).fields() == kept(old(held).fields()),
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the VMCS's host state returns to `vm_exit`, that its
    // guest state is sound, and that the processor supports what `switch` turns on; the trampoline
    // saves and restores hv's callee-saved registers and hv's IA32_SPEC_CTRL, and only reads the
    // gate, atomically.
    entry(unsafe { vm_enter(gprs, 0, gate.map_or(ptr::null(), ptr::from_ref), switch) })
}

/// Resumes the guest of the current VMCS, whose launch state is launched, as `vmlaunch` does
/// (§33.3 VMRESUME), with the same model of what the VMCS keeps.
///
/// # Safety
///
/// As for `vmlaunch`.
#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub unsafe fn vmresume(
    gprs: &mut Gprs,
    gate: Option<&AtomicU32>,
    switch: &mut Switch,
    held: &mut Held,
) -> Result<Entry, VmFail>
    ensures
        final(held).fields() == kept(old(held).fields()),
    opens_invariants none
    no_unwind
{
    // SAFETY: as for `vmlaunch`.
    entry(unsafe { vm_enter(gprs, 1, gate.map_or(ptr::null(), ptr::from_ref), switch) })
}

/// What `vm_enter`'s result `r` reports.
fn entry(r: u64) -> Result<Entry, VmFail> {
    match r {
        0 => Ok(Entry::Exited),
        1 => Err(VmFail::Invalid),
        2 => Err(VmFail::Valid),
        _ => Ok(Entry::Gated),
    }
}

/// Invalidates the translations derived from EPT that `kind` names, on this processor (§33.3
/// INVEPT); `eptp` is the EPT pointer of a single-context invalidation.
#[verifier::external_body]
pub fn invept(kind: InveptType, eptp: u64) -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    let kind: u64 = match kind {
        InveptType::SingleContext => 1,
        InveptType::AllContext => 2,
    };
    let descriptor: [u64; 2] = [eptp, 0];
    let (cf, zf): (u8, u8);
    // SAFETY: INVEPT only drops cached translations, and it reads only the descriptor. Without
    // `readonly` or `nomem`, the compiler orders every memory access around it, such as the EPT
    // writes whose stale translations it drops.
    unsafe {
        asm!(
            "invept {kind}, xmmword ptr [{descriptor}]",
            "setc {cf}",
            "setz {zf}",
            kind = in(reg) kind,
            descriptor = in(reg) &descriptor,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    status(cf, zf)
}

/// Invalidates the translations by VPID that `kind` names, on this processor (§33.3 INVVPID):
/// those under `vpid`, or at linear address `addr` under it.
#[verifier::external_body]
pub fn invvpid(kind: InvvpidType, vpid: u16, addr: u64) -> Result<(), VmFail>
    opens_invariants none
    no_unwind
{
    let kind: u64 = match kind {
        InvvpidType::IndividualAddress => 0,
        InvvpidType::SingleContext => 1,
        InvvpidType::AllContext => 2,
        InvvpidType::SingleContextRetainingGlobals => 3,
    };
    let descriptor: [u64; 2] = [u64::from(vpid), addr];
    let (cf, zf): (u8, u8);
    // SAFETY: INVVPID only drops cached translations, and it reads only the descriptor. As for
    // INVEPT, the compiler orders every memory access around it.
    unsafe {
        asm!(
            "invvpid {kind}, xmmword ptr [{descriptor}]",
            "setc {cf}",
            "setz {zf}",
            kind = in(reg) kind,
            descriptor = in(reg) &descriptor,
            cf = out(reg_byte) cf,
            zf = out(reg_byte) zf,
            options(nostack),
        );
    }
    status(cf, zf)
}

} // verus!
