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

// The trampoline addresses register n of `Gprs` as `[rdi + 8 * n]`: the registers are its only
// field, in register-number order.
const _: () = assert!(core::mem::size_of::<Gprs>() == 16 * 8 && offset_of!(Gprs, regs) == 0);

verus! {

/// Enters the guest of the current VMCS, with VMLAUNCH if `resume` is 0 and VMRESUME otherwise,
/// after loading its general-purpose registers from `gprs`, unless the gate at `gate` isn't 0 (a
/// null `gate` is no gate). Returns 1 on VMfailInvalid, 2 on VMfailValid, and 3 for a gate that
/// isn't 0. Otherwise the next VM exit returns 0 from here through `vm_exit`, with the guest's
/// registers saved in `gprs`: the trampoline points the host RSP field at its own stack frame,
/// which holds `gprs`, `resume`, `gate`, and hv's callee-saved registers. The labels avoid the
/// digits 0 and 1, which Intel syntax reads as binary in `1b`-style references.
///
/// The entry window, from `hv_entry_window_start` to `hv_entry_window_end`, is restartable: it
/// reads the gate, then loads the guest's registers and enters, and it reads everything it uses
/// from the frame, at RSP, which it doesn't change, and stores nothing. hv's NMI handler moves an
/// NMI that interrupts the window back to its start, so the gate's check repeats after the NMI,
/// and a gate that the NMI's handling set keeps hv from entering. A VMLAUNCH that failed leaves its
/// `jmp` in the window, and the repeat fails the same way.
///
/// # Safety
///
/// As for its callers, `vmlaunch` and `vmresume`: the current VMCS's host-state fields hold this
/// processor's state, with `exit_rip()` in the host RIP field (this sets the host RSP field to its
/// own frame); its controls and guest state keep the guest within what it may use; `gprs` points
/// to the guest's registers, valid for reads and writes until it returns; and `gate` is null or
/// points to a gate that stays valid for reads until it returns.
#[verifier::external]
// `#[unsafe(naked)]`, spelled so that verusfmt 0.7.4 can parse it.
#[cfg_attr(all(), unsafe(naked))]
unsafe extern "sysv64" fn vm_enter(gprs: *mut Gprs, resume: u64, gate: *const AtomicU32) -> u64 {
    naked_asm!(
        "push rbp",
        "push rbx",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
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
        "mov rdi, [rsp]",
        // CMP picks VMLAUNCH or VMRESUME; the loads keep its flags. RDI, the pointer, goes last.
        "cmp qword ptr [rsp + 8], 0",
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
        "jnz 2f",
        "vmlaunch",
        "jmp 3f",
        "2:",
        "vmresume",
        ".global hv_entry_window_end",
        "hv_entry_window_end:",
        // The entry failed: CF for VMfailInvalid, ZF for VMfailValid.
        "3:",
        "mov eax, 1",
        "jc 4f",
        "mov eax, 2",
        "4:",
        "add rsp, 24",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "ret",
        // The gate is closed: no entry.
        "5:",
        "mov eax, 3",
        "jmp 4b",
        host_rsp = const HOST_RSP,
    );
}

/// The exit path of `vm_enter`, which the host RIP field of every VMCS points at (`exit_rip`). A VM
/// exit arrives with RSP at `vm_enter`'s frame, so this saves the guest's registers in its `gprs`,
/// restores hv's callee-saved registers, and returns 0 to `vm_enter`'s caller. It's never called.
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
        "add rsp, 24",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rbx",
        "pop rbp",
        "xor eax, eax",
        "ret",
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

/// A guest's general-purpose registers by number: RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, and R8
/// to R15. VM entries load them from here and VM exits save them here, except RSP, which the VMCS
/// holds.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Gprs {
    pub regs: [u64; 16],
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
/// current, and clears its launch state (§33.3 VMCLEAR).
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
/// VMPTRLD).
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

/// Reads the field with encoding `field` of the current VMCS (§33.3 VMREAD, Appendix B).
#[verifier::external_body]
pub fn vmread(field: u32) -> Result<u64, VmFail>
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
/// Appendix B).
///
/// # Safety
///
/// The VMCS's host-state fields keep returning VM exits to hv's own state, and its controls and
/// guest-state fields keep every guest within what it may use: memory (EPT), ports and MSRs (the
/// bitmaps), and events.
#[verifier::external_body]
pub unsafe fn vmwrite(field: u32, value: u64) -> Result<(), VmFail>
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
/// `None` for no gate). Returns `Exited` at the next VM exit, with the guest's registers saved in
/// `gprs`, `Gated` if the gate kept hv from entering, or the failure of an entry that didn't
/// happen. An entry that fails the checks on the guest state also exits, with bit 31 of the exit
/// reason set (§29.8).
///
/// # Safety
///
/// The current VMCS's host-state fields hold the processor's current state, with `exit_rip()` in
/// the host RIP field, so that the VM exit resumes hv; this wrapper sets the host RSP field. The
/// VMCS's controls and guest state keep the guest within what it may use.
#[verifier::external_body]
pub unsafe fn vmlaunch(gprs: &mut Gprs, gate: Option<&AtomicU32>) -> Result<Entry, VmFail>
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the VMCS's host state returns to `vm_exit` and that its
    // guest state is sound; the trampoline saves and restores hv's callee-saved registers, and
    // only reads the gate, atomically.
    entry(unsafe { vm_enter(gprs, 0, gate.map_or(ptr::null(), ptr::from_ref)) })
}

/// Resumes the guest of the current VMCS, whose launch state is launched, as `vmlaunch` does
/// (§33.3 VMRESUME).
///
/// # Safety
///
/// As for `vmlaunch`.
#[verifier::external_body]
pub unsafe fn vmresume(gprs: &mut Gprs, gate: Option<&AtomicU32>) -> Result<Entry, VmFail>
    opens_invariants none
    no_unwind
{
    // SAFETY: as for `vmlaunch`.
    entry(unsafe { vm_enter(gprs, 1, gate.map_or(ptr::null(), ptr::from_ref)) })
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
