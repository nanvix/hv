// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Exception capture: running an instruction that may raise an exception, and getting the
//! exception it raised.
//!
//! Each guarded instruction has an entry in the `.extable` section: its address and the address
//! after it. When it raises an exception, the IDT's handler resumes after it with the vector plus
//! one in R10 and the error code in R11. R10 stays zero when it doesn't. No state is shared, so
//! every CPU can catch exceptions at once.

use core::slice;

use crate::x86;

/// The exception vectors that the cases expect.
pub const DE: u8 = 0;
pub const BP: u8 = 3;
pub const UD: u8 = 6;
pub const GP: u8 = 13;
pub const PF: u8 = 14;

/// An exception that a guarded instruction raised.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Exception {
    pub vector: u8,
    pub error: u64,
}

/// An `.extable` entry.
#[repr(C)]
struct Entry {
    start: u64,
    end: u64,
}

/// Where to resume after an exception at `rip`, if a guarded instruction raised it: a fault
/// reports the instruction's address, and a trap the address after it.
pub fn fixup(rip: u64) -> Option<u64> {
    unsafe extern "C" {
        static __extable_start: Entry;
        static __extable_end: Entry;
    }
    let (start, end) = (&raw const __extable_start, &raw const __extable_end);
    let len = (end as usize - start as usize) / size_of::<Entry>();
    // SAFETY: the linker script bounds the `.extable` entries with these symbols.
    let entries = unsafe { slice::from_raw_parts(start, len) };
    entries
        .iter()
        .find(|entry| (entry.start..=entry.end).contains(&rip))
        .map(|entry| entry.end)
}

/// Runs the one-instruction asm `$template` with the operands that follow it, and returns the
/// exception that the instruction raised, if any. The operands can't use R10 or R11.
macro_rules! guarded {
    ($template:literal $($operands:tt)*) => {{
        let fault: u64;
        let error: u64;
        core::arch::asm!(
            "2:",
            $template,
            "3:",
            ".pushsection .extable, \"a\"",
            ".balign 8",
            ".quad 2b, 3b",
            ".popsection",
            inout("r10") 0u64 => fault,
            out("r11") error
            $($operands)*
        );
        (fault != 0).then(|| $crate::catch::Exception {
            vector: (fault - 1) as u8,
            error,
        })
    }};
}

/// Reads the MSR `msr`.
pub fn rdmsr(msr: u32) -> Result<u64, Exception> {
    let (low, high): (u32, u32);
    // SAFETY: RDMSR doesn't touch memory, and an exception resumes after it.
    let exception = unsafe { guarded!("rdmsr", in("ecx") msr, out("eax") low, out("edx") high) };
    exception.map_or(Ok(u64::from(high) << 32 | u64::from(low)), Err)
}

/// Writes `value` to the MSR `msr`.
///
/// # Safety
///
/// The write must not break the payload's memory safety.
pub unsafe fn wrmsr(msr: u32, value: u64) -> Result<(), Exception> {
    let (low, high) = (value as u32, (value >> 32) as u32);
    // SAFETY: the caller guarantees the write is harmless, and an exception resumes after it.
    let exception = unsafe { guarded!("wrmsr", in("ecx") msr, in("eax") low, in("edx") high) };
    exception.map_or(Ok(()), Err)
}

/// Writes `value` to CR0.
///
/// # Safety
///
/// The new CR0 must keep the payload running: protected mode and paging stay on.
pub unsafe fn write_cr0(value: u64) -> Result<(), Exception> {
    // SAFETY: the caller guarantees the new CR0 is harmless, and an exception resumes after it.
    let exception = unsafe { guarded!("mov cr0, {value}", value = in(reg) value) };
    exception.map_or(Ok(()), Err)
}

/// Writes `value` to CR4.
///
/// # Safety
///
/// The new CR4 must keep the payload running: PAE stays on.
pub unsafe fn write_cr4(value: u64) -> Result<(), Exception> {
    // SAFETY: the caller guarantees the new CR4 is harmless, and an exception resumes after it.
    let exception = unsafe { guarded!("mov cr4, {value}", value = in(reg) value) };
    exception.map_or(Ok(()), Err)
}

/// Reads the quadword at `address`.
///
/// # Safety
///
/// The read must not break the payload's memory safety, as reading some MMIO registers could.
pub unsafe fn read(address: u64) -> Result<u64, Exception> {
    let value: u64;
    // SAFETY: the caller guarantees the read is harmless, and an exception resumes after it.
    let exception = unsafe {
        guarded!("mov {value}, qword ptr [{address}]", address = in(reg) address, value = out(reg) value)
    };
    exception.map_or(Ok(value), Err)
}

/// Reads a byte from the I/O port `port` with INSB, string I/O.
///
/// # Safety
///
/// The read must not break the payload's memory safety, as a device's side effects could.
pub unsafe fn insb(port: u16) -> Result<u8, Exception> {
    let mut value = 0u8;
    // SAFETY: the caller guarantees the read is harmless; INSB writes the byte to `value`, as
    // RFLAGS.DF is clear, and an exception resumes after it.
    let exception = unsafe { guarded!("insb", in("dx") port, inout("rdi") &raw mut value => _) };
    exception.map_or(Ok(value), Err)
}

/// Writes `value` to the I/O port `port` with OUTSB, string I/O.
///
/// # Safety
///
/// The write must not break the payload's memory safety, as a device's DMA could.
pub unsafe fn outsb(port: u16, value: u8) -> Result<(), Exception> {
    // SAFETY: the caller guarantees the write is harmless; OUTSB reads the byte from `value`, as
    // RFLAGS.DF is clear, and an exception resumes after it.
    let exception = unsafe { guarded!("outsb", in("dx") port, inout("rsi") &raw const value => _) };
    exception.map_or(Ok(()), Err)
}

/// Divides `dividend` by `divisor` with DIV.
pub fn divide(dividend: u32, divisor: u32) -> Result<u32, Exception> {
    let quotient: u32;
    // SAFETY: DIV doesn't touch memory, and an exception resumes after it.
    let exception = unsafe {
        guarded!("div {divisor:e}", divisor = in(reg) divisor, inout("eax") dividend => quotient, inout("edx") 0u32 => _)
    };
    exception.map_or(Ok(quotient), Err)
}

/// Executes INT3.
pub fn int3() -> Result<(), Exception> {
    // SAFETY: INT3 only raises #BP, which resumes after it.
    unsafe { guarded!("int3") }.map_or(Ok(()), Err)
}

/// Executes INT 0x40.
pub fn int_0x40() -> Result<(), Exception> {
    // SAFETY: INT 0x40 only invokes vector 0x40's handler, which resumes after it.
    unsafe { guarded!("int 0x40") }.map_or(Ok(()), Err)
}

/// Executes UD2.
pub fn ud2() -> Result<(), Exception> {
    // SAFETY: UD2 only raises #UD, which resumes after it.
    unsafe { guarded!("ud2") }.map_or(Ok(()), Err)
}

/// Executes VMXON. The payload never sets CR4.VMXE, so VMXON raises #UD before it reads its
/// operand.
pub fn vmxon() -> Result<(), Exception> {
    let region = 0u64;
    // SAFETY: with CR4.VMXE clear, VMXON raises #UD without reading its operand.
    unsafe { guarded!("vmxon qword ptr [{region}]", region = in(reg) &region) }.map_or(Ok(()), Err)
}

/// An ENCLS leaf that SGX doesn't define. Where ENCLS neither raises #UD nor exits, such a leaf
/// raises #GP(0) before it reads any other operand. Its field is private to this module, so these
/// constants are its only values.
#[derive(Clone, Copy)]
pub struct UndefinedEnclsLeaf(u32);

impl UndefinedEnclsLeaf {
    /// Leaf 62.
    pub const SIXTY_TWO: Self = Self(62);
    /// Leaf FFFF_FFFFh.
    pub const ALL_ONES: Self = Self(0xffff_ffff);
}

/// Executes ENCLS with `leaf` in EAX.
pub fn encls(leaf: UndefinedEnclsLeaf) -> Result<(), Exception> {
    // SAFETY: `leaf` is one of `UndefinedEnclsLeaf`'s constants, which SGX doesn't define, so
    // ENCLS touches no memory, and an exception resumes after it.
    unsafe { guarded!("encls", inout("eax") leaf.0 => _) }.map_or(Ok(()), Err)
}

/// Executes the hypercall instruction, VMCALL, or VMMCALL where [`x86::vmmcall`] says so, with
/// `rcx`, `rdx`, and `r8` in RCX, RDX, and R8, and returns RAX, RCX, RDX, and R8 after it. Under hv,
/// the root's hypercall instruction makes a hypercall (`hypercall`).
///
/// # Safety
///
/// The call must not break the payload's memory safety: hv may write the page that R8 names, and
/// take the frames that the call names away from the root.
pub unsafe fn vmcall(rcx: u64, rdx: u64, r8: u64) -> Result<[u64; 4], Exception> {
    let rax: u64;
    let (mut rcx, mut rdx, mut r8) = (rcx, rdx, r8);
    // SAFETY: the caller guarantees the call is harmless, hv preserves the other registers, and an
    // exception resumes after the instruction.
    let exception = unsafe {
        if x86::vmmcall() {
            guarded!("vmmcall", out("rax") rax, inout("rcx") rcx, inout("rdx") rdx, inout("r8") r8)
        } else {
            guarded!("vmcall", out("rax") rax, inout("rcx") rcx, inout("rdx") rdx, inout("r8") r8)
        }
    };
    exception.map_or(Ok([rax, rcx, rdx, r8]), Err)
}
