// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Segmentation and the system descriptor tables: `lgdt`, `lidt`, `ltr`, and segment-register loads
//! (SDM Vol. 3A §3.4, §3.5, §10.2).

use core::arch::asm;
use vstd::prelude::*;

/// The memory operand of `lgdt` and `lidt` (SDM Vol. 3A §3.5.1).
#[repr(C, packed)]
struct TableRegister {
    limit: u16,
    base: u64,
}

verus! {

/// Loads GDTR with the descriptor table at linear address `base`, whose last byte is at
/// `base + limit`.
///
/// # Safety
///
/// The table holds valid descriptors for every selector in use, and it stays in place while GDTR
/// locates it.
#[verifier::external_body]
pub unsafe fn load_gdt(base: u64, limit: u16)
    opens_invariants none
    no_unwind
{
    let operand = TableRegister { limit, base };
    // SAFETY: the caller guarantees that the table is valid and stays in place.
    unsafe { asm!("lgdt [{}]", in(reg) &operand, options(readonly, nostack, preserves_flags)) };
}

/// Loads IDTR with the interrupt descriptor table at linear address `base`, whose last byte is at
/// `base + limit`.
///
/// # Safety
///
/// The table's gates lead to handlers that can take every interrupt and exception that may occur,
/// and the table stays in place while IDTR locates it.
#[verifier::external_body]
pub unsafe fn load_idt(base: u64, limit: u16)
    opens_invariants none
    no_unwind
{
    let operand = TableRegister { limit, base };
    // SAFETY: the caller guarantees that the table is valid and stays in place.
    unsafe { asm!("lidt [{}]", in(reg) &operand, options(readonly, nostack, preserves_flags)) };
}

/// Loads the task register with `selector`, which marks the TSS descriptor that it selects busy.
///
/// # Safety
///
/// `selector` selects an available TSS descriptor in the GDT, and the TSS stays in place while the
/// task register locates it.
#[verifier::external_body]
pub unsafe fn load_tr(selector: u16)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the descriptor and the TSS are valid.
    unsafe { asm!("ltr {:x}", in(reg) selector, options(nostack, preserves_flags)) };
}

/// Loads CS with `code`; DS, ES, and SS with `data`; and FS and GS with the null selector.
///
/// # Safety
///
/// In the current GDT, `code` selects a 64-bit code descriptor and `data` a writable data
/// descriptor, both with DPL 0. Loading GS with the null selector may clear the GS base, so the
/// caller sets the base afterwards.
#[verifier::external_body]
pub unsafe fn load_segments(code: u16, data: u16)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that the selectors are valid. The far return pops the address
    // and the selector that the sequence pushes.
    unsafe {
        asm!(
            "push {code}",
            "lea {scratch}, [rip + 2f]",
            "push {scratch}",
            "retfq",
            "2:",
            "mov ds, {data:x}",
            "mov es, {data:x}",
            "mov ss, {data:x}",
            "mov {scratch:e}, 0",
            "mov fs, {scratch:x}",
            "mov gs, {scratch:x}",
            code = in(reg) u64::from(code),
            data = in(reg) data,
            scratch = out(reg) _,
            options(preserves_flags),
        );
    }
}

} // verus!
