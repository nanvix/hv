// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Segmentation and the system descriptor tables: `lgdt`, `lidt`, `ltr`, and segment-register loads
//! (SDM Vol. 3A §3.4, §3.5, §10.2). The wrappers of `lgdt`, `lidt`, and `ltr` are in
//! [`crate::hardware`], with the model of what each one does.

use core::arch::asm;
use vstd::prelude::*;

pub use crate::hardware::{load_gdt, load_idt, load_tr};

verus! {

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
