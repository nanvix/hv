// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instructions through which hvdrv reaches hv. hvdrv's test build replaces this module with a
//! fake hv (`tests/fake_hv.rs`), so its tests run without hv (docs/hvdrv.md, "Testing").

pub(crate) use core::arch::x86_64::CpuidResult;

/// Executes CPUID for `leaf`, with subleaf 0.
pub(crate) fn cpuid(leaf: u32) -> CpuidResult {
    core::arch::x86_64::__cpuid(leaf)
}

/// Makes a hypercall with hv's calling convention (docs/abi.md): the control word in RCX, and in
/// RDX and R8 the input and output pages' addresses or a fast call's inputs; returns RAX, RDX, and
/// R8. hv resumes a rep call that it stops early by itself: it leaves RIP on the VMCALL, with RCX's
/// rep start index updated, so the root takes its pending interrupts and executes it again.
///
/// # Safety
///
/// The pages that the call names must be root RAM that stays allocated during the call, and that
/// nothing else uses meanwhile.
pub(crate) unsafe fn hypercall(control: u64, input: u64, output: u64) -> (u64, u64, u64) {
    let (result, rdx, r8);
    // SAFETY: hv preserves every register except RCX, RDX, R8, and RAX, which this clobbers, and it
    // accesses only the pages that the call names, which the caller vouches for.
    unsafe {
        core::arch::asm!(
            "vmcall",
            inout("rcx") control => _,
            inout("rdx") input => rdx,
            inout("r8") output => r8,
            lateout("rax") result,
            options(nostack),
        );
    }
    (result, rdx, r8)
}
