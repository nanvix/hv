// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The instructions through which hvdrv reaches hv. hvdrv's test build replaces this module with a
//! fake hv (`tests/fake_hv.rs`), so its tests run without hv (docs/hvdrv.md, "Testing").

use core::sync::atomic::{AtomicBool, Ordering};

pub(crate) use core::arch::x86_64::CpuidResult;

/// The vendors, as CPUID leaf 0 names them, whose processors take hypercalls through VMMCALL,
/// since VMCALL raises #UD there (docs/abi.md, "Calling convention"): AMD's and Hygon's, the
/// vendors for which Linux prefers VMMCALL too (`X86_FEATURE_VMMCALL`).
const VMMCALL_VENDORS: [&[u8; 12]; 2] = [b"AuthenticAMD", b"HygonGenuine"];

/// Whether hypercalls execute VMMCALL rather than VMCALL. `choose_hypercall` sets it when the
/// module loads, before hvdrv registers `/dev/hv`, through which every hypercall comes.
static VMMCALL: AtomicBool = AtomicBool::new(false);

/// Executes CPUID for `leaf`, with subleaf 0.
pub(crate) fn cpuid(leaf: u32) -> CpuidResult {
    core::arch::x86_64::__cpuid(leaf)
}

/// Chooses the instruction that hypercalls execute, from the CPU's vendor.
pub(crate) fn choose_hypercall() {
    VMMCALL.store(takes_vmmcall(cpuid(0)), Ordering::Relaxed);
}

/// Whether the vendor that CPUID leaf 0 reports, in EBX, EDX, and ECX, takes hypercalls through
/// VMMCALL.
fn takes_vmmcall(leaf: CpuidResult) -> bool {
    let registers = [leaf.ebx, leaf.edx, leaf.ecx];
    let mut vendor = [0; 12];
    for (bytes, register) in vendor.chunks_exact_mut(4).zip(registers) {
        bytes.copy_from_slice(&register.to_le_bytes());
    }
    VMMCALL_VENDORS.contains(&&vendor)
}

/// Makes a hypercall with hv's calling convention (docs/abi.md): the control word in RCX, and in
/// RDX and R8 the input and output pages' addresses or a fast call's inputs; returns RAX, RDX, and
/// R8. It executes VMCALL, or VMMCALL where `choose_hypercall` chose it. hv resumes a rep call that
/// it stops early by itself: it leaves RIP on the instruction, with RCX's rep start index updated,
/// so the root takes its pending interrupts and executes it again.
///
/// # Safety
///
/// The pages that the call names must be root RAM that stays allocated during the call, and that
/// nothing else uses meanwhile.
pub(crate) unsafe fn hypercall(control: u64, input: u64, output: u64) -> (u64, u64, u64) {
    let (result, rdx, r8);
    // Both instructions take the same registers.
    macro_rules! call {
        ($instruction:literal) => {
            core::arch::asm!(
                $instruction,
                inout("rcx") control => _,
                inout("rdx") input => rdx,
                inout("r8") output => r8,
                lateout("rax") result,
                options(nostack),
            )
        };
    }
    // SAFETY: The instruction is the one that the CPU's vendor takes hypercalls through. hv
    // preserves every register except RCX, RDX, R8, and RAX, which this clobbers, and it accesses
    // only the pages that the call names, which the caller vouches for.
    unsafe {
        if VMMCALL.load(Ordering::Relaxed) {
            call!("vmmcall");
        } else {
            call!("vmcall");
        }
    }
    (result, rdx, r8)
}

#[cfg(test)]
mod tests;
