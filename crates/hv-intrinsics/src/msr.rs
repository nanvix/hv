// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Model-specific registers: `rdmsr` and `wrmsr` (SDM Vol. 4).
//!
//! [`read`]'s `rdmsr` is `nomem`: it touches no memory, so the compiler may move memory accesses
//! across a read, and a read's callers mustn't rely on its order relative to them. `wrmsr` isn't
//! `nomem`, so the compiler doesn't move memory accesses across it: a write can change how memory
//! behaves (PAT, the MTRRs, the FS and GS bases) or reach a device, such as an IPI that the
//! x2APIC's ICR sends to a CPU that reads memory that hv wrote before the write. [`try_read`]'s
//! `rdmsr` and [`try_write`]'s `wrmsr` are neither `nomem` nor `nostack`: the #GP that they may
//! raise pushes a frame onto the stack, and hv's handler reads the fixup table.

use core::arch::asm;
use vstd::prelude::*;

verus! {

/// Reads the MSR `msr`.
///
/// # Safety
///
/// The MSR must exist, and reading it must have no side effect that can break memory safety. The
/// compiler may move memory accesses across the read.
#[verifier::external_body]
pub unsafe fn read(msr: u32) -> u64
    opens_invariants none
    no_unwind
{
    let (low, high): (u32, u32);
    // SAFETY: the caller guarantees that the MSR exists and that reading it is harmless.
    unsafe {
        asm!(
            "rdmsr",
            in("ecx") msr,
            out("eax") low,
            out("edx") high,
            options(nomem, nostack, preserves_flags),
        );
    }
    (u64::from(high) << 32) | u64::from(low)
}

/// A record of one WRMSR that hv executed, which verified code gets only from the write itself
/// (`write`): the MSR, and the value that it wrote there. It doesn't say on which processor that
/// was, or what the MSR holds later, since another write may have changed that, hv's own or a
/// guest's.
pub tracked struct Written {
    // Only ghost code reads them, and plain builds erase ghost code.
    #[allow(dead_code)]
    ghost msr: u32,
    #[allow(dead_code)]
    ghost value: u64,
}

impl Written {
    /// The MSR.
    pub closed spec fn msr(self) -> u32 {
        self.msr
    }

    /// The value.
    pub closed spec fn value(self) -> u64 {
        self.value
    }
}

/// Writes `value` to the MSR `msr`, and returns the write's record.
///
/// # Safety
///
/// The MSR must exist and accept `value`. Afterwards, hv's running state is what the code that runs
/// next expects: its page tables and their protections (CR0.WP, CR4.SMEP and CR4.SMAP, EFER.NXE),
/// the memory types that its mappings assume (IA32_PAT and the MTRRs), its descriptor tables and
/// task-state segment, its stacks, and the GS base, which locates its per-CPU data. hv has no user
/// mode and runs neither SYSCALL nor SYSENTER, so their MSRs aren't part of that state.
#[verifier::external_body]
pub unsafe fn write(msr: u32, value: u64) -> (w: Tracked<Written>)
    ensures
        w@.msr() == msr,
        w@.value() == value,
    opens_invariants none
    no_unwind
{
    let (low, high) = (value as u32, (value >> 32) as u32);
    // SAFETY: the caller guarantees that the MSR takes the value, and that hv's running state stays
    // what the code that runs next expects.
    unsafe {
        asm!(
            "wrmsr",
            in("ecx") msr,
            in("eax") low,
            in("edx") high,
            options(nostack, preserves_flags),
        );
    }
    Tracked::assume_new()
}

/// Makes every earlier store globally visible before a later `wrmsr` runs. A `wrmsr` to an x2APIC
/// register isn't serializing, so without this an IPI may reach its target before the stores that
/// it announces do (SDM Vol. 3A §13.12.3: `mfence`, then `lfence`). hv's `frames::ones` and its log
/// rely on the `mfence` too, on each side of `clflush`, which AMD's processors order with less than
/// Intel's do (APM Vol. 3, CLFLUSH).
#[verifier::external_body]
pub fn fence()
    opens_invariants none
    no_unwind
{
    // SAFETY: `mfence` and `lfence` only order the processor's memory accesses and instructions.
    unsafe { asm!("mfence", "lfence", options(nostack, preserves_flags)) };
}

/// Writes `value` to the MSR `msr` if the processor takes it, and returns whether it did. A write
/// that the processor refuses with #GP, such as one to an MSR that it doesn't have or one that
/// sets a reserved bit, changes nothing: hv's #GP handler resumes after the `wrmsr`, through the
/// entry that this adds to the `.hv_fixup` table (the fault's address, then the resume address).
///
/// # Safety
///
/// If the processor takes the write, hv's running state is afterwards what the code that runs next
/// expects, as for [`write`]. The processor must run on hv's IDT, whose #GP handler resumes at the
/// fixups.
#[verifier::external_body]
pub unsafe fn try_write(msr: u32, value: u64) -> bool
    opens_invariants none
    no_unwind
{
    let (low, high) = (value as u32, (value >> 32) as u32);
    let ok: u32;
    // SAFETY: the caller guarantees that hv's running state stays what the code that runs next
    // expects if the processor takes the write, and that a #GP at the `wrmsr` resumes at the label
    // after it, with `ok` still 0.
    unsafe {
        asm!(
            "xor {ok:e}, {ok:e}",
            "2:",
            "wrmsr",
            "mov {ok:e}, 1",
            "3:",
            ".pushsection .hv_fixup, \"a\"",
            ".balign 8",
            ".quad 2b, 3b",
            ".popsection",
            ok = out(reg) ok,
            in("ecx") msr,
            in("eax") low,
            in("edx") high,
        );
    }
    ok != 0
}

/// Reads the MSR `msr` if the processor has it: `None` if the `rdmsr` faults with #GP, as it does
/// for an MSR that the processor doesn't have. hv's #GP handler resumes after the `rdmsr`, through
/// the entry that this adds to the `.hv_fixup` table, as for [`try_write`].
///
/// # Safety
///
/// If the processor has the MSR, reading it must have no side effect that can break memory safety,
/// as for [`read`]. The processor must run on hv's IDT, whose #GP handler resumes at the fixups.
#[verifier::external_body]
pub unsafe fn try_read(msr: u32) -> Option<u64>
    opens_invariants none
    no_unwind
{
    let (low, high, ok): (u32, u32, u32);
    // SAFETY: the caller guarantees that reading the MSR is harmless, and that a #GP at the
    // `rdmsr` resumes at the label after it, with `ok` still 0.
    unsafe {
        asm!(
            "xor {ok:e}, {ok:e}",
            "2:",
            "rdmsr",
            "mov {ok:e}, 1",
            "3:",
            ".pushsection .hv_fixup, \"a\"",
            ".balign 8",
            ".quad 2b, 3b",
            ".popsection",
            ok = out(reg) ok,
            in("ecx") msr,
            out("eax") low,
            out("edx") high,
        );
    }
    if ok != 0 {
        Some((u64::from(high) << 32) | u64::from(low))
    } else {
        None
    }
}

} // verus!
