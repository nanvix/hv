// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Processor identification, timing, spin-waiting, halting, cache and XSAVE control, and writing
//! cache lines back to memory: `cpuid`, `rdtsc`, `pause`, `hlt`, `wbinvd`, `clflush`, `xsetbv`,
//! `xgetbv`, `xsavec`, and `xrstor` (SDM Vol. 2).

use core::arch::asm;
use core::arch::x86_64::__cpuid_count;
use vstd::prelude::*;

verus! {

/// The registers that `cpuid` returns.
pub struct Cpuid {
    pub eax: u32,
    pub ebx: u32,
    pub ecx: u32,
    pub edx: u32,
}

/// Executes `cpuid` with `leaf` in EAX and `subleaf` in ECX.
#[verifier::external_body]
pub fn cpuid(leaf: u32, subleaf: u32) -> Cpuid
    opens_invariants none
    no_unwind
{
    let result = __cpuid_count(leaf, subleaf);
    Cpuid { eax: result.eax, ebx: result.ebx, ecx: result.ecx, edx: result.edx }
}

/// Reads the time-stamp counter. `rdtsc` isn't serializing, so the read may happen before earlier
/// instructions finish.
#[verifier::external_body]
pub fn read_tsc() -> u64
    opens_invariants none
    no_unwind
{
    let (low, high): (u32, u32);
    // SAFETY: `rdtsc` only reads the time-stamp counter. CR4.TSD restricts it only at CPL > 0, so
    // hv, at CPL 0, may run it whatever CR4.TSD says.
    unsafe {
        asm!("rdtsc", out("eax") low, out("edx") high, options(nomem, nostack, preserves_flags));
    }
    (u64::from(high) << 32) | u64::from(low)
}

/// Reads the time-stamp counter in program order: after every earlier instruction has executed
/// and every earlier load is globally visible, and before any later instruction starts (SDM Vol.
/// 2B, RDTSC: `lfence` before and after it). It isn't `nomem`, so the compiler doesn't move memory
/// accesses across it either.
#[verifier::external_body]
pub fn read_tsc_ordered() -> u64
    opens_invariants none
    no_unwind
{
    let (low, high): (u32, u32);
    // SAFETY: `lfence` only orders the processor's instructions, and `rdtsc` only reads the
    // time-stamp counter. CR4.TSD restricts `rdtsc` only at CPL > 0, so hv, at CPL 0, may run it
    // whatever CR4.TSD says.
    unsafe {
        asm!(
            "lfence",
            "rdtsc",
            "lfence",
            out("eax") low,
            out("edx") high,
            options(nostack, preserves_flags),
        );
    }
    (u64::from(high) << 32) | u64::from(low)
}

/// Tells the processor that it's in a spin-wait loop. That saves power, lets a sibling hardware
/// thread run, avoids the memory-order machine clear when the loop ends, and lets a hypervisor
/// below hv see the spin (pause-loop exiting).
#[verifier::external_body]
pub fn pause()
    opens_invariants none
    no_unwind
{
    // SAFETY: `pause` touches no memory and changes no architectural state.
    unsafe { asm!("pause", options(nomem, nostack, preserves_flags)) };
}

/// Halts the processor until the next interrupt, NMI, SMI, or INIT. It isn't `nomem`, so the
/// compiler doesn't move memory accesses across it: the handler of the event that ends the halt
/// may read what hv stored before it, or store what hv reads after it.
#[verifier::external_body]
pub fn halt()
    opens_invariants none
    no_unwind
{
    // SAFETY: `hlt` only waits; execution continues after the event that ends the halt.
    unsafe { asm!("hlt", options(nostack, preserves_flags)) };
}

/// Writes back every modified line of the processor's caches to memory, then invalidates them
/// (`wbinvd`). It isn't `nomem`, so the compiler doesn't move memory accesses across it.
#[verifier::external_body]
pub fn wbinvd()
    opens_invariants none
    no_unwind
{
    // SAFETY: `wbinvd` writes modified lines back before it drops them, so memory keeps every
    // value that software stored; it only takes time.
    unsafe { asm!("wbinvd", options(nostack, preserves_flags)) };
}

/// Sets XCR0 to `value` (`xsetbv` with ECX = 0). Verified code can't call it: hv's proofs take what a
/// processor holds in XCR0 from a token (hv-virt's `Held`), which only the calls that take it along
/// may change (T6). Those are hv's glue's, which isn't verified.
///
/// # Safety
///
/// The processor must support every state component that `value` enables, in a combination that
/// `xsetbv` accepts (SDM Vol. 2C, XSETBV), and the code that runs afterwards must be sound with
/// the XSAVE states that `value` enables: they change what `xsave` and its variants write.
#[verifier::external_body]
pub unsafe fn xsetbv(value: u64)
    requires
        false,
    opens_invariants none
    no_unwind
{
    let (low, high) = (value as u32, (value >> 32) as u32);
    // SAFETY: the caller guarantees that the processor takes the value, and that it's sound.
    unsafe {
        asm!(
            "xsetbv",
            in("ecx") 0u32,
            in("eax") low,
            in("edx") high,
            options(nostack, preserves_flags),
        );
    }
}

/// XCR0 (`xgetbv` with ECX = 0).
#[verifier::external_body]
pub fn xgetbv() -> u64
    opens_invariants none
    no_unwind
{
    let (low, high): (u32, u32);
    // SAFETY: `xgetbv` of XCR0 only reads it, on any processor whose CR4.OSXSAVE hv sets.
    unsafe {
        asm!(
            "xgetbv",
            in("ecx") 0u32,
            out("eax") low,
            out("edx") high,
            options(nomem, nostack, preserves_flags),
        );
    }
    (u64::from(high) << 32) | u64::from(low)
}

/// Saves the XSAVE state components in `rfbm` that XCR0 enables into the area at `area`, in the
/// compacted format (`xsavec`).
///
/// # Safety
///
/// `area` is 64-byte aligned and large enough for those components in the compacted format
/// (CPUID.(EAX=0DH,ECX=1):EBX with XCR0 and IA32_XSS in place), nothing else uses it meanwhile,
/// and the processor has XSAVEC.
#[verifier::external_body]
pub unsafe fn xsavec(area: *mut u8, rfbm: u64)
    opens_invariants none
    no_unwind
{
    let (low, high) = (rfbm as u32, (rfbm >> 32) as u32);
    // SAFETY: the caller guarantees the area's alignment, size, and exclusive use.
    unsafe {
        asm!(
            "xsavec64 [{area}]",
            area = in(reg) area,
            in("eax") low,
            in("edx") high,
            options(nostack, preserves_flags),
        );
    }
}

/// Loads the XSAVE state components in `rfbm` that XCR0 enables from the area at `area`
/// (`xrstor`, in the format that the area's XCOMP_BV says), and initializes those that the area
/// holds none of. Verified code can't call it, as [`xsetbv`].
///
/// # Safety
///
/// `area` is 64-byte aligned and holds a valid XSAVE area for those components, which `xrstor`
/// takes (SDM Vol. 1 §13.8), and the code that runs afterwards is sound with the state it loads.
#[verifier::external_body]
pub unsafe fn xrstor(area: *const u8, rfbm: u64)
    requires
        false,
    opens_invariants none
    no_unwind
{
    let (low, high) = (rfbm as u32, (rfbm >> 32) as u32);
    // SAFETY: the caller guarantees the area's alignment and validity.
    unsafe {
        asm!(
            "xrstor64 [{area}]",
            area = in(reg) area,
            in("eax") low,
            in("edx") high,
            options(nostack, preserves_flags, readonly),
        );
    }
}

/// Writes the cache line that holds the linear address `address` back to memory, if it holds
/// changes, and invalidates it in every cache of the coherence domain (SDM Vol. 2A, CLFLUSH).
/// Intel's processors order `clflush` with every write before and after it, so the memory gets
/// every earlier write to the line. AMD's with CLFLUSHOPT order it only with writes to the same
/// line, and those without it, with none. Any other order takes a fence, and only MFENCE works on
/// all of them (`msr::fence`; APM Vol. 3, CLFLUSH). `clflush` isn't `nomem`, so the compiler
/// doesn't move memory accesses across it either.
///
/// # Safety
///
/// `address` must be mapped, so that the access doesn't fault, and CPUID must report `clflush`
/// (CPUID.01H:EDX\[19\]), without which the instruction raises #UD.
#[verifier::external_body]
pub unsafe fn clflush(address: u64)
    opens_invariants none
    no_unwind
{
    // SAFETY: the caller guarantees that `address` is mapped and that the processor has
    // `clflush`. `clflush` changes no data, only where it's cached.
    unsafe { asm!("clflush [{}]", in(reg) address, options(nostack, preserves_flags)) };
}

} // verus!
