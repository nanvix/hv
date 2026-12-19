// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv does with the root's exits that its CPUID, MSR, and I/O policies don't cover
//! (docs/architecture/root-partition.md): XSETBV, CR4 writes that set a bit hv owns, INVD, GETSEC
//! and the VMX instructions, ENCLS where hv intercepts it, HLT, MONITOR, and MWAIT where their
//! exits are forced, and triple faults. Each exit leaves the root as the root's CPUID view says the
//! processor would. `proofs` ties the decisions to hv-hwspec's models of XSETBV and MOV to CR4.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use hv_hwspec::bits::mask;
#[cfg(verus_keep_ghost)]
use hv_hwspec::cr::xsetbv_faults;

#[cfg(verus_keep_ghost)]
pub mod proofs;

verus! {

/// What hv does with one of these exits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    /// The instruction raises #GP in the root, which stays on it.
    Gp,
    /// The instruction raises #UD in the root, which stays on it.
    Ud,
    /// hv loads XCR0 with this value, and the root continues after the instruction.
    SetXcr0(u64),
    /// hv writes back and invalidates the caches (WBINVD), and the root continues after the
    /// instruction.
    Wbinvd,
    /// The root continues after HLT, halted: its vCPU waits for an interrupt, as the processor
    /// would. The backend decides how it enters the vCPU: in the HLT activity state where the CPUs
    /// offer that state (hv-virt's `Caps::halt_state`), and otherwise as active, past the HLT, so
    /// that the root's idle loop halts again. Nested VMX under WHPX rejects entries in the HLT
    /// state (docs/architecture/virtualization-interface.md).
    Halt,
    /// hv resets the platform.
    Reset,
}

/// The root's exits that `decide` answers. GETSEC exits only while the processor's CR4.SMXE is
/// set, which it never is for the root, so the root's GETSEC raises #UD before it would exit;
/// `decide` answers that exit anyway. HLT, MONITOR, and MWAIT exit only where nested VMX forces
/// their exits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exit {
    Getsec,
    /// A VMX instruction other than VMCALL, which is the hypercall: VMXON, VMXOFF, VMCLEAR,
    /// VMPTRLD, VMPTRST, VMREAD, VMWRITE, VMLAUNCH, VMRESUME, INVEPT, or INVVPID; or ENCLS, where
    /// hv intercepts it, which hv-virt reports alike (`VirtInstruction`).
    Vmx,
    Invd,
    Hlt,
    Monitor,
    Mwait,
    TripleFault,
}

/// What hv does with exit `exit`:
/// - GETSEC and the VMX instructions raise #UD, as on a processor without SMX and VMX, which is
///   what the root's CPUID reports, and so does ENCLS, as on a processor without SGX;
/// - INVD runs as WBINVD, since INVD would also discard hv's dirty cache lines;
/// - HLT halts the root's vCPU, which waits for an interrupt as it would without the exit, in
///   whichever way the backend can enter a halted vCPU (`Effect::Halt`);
/// - MONITOR and MWAIT raise #UD, since the root's CPUID hides them where their exits are forced;
/// - a triple fault resets the platform, as the root's shutdown would on bare metal.
pub fn decide(exit: Exit) -> (e: Effect)
    ensures
        e == spec_decide(exit),
{
    match exit {
        Exit::Getsec | Exit::Vmx | Exit::Monitor | Exit::Mwait => Effect::Ud,
        Exit::Invd => Effect::Wbinvd,
        Exit::Hlt => Effect::Halt,
        Exit::TripleFault => Effect::Reset,
    }
}

pub open spec fn spec_decide(exit: Exit) -> Effect {
    match exit {
        Exit::Getsec | Exit::Vmx | Exit::Monitor | Exit::Mwait => Effect::Ud,
        Exit::Invd => Effect::Wbinvd,
        Exit::Hlt => Effect::Halt,
        Exit::TripleFault => Effect::Reset,
    }
}

/// What hv does with the root's XSETBV of `value` to the XCR that `ecx` names, while the root's
/// CPUID view reports the XCR0 states `supported` (CPUID.(EAX=0DH,ECX=0):EDX:EAX): it raises
/// #GP exactly where hv-hwspec's model says the processor would, and loads XCR0 otherwise.
/// XSETBV always exits, except at CPL > 0, where the processor raises #GP first.
pub fn xsetbv(ecx: u32, value: u64, supported: u64) -> (e: Effect)
    ensures
        e == (if xsetbv_faults(ecx, value, supported) {
            Effect::Gp
        } else {
            Effect::SetXcr0(value)
        }),
{
    let x87 = value & 1 != 0;
    let sse = value & 2 != 0;
    let avx = value & 4 != 0;
    let bndregs = value & 8 != 0;
    let bndcsr = value & 0x10 != 0;
    let avx512 = value & 0xe0;
    let tilecfg = value & 0x2_0000 != 0;
    let tiledata = value & 0x4_0000 != 0;
    let unsupported = value & !supported != 0;
    let partial_avx512 = avx512 != 0 && (avx512 != 0xe0 || !avx || !sse);
    proof {
        assert(1u64 << 0u64 == 1 && 1u64 << 1u64 == 2 && 1u64 << 2u64 == 4) by (bit_vector);
        assert(1u64 << 3u64 == 8 && 1u64 << 4u64 == 0x10) by (bit_vector);
        assert(1u64 << 17u64 == 0x2_0000 && 1u64 << 18u64 == 0x4_0000) by (bit_vector);
        assert(mask(7, 5) == 0xe0) by (compute);
        proofs::lemma_avx512(value);
    }
    if ecx != 0 || unsupported || !x87 || (avx && !sse) || bndregs != bndcsr || partial_avx512
        || tilecfg != tiledata {
        Effect::Gp
    } else {
        Effect::SetXcr0(value)
    }
}

} // verus!
