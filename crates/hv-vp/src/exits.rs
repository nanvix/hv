// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The decisions behind the exits of a child's VP that hv completes in place and that reach state
//! beyond the VP's general registers (docs/architecture/partitions-and-world-switch.md, "Ending a
//! dispatch"; docs/abi.md, "Exit messages"): XSETBV, which loads the XCR0 that hv's software
//! switch saves and restores (`switch`), and the writes to the control registers whose bits hv
//! owns, CR0 and CR4, to CR8, which the VP's record holds, and to IA32_DEBUGCTL. Each follows
//! hv-hwspec's model of its instruction and keeps what isolation needs: a child's XCR0 enables only
//! XSAVE components that its area holds (`switch::CHILD_XSTATE`), the CR0 that it runs with never
//! sets CD or NW, which could leave the caches incoherent for the CPU's next partition, and its
//! IA32_DEBUGCTL stays 0, so it never turns on the LBR stack, which hv doesn't switch. The run
//! applies the results for the control registers, IA32_DEBUGCTL, and XSETBV itself (`child::run`,
//! `child::own`), each completing the instruction or raising #GP. Before a dispatch loads a VP's
//! software-switched state, which the VMM may have set, `msrs_loadable` and `loadable` check that
//! the CPU takes it and that it keeps the same bounds; the VP's XSAVE area is one that the CPU
//! takes, as hv-vp's dispatch keeps every parked record's (`record::Record::parkable`).

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma2_to64;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use hv_hwspec::bits::bit;
use hv_hwspec::cr::CrState;
#[cfg(verus_keep_ghost)]
use hv_hwspec::cr::{
    cr0_after_mov, cr4_supported, efer_after_mov_to_cr0, mov_to_cr0_faults, mov_to_cr4_faults,
    xsetbv_faults,
};
use hv_partition::root::cr::{CR0_NE, CR0_PG, CR4_SMXE, CR4_VMXE};
use hv_partition::root::exits::{self, Effect};
#[cfg(verus_keep_ghost)]
use hv_spec::exit::handled::cr::child_cr4_features;
use hv_virt::block::ControlBlock;
use hv_virt::guest::{CHILD_CR0, CHILD_CR4, CHILD_MCE};

use crate::switch::CHILD_XSTATE;
use crate::vps::blocks::Blocks;
use crate::vps::xsave::{bit_set, gate};

pub mod cpuid;
#[cfg(test)]
mod tests;

verus! {

/// The CR0 bits that hv owns for children (the guest/host mask): the children's own, CD and NW
/// (`CHILD_CR0`); NE, which VMX operation fixes to 1, while a backend that fixes no bit runs the
/// child with its own (`ControlBlock::fixed`); and PG, so that every switch of paging, and of
/// IA-32e mode with it, exits and hv applies it (`mov_to_cr0`), as it does the root's, rather than
/// leave it to the processor in VMX non-root operation. A child reads them from its shadow.
pub const OWNED_CR0: u64 = CHILD_CR0 | CR0_NE | CR0_PG;

/// The CR4 bits that hv refuses a child: the children's own (`CHILD_CR4`), and VMXE and SMXE. The
/// children's CPUID hides each one's feature: they're exactly the enables whose features hv-abi's
/// offer leaves out (`CR4_FEATURES`, checked at build time).
pub const HIDDEN_CR4: u64 = CHILD_CR4 | CR4_VMXE | CR4_SMXE;

/// The CR4 bits that hv owns for children: those that it refuses them (`HIDDEN_CR4`), whose shadow
/// is always 0, and MCE (`CHILD_MCE`), whose shadow is what the child wrote.
pub const OWNED_CR4: u64 = HIDDEN_CR4 | CHILD_MCE;

/// The CR4 that a child runs with where it reads `value`, on a backend that keeps the bits `fixed`
/// set (`ControlBlock::fixed`): `value`, but for the bits that hv owns, of which MCE and `fixed`
/// are set and the others clear.
pub open spec fn spec_cr4_run(value: u64, fixed: u64) -> u64 {
    (value & !OWNED_CR4) | CHILD_MCE | fixed
}

/// `spec_cr4_run`, for hv's code.
#[verifier::when_used_as_spec(spec_cr4_run)]
pub fn cr4_run(value: u64, fixed: u64) -> (r: u64)
    ensures
        r == cr4_run(value, fixed),
{
    (value & !OWNED_CR4) | CHILD_MCE | fixed
}

/// What hv does with a child's MOV to CR0 that exits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cr0Write {
    /// The instruction raises #GP, and nothing changes.
    Gp,
    /// The child runs with CR0 `actual`, reads its owned bits from `shadow`, and has IA32_EFER
    /// `efer`, whose LMA follows the new PG, which activates or deactivates IA-32e mode. If the
    /// write turned paging on or off (`paging`), the processor drops the VP's guest-linear
    /// translations, as hv's run then does.
    Set { shadow: u64, actual: u64, efer: u64, paging: bool },
}

/// Whether MOV to CR0 with source `value` faults in state `s` (hv-hwspec's `mov_to_cr0_faults`).
fn cr0_faults(s: &CrState, value: u64) -> (f: bool)
    ensures
        f == mov_to_cr0_faults(*s, value),
{
    proof {
        assert(1u64 << 0u64 == 1 && 1u64 << 5u64 == 0x20 && 1u64 << 8u64 == 0x100) by (bit_vector);
        assert(1u64 << 10u64 == 0x400 && 1u64 << 16u64 == 0x1_0000) by (bit_vector);
        assert(1u64 << 17u64 == 0x2_0000 && 1u64 << 23u64 == 0x80_0000) by (bit_vector);
        assert(1u64 << 29u64 == 0x2000_0000 && 1u64 << 30u64 == 0x4000_0000) by (bit_vector);
        assert(1u64 << 31u64 == 0x8000_0000) by (bit_vector);
    }
    let pg = value & 0x8000_0000 != 0;
    let activates = s.efer & 0x100 != 0 && s.cr0 & 0x8000_0000 == 0 && pg;
    let mode64 = s.efer & 0x400 != 0 && s.cs_l;
    value >> 32 != 0 || (pg && value & 1 == 0) || (value & 0x2000_0000 != 0 && value & 0x4000_0000
        == 0) || (activates && (s.cr4 & 0x20 == 0 || s.cs_l || s.tr_16bit)) || (!pg && (mode64
        || s.cr4 & 0x2_0000 != 0)) || (value & 0x1_0000 == 0 && s.cr4 & 0x80_0000 != 0)
}

/// What hv does with a child's MOV to CR0 of `value` from state `s`, which exited because it
/// changes a bit that hv owns, on a backend that keeps CR0's bits `fixed` set, at most NE
/// (`ControlBlock::fixed`): #GP where hv-hwspec's model says that the processor faults; else the
/// new CR0 (`cr0_after_mov`), with its owned bits in the shadow, and with CD and NW clear and
/// `fixed` set in the CR0 that the child runs with, and IA32_EFER with LMA set to LME ANDed with
/// the new PG (`efer_after_mov_to_cr0`), as the processor applies it. A write that turns on 32-bit
/// PAE paging takes effect too, and the run's next entry refuses the VP, as DispatchVp does
/// (`dispatch::pae_paging`). Only PG of `s.cr0` matters, which the child runs with as its shadow
/// holds it, so `s.cr0` may be the CR0 that the child runs with.
pub fn mov_to_cr0(s: &CrState, value: u64, fixed: u64) -> (r: Cr0Write)
    requires
        fixed & !0x20u64 == 0,
    ensures
        mov_to_cr0_faults(*s, value) ==> r is Gp,
        !mov_to_cr0_faults(*s, value) ==> r == (Cr0Write::Set {
            shadow: cr0_after_mov(value) & OWNED_CR0,
            actual: (cr0_after_mov(value) & !CHILD_CR0) | fixed,
            efer: efer_after_mov_to_cr0(*s, value),
            paging: bit(value, 31) != bit(s.cr0, 31),
        }),
        r matches Cr0Write::Set { actual, .. } ==> actual & CHILD_CR0 == 0 && actual & fixed
            == fixed,
{
    if cr0_faults(s, value) {
        return Cr0Write::Gp;
    }
    let (cr0, efer) = (s.cr0, s.efer);
    proof {
        assert(1u64 << 31u64 == 0x8000_0000 && 1u64 << 8u64 == 0x100) by (bit_vector);
        assert((value ^ cr0) & 0x8000_0000 != 0 <==> ((value & 0x8000_0000 != 0) != (cr0
            & 0x8000_0000 != 0))) by (bit_vector);
    }
    let paging = (value ^ cr0) & 0x8000_0000 != 0;
    let efer = if efer & 0x100 != 0 && value & 0x8000_0000 != 0 {
        efer | 0x400
    } else {
        efer & !0x400u64
    };
    let after = (value & 0xe005_003f) | 0x10;
    let actual = (after & !CHILD_CR0) | fixed;
    proof {
        assert(CHILD_CR0 == 0x6000_0000) by (compute_only);
        assert(((after & !0x6000_0000u64) | fixed) & 0x6000_0000u64 == 0) by (bit_vector)
            requires
                fixed & !0x20u64 == 0,
        ;
        assert(((after & !0x6000_0000u64) | fixed) & fixed == fixed) by (bit_vector);
    }
    Cr0Write::Set { shadow: after & OWNED_CR0, actual, efer, paging }
}

/// The CR4 bits that a child's MOV may set: bits 10:0, and the enables of the features that hv
/// offers children and hv's CPUs have (hv-spec's `exit::handled::cr::child_cr4_features`), by
/// their CPUID (`Blocks::cpuid`).
pub fn cr4_settable<B: ControlBlock, M: Blocks<B>>() -> (r: u64)
    ensures
        r == cr4_supported(child_cr4_features()),
{
    let (one, seven, more) = (M::cpuid(1, 0), M::cpuid(7, 0), M::cpuid(7, 1));
    let umip = gate(bit_set(seven[2], 2), 0x800);
    let la57 = gate(bit_set(seven[2], 16), 0x1000);
    let fsgsbase = gate(bit_set(seven[1], 0), 0x1_0000);
    let pcide = gate(bit_set(one[2], 17), 0x2_0000);
    let osxsave = gate(bit_set(one[2], 26), 0x4_0000);
    let smep = gate(bit_set(seven[1], 7), 0x10_0000);
    let smap = gate(bit_set(seven[1], 20), 0x20_0000);
    let pke = gate(bit_set(seven[2], 3), 0x40_0000);
    let lass = gate(bit_set(more[0], 6), 0x800_0000);
    let lam = gate(bit_set(more[0], 26), 0x1000_0000);
    proof {
        assert(0x7ff | (umip | la57 | 0 | 0 | fsgsbase | pcide | osxsave | 0 | smep | smap) | pke
            | 0 | 0 | 0 | lass | lam | 0 == 0x7ff | umip | la57 | fsgsbase | pcide | osxsave | smep
            | smap | pke | lass | lam) by (bit_vector);
    }
    0x7ff | umip | la57 | fsgsbase | pcide | osxsave | smep | smap | pke | lass | lam
}

/// What hv does with a child's MOV to CR4 that exits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cr4Write {
    /// The instruction raises #GP, and nothing changes.
    Gp,
    /// The child runs with CR4 `actual`, and reads its owned bits from `shadow`.
    Set { shadow: u64, actual: u64 },
}

/// What hv does with a child's MOV to CR4 of `value` from state `s`, which exited because it
/// changes a bit that hv owns, where it may set the bits `settable` (`cr4_settable`), on a backend
/// that keeps CR4's bits `fixed` set (`ControlBlock::fixed`): #GP where hv-hwspec's model says that
/// a processor faults without the features that hv hides; else the new CR4, with its owned bits in
/// the shadow, and as hv sets them in the CR4 that the child runs with (`cr4_run`). The bits of CR0
/// and CR4 that decide this are the child's own, so `s` may hold the ones that it runs with.
pub fn mov_to_cr4(s: &CrState, value: u64, settable: u64, fixed: u64) -> (r: Cr4Write)
    requires
        settable == cr4_supported(child_cr4_features()),
    ensures
        mov_to_cr4_faults(child_cr4_features(), *s, value) ==> r is Gp,
        !mov_to_cr4_faults(child_cr4_features(), *s, value) ==> r == (Cr4Write::Set {
            shadow: value & OWNED_CR4,
            actual: cr4_run(value, fixed),
        }),
{
    proof {
        crate::child::proofs::lemma_cr4_taken(value);
        assert(HIDDEN_CR4 == 0x1_0388_6000) by (compute_only);
        assert(value & 0x1_0388_6000u64 == 0 ==> value & (1u64 << 23u64) == 0) by (bit_vector);
        assert(1u64 << 5u64 == 0x20 && 1u64 << 10u64 == 0x400) by (bit_vector);
        assert(1u64 << 12u64 == 0x1000 && 1u64 << 17u64 == 0x2_0000) by (bit_vector);
    }
    let ia32e = s.efer & 0x400 != 0;
    let la57 = (value & 0x1000 != 0) != (s.cr4 & 0x1000 != 0);
    let pcide = value & 0x2_0000 != 0 && s.cr4 & 0x2_0000 == 0;
    if value & !settable != 0 || (ia32e && (value & 0x20 == 0 || la57)) || (pcide && (!ia32e
        || s.cr3 & 0xfff != 0)) {
        Cr4Write::Gp
    } else {
        Cr4Write::Set { shadow: value & OWNED_CR4, actual: cr4_run(value, fixed) }
    }
}

/// What hv does with a child's MOV to CR8 of `value`: the task priority that the VP's record holds
/// next, or `None` where the instruction raises #GP, for a value beyond bits 3:0 (SDM Vol. 3A
/// §11.8.6.1).
pub fn mov_to_cr8(value: u64) -> (r: Option<u8>)
    ensures
        r == (if value >> 4 == 0 {
            Some(value as u8)
        } else {
            None::<u8>
        }),
        r matches Some(v) ==> v < 16,
{
    if value >> 4 == 0 {
        proof {
            assert(value >> 4 == 0 ==> value < 16) by (bit_vector);
        }
        Some(value as u8)
    } else {
        None
    }
}

/// What hv does with a child's XSETBV with ECX = `ecx` and EDX:EAX = `value`, for a VP whose
/// CPUID table enables the XSAVE components `enabled` on a processor that supports `host`
/// (CPUID.(EAX=0DH,ECX=0):EDX:EAX): the XCR0 to load, or `None` where the instruction raises #GP,
/// as hv-hwspec's model says for the components that the VP may enable. So a child's XCR0
/// enables only components that its CPUID enables, that the processor supports, and that its
/// XSAVE area holds (`CHILD_XSTATE`).
pub fn xsetbv(ecx: u32, value: u64, enabled: u64, host: u64) -> (r: Option<u64>)
    ensures
        r == (if xsetbv_faults(ecx, value, enabled & host & CHILD_XSTATE) {
            None::<u64>
        } else {
            Some(value)
        }),
        r matches Some(v) ==> v & !(enabled & host & CHILD_XSTATE) == 0,
{
    match exits::xsetbv(ecx, value, enabled & host & CHILD_XSTATE) {
        Effect::SetXcr0(v) => Some(v),
        _ => None,
    }
}

/// What the CPUs that run children take in the values of `switch::SWITCHED_MSRS`, which they
/// share: whether they have 5-level paging (`la57`, whatever CR4.LA57 says), so that WRMSR takes
/// 57-bit canonical addresses rather than 48-bit ones, and whether they reserve IA32_STAR's bits
/// 31:0 (`star_low_reserved`), as Intel 64 processors do (WRMSR raises #GP on them, as under
/// WHPX), whereas AMD's hold the legacy-mode SYSCALL target EIP there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MsrRules {
    pub la57: bool,
    pub star_low_reserved: bool,
}

/// `v` is canonical for linear addresses of 57 bits if `la57`, else of 48 bits: its bits 63 down
/// to the width less one are all equal.
pub open spec fn canonical_for(v: u64, la57: bool) -> bool {
    if la57 {
        v >> 56 == 0 || v >> 56 == 0xff
    } else {
        v >> 47 == 0 || v >> 47 == 0x1_ffff
    }
}

/// Whether `v` is canonical for the CPUs' linear addresses, as WRMSR checks the MSRs that hold
/// them (`canonical_for`).
fn canonical(v: u64, la57: bool) -> (c: bool)
    ensures
        c == canonical_for(v, la57),
{
    if la57 {
        let top = v >> 56;
        top == 0 || top == 0xff
    } else {
        let top = v >> 47;
        top == 0 || top == 0x1_ffff
    }
}

/// Values of IA32_STAR, IA32_LSTAR, IA32_CSTAR, IA32_FMASK, IA32_KERNEL_GS_BASE, IA32_TSC_AUX,
/// and IA32_XSS, `switch::SWITCHED_MSRS`, that WRMSR takes on CPUs with rules `rules`: STAR's bits
/// 31:0 clear where they're reserved; addresses in LSTAR, CSTAR, and KERNEL_GS_BASE canonical;
/// bits 63:32 of FMASK and TSC_AUX clear; and no supervisor state in XSS, which the children's
/// CPUID hides.
pub open spec fn msr_values_ok(
    star: u64,
    lstar: u64,
    cstar: u64,
    fmask: u64,
    kernel_gs_base: u64,
    tsc_aux: u64,
    xss: u64,
    rules: MsrRules,
) -> bool {
    &&& rules.star_low_reserved ==> star & 0xffff_ffff == 0
    &&& canonical_for(lstar, rules.la57) && canonical_for(cstar, rules.la57)
    &&& canonical_for(kernel_gs_base, rules.la57)
    &&& fmask >> 32 == 0 && tsc_aux >> 32 == 0
    &&& xss == 0
}

/// Whether hv may load `msrs`, a child's values of `switch::SWITCHED_MSRS`, into the CPUs with
/// rules `rules` (`msr_values_ok`). The VMM sets these registers, and a child writes the ones
/// that its MSR policy passes through on its own CPU, so DispatchVp checks them before each run.
pub fn msrs_loadable(msrs: &[u64; 7], rules: MsrRules) -> (ok: bool)
    ensures
        ok == msr_values_ok(msrs[0], msrs[1], msrs[2], msrs[3], msrs[4], msrs[5], msrs[6], rules),
{
    let star = !rules.star_low_reserved || msrs[0] & 0xffff_ffff == 0;
    let canon = canonical(msrs[1], rules.la57) && canonical(msrs[2], rules.la57) && canonical(
        msrs[4],
        rules.la57,
    );
    star && canon && msrs[3] >> 32 == 0 && msrs[5] >> 32 == 0 && msrs[6] == 0
}

/// Whether hv may load into the CPU the registers of a child's VP, from its record, that hv
/// switches in software, but the MSRs, which hv-vp's dispatch checks (`msrs_loadable`), or that VM
/// entry would check too late: an XCR0 that the VP's own XSETBV could load (`xsetbv`), and a CR0
/// and CR4 that the child runs with that set none of the bits that hv keeps clear for it
/// (`CHILD_CR0`, `CHILD_CR4`, and SMXE). The VMM sets these registers; hv's own updates keep them
/// so.
pub fn loadable(xcr0: u64, cr0: u64, cr4: u64, enabled: u64, host: u64) -> (ok: bool)
    ensures
        ok ==> !xsetbv_faults(0, xcr0, enabled & host & CHILD_XSTATE),
        ok ==> xcr0 & !(enabled & host & CHILD_XSTATE) == 0,
        ok ==> cr0 & CHILD_CR0 == 0 && cr4 & (CHILD_CR4 | CR4_SMXE) == 0,
{
    let crs = cr0 & CHILD_CR0 == 0 && cr4 & (CHILD_CR4 | CR4_SMXE) == 0;
    xsetbv(0, xcr0, enabled, host).is_some() && crs
}

/// What hv does with a child's WRMSR of `value` to IA32_XSS, which its MSR policy covers: whether
/// the write succeeds, rather than raising #GP. The children's CPUID hides every supervisor state
/// component, so only 0 is valid.
pub fn write_xss(value: u64) -> (ok: bool)
    ensures
        ok == (value == 0),
{
    value == 0
}

/// IA32_PRED_CMD: a write of its bit 0 is IBPB, which drops the branch predictions trained so far
/// (SDM Vol. 4, Table 2-2). It holds no state, so hv issues the command for a child rather than
/// switching the MSR.
pub const IA32_PRED_CMD: u32 = 0x49;

/// What hv does for a child's access to IA32_PRED_CMD, which its MSR policy covers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PredCmd {
    /// Issue IBPB, and complete the WRMSR.
    Ibpb,
    /// Complete the WRMSR, which commands nothing.
    Nothing,
    /// Raise #GP.
    Gp,
}

/// What hv does with a child's access to IA32_PRED_CMD, a WRMSR of `value` if `write`, else a
/// RDMSR, on a CPU that has IBPB if `has_ibpb`. As on the CPU: the MSR is write-only, its only
/// command is IBPB (bit 0), a write of 0 commands nothing, and a CPU without IBPB has no such MSR.
pub fn pred_cmd(write: bool, value: u64, has_ibpb: bool) -> (c: PredCmd)
    ensures
        c is Ibpb <==> write && has_ibpb && value == 1,
        c is Nothing <==> write && has_ibpb && value == 0,
{
    if !write || !has_ibpb || value > 1 {
        PredCmd::Gp
    } else if value == 1 {
        PredCmd::Ibpb
    } else {
        PredCmd::Nothing
    }
}

/// Whether the children's CPUID announces IBPB (hv-spec's `exit::handled::msr::has_ibpb`): leaf
/// 7's EDX[26] (IBRS_IBPB) or 8000_0008h's EBX[12], as `Blocks::cpuid` gives them, both of which
/// hv's glue clears where a CPU lacks the IBPB that hv's mitigations take. hv takes a child's
/// IBPB only where this says so and the CPU that serves the exit has IBPB, as the model does.
pub fn ibpb_announced<B: ControlBlock, M: Blocks<B>>() -> (r: bool)
    ensures
        r == hv_spec::exit::handled::msr::has_ibpb(),
{
    let edx = M::cpuid(7, 0)[3];
    let ebx = M::cpuid(0x8000_0008, 0)[1];
    proof {
        lemma2_to64();
        assert((edx & 0x400_0000 != 0) == ((edx / 0x400_0000) % 2 == 1)) by (bit_vector);
        assert((ebx & 0x1000 != 0) == ((ebx / 0x1000) % 2 == 1)) by (bit_vector);
    }
    edx & 0x400_0000 != 0 || ebx & 0x1000 != 0
}

/// IA32_DEBUGCTL, whose writes a child's MSR policy may cover. A child reads it natively, and its
/// value is the VP's, which VM transitions switch.
pub const IA32_DEBUGCTL: u32 = 0x1d9;

/// IA32_DEBUGCTL's LBR (bit 0): the processor records taken branches in its LBR stack.
pub const DEBUGCTL_LBR: u64 = 0x1;

/// IA32_DEBUGCTL's BTF (bit 1): with RFLAGS.TF, the processor single-steps taken branches only.
pub const DEBUGCTL_BTF: u64 = 0x2;

/// Whether a child's WRMSR of `value` to IA32_DEBUGCTL, which its MSR policy covers, completes,
/// rather than raising #GP. hv accepts LBR and BTF and ignores both, so the register reads back 0,
/// as KVM does where it doesn't virtualize them: hv switches no LBR stack for children, and
/// hv-spec's model of a VP has no IA32_DEBUGCTL, while VM entry's checks read BTF (SDM Vol. 3C
/// §29.3.1.5), so a BTF that the model can't see would let DispatchVp refuse a VP that the model
/// can enter. A child's single steps over branches only (Linux's `PTRACE_SINGLEBLOCK`) then step
/// over every instruction. Any other bit raises #GP: the bits that the CPU reserves, and those of
/// the features that hv keeps from children, such as the branch trace store and bus-lock detection.
pub open spec fn debugctl_ok(value: u64) -> bool {
    value & !(DEBUGCTL_LBR | DEBUGCTL_BTF) == 0
}

/// `debugctl_ok`: whether a child's WRMSR of `value` to IA32_DEBUGCTL completes, leaving the
/// register 0.
pub fn write_debugctl(value: u64) -> (ok: bool)
    ensures
        ok == debugctl_ok(value),
{
    value & !(DEBUGCTL_LBR | DEBUGCTL_BTF) == 0
}

} // verus!

/// Each CR4 enable but PCE, whose RDPMC every processor has, with the feature that it turns on: the
/// enable's bit, the children's CPUID offer of the feature's leaf and register (hv-abi's
/// `LEAF_*_OFFERED`), and the feature's bit there. hv-spec's `abi::registers::cr4_allowed` gates
/// the enables that a VMM may set on the same bits, and its `child_cr4_features` those that a
/// child's own MOV may set where it exits, so a change to the offer moves all three: this table
/// moves `HIDDEN_CR4`, and the other two need the same change, or a VMM couldn't set back a CR4
/// that its child set itself. CET has two features, shadow stacks and indirect branch tracking, and
/// an offer of only one of them, such as AMD's shadow stacks alone, fails the build on purpose: it
/// needs a decision first, whether the child gets CR4.CET and which S_CET and U_CET bits it sets.
const CR4_FEATURES: [(u32, u32, u32); 28] = {
    use hv_abi_verus::policy::{LEAF_1_OFFERED, LEAF_7_0_OFFERED, LEAF_7_1_OFFERED};
    let (eax, ebx, ecx, edx) = (0, 1, 2, 3);
    [
        (0, LEAF_1_OFFERED[edx], 1),     // VME: VME
        (1, LEAF_1_OFFERED[edx], 1),     // PVI: VME
        (2, LEAF_1_OFFERED[edx], 4),     // TSD: TSC
        (3, LEAF_1_OFFERED[edx], 2),     // DE: DE
        (4, LEAF_1_OFFERED[edx], 3),     // PSE: PSE
        (5, LEAF_1_OFFERED[edx], 6),     // PAE: PAE
        (6, LEAF_1_OFFERED[edx], 7),     // MCE: MCE
        (7, LEAF_1_OFFERED[edx], 13),    // PGE: PGE
        (9, LEAF_1_OFFERED[edx], 24),    // OSFXSR: FXSR
        (10, LEAF_1_OFFERED[edx], 25),   // OSXMMEXCPT: SSE
        (11, LEAF_7_0_OFFERED[ecx], 2),  // UMIP: UMIP
        (12, LEAF_7_0_OFFERED[ecx], 16), // LA57: LA57
        (13, LEAF_1_OFFERED[ecx], 5),    // VMXE: VMX
        (14, LEAF_1_OFFERED[ecx], 6),    // SMXE: SMX
        (16, LEAF_7_0_OFFERED[ebx], 0),  // FSGSBASE: FSGSBASE
        (17, LEAF_1_OFFERED[ecx], 17),   // PCIDE: PCID
        (18, LEAF_1_OFFERED[ecx], 26),   // OSXSAVE: XSAVE
        (19, LEAF_7_0_OFFERED[ecx], 23), // KL: Key Locker
        (20, LEAF_7_0_OFFERED[ebx], 7),  // SMEP: SMEP
        (21, LEAF_7_0_OFFERED[ebx], 20), // SMAP: SMAP
        (22, LEAF_7_0_OFFERED[ecx], 3),  // PKE: PKU
        (23, LEAF_7_0_OFFERED[ecx], 7),  // CET: CET_SS
        (23, LEAF_7_0_OFFERED[edx], 20), // CET: CET_IBT
        (24, LEAF_7_0_OFFERED[ecx], 31), // PKS: PKS
        (25, LEAF_7_0_OFFERED[edx], 5),  // UINTR: user interrupts
        (27, LEAF_7_1_OFFERED[eax], 6),  // LASS: LASS
        (28, LEAF_7_1_OFFERED[eax], 26), // LAM_SUP: LAM
        (32, LEAF_7_1_OFFERED[eax], 17), // FRED: FRED
    ]
};

// hv refuses exactly the CR4 enables whose features the children's CPUID offer leaves out: refusing
// one whose feature it offers would stop a child that uses the feature, and leaving one out whose
// feature it hides would let a child turn on what its CPUID says it lacks.
const _: () = {
    let mut covered = 0u64;
    let mut i = 0;
    while i < CR4_FEATURES.len() {
        let (enable, offer, feature) = CR4_FEATURES[i];
        assert!((offer & (1 << feature) != 0) == (HIDDEN_CR4 & (1 << enable) == 0));
        covered |= 1 << enable;
        i += 1;
    }
    assert!(HIDDEN_CR4 & !covered == 0);
};
