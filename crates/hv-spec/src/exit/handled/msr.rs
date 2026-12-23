// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The effect of a child's XSETBV (`xsetbv_effect`), and of its RDMSR or WRMSR of an MSR that its
//! partition's policy covers (`msr_effect`), as hv-vp's `child::msr_exit` and hv's glue
//! (`Host::handle`) answer them. A write that hv takes sets the register where SetVpRegisters
//! would take the value for it, by the VP's CPUID (`abi::registers::valid`): XCR0 as XSETBV allows
//! it, IA32_XSS only to 0, and the MTRRs as `abi::registers::mtrr_valid` says. A read gives the
//! register's value, or the constant that hv answers with. The other writes raise #GP(0).

use vstd::prelude::*;

use hv_abi_verus::register::register_name;

use super::super::{ExitInfo, msr_read, msr_refused, msr_written, wrmsr_value};
use super::{GP_VECTOR, completed, raised, redo};
use crate::abi::registers::{Table, mtrr_valid, xcr0_valid};
use crate::abi::{field, host_cpuid, reg, reg_value};
use crate::prim::*;
use crate::state::*;

pub mod proofs;

verus! {

/// IA32_PRED_CMD, a write-only command MSR: a write of bit 0 is IBPB.
pub spec const IA32_PRED_CMD: nat = 0x49;

/// IA32_SPEC_CTRL.
pub spec const IA32_SPEC_CTRL: nat = 0x48;

/// IA32_DEBUGCTL.
pub spec const IA32_DEBUGCTL: nat = 0x1d9;

/// IA32_XSS, the supervisor XSAVE components that XSAVES and XRSTORS manage.
pub spec const IA32_XSS: nat = 0xda0;

/// IA32_MTRRCAP, the MTRRs' capabilities.
pub spec const IA32_MTRRCAP: nat = 0xfe;

/// AMD's SYSCFG.
pub spec const SYSCFG: nat = 0xc001_0010;

/// What a child reads in IA32_MTRRCAP: the 8 variable ranges that hv keeps (VCNT, bits 7:0), the
/// fixed ranges (FIX, bit 8), and write-combining (WC, bit 10), as hv-vp's `child::mtrr::MTRR_CAP`
/// has it.
pub spec const MTRR_CAP: nat = 0x508;

/// The CPUID table that view `cpuid` gives for the leaves that `abi::registers`' rules for
/// SetVpRegisters' values read the VP's features from: 1, 7 (subleaves 0 and 1), 0Dh (subleaf 0),
/// 8000_0001h, and 8000_0008h.
pub open spec fn view_table(cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat)) -> Table {
    let key = |leaf: nat, subleaf: nat| CpuidKey { leaf, subleaf: Some(subleaf) };
    Map::empty().insert(key(1, 0), cpuid(1, 0)).insert(key(7, 0), cpuid(7, 0)).insert(
        key(7, 1),
        cpuid(7, 1),
    ).insert(key(0xd, 0), cpuid(0xd, 0)).insert(key(0x8000_0001, 0), cpuid(0x8000_0001, 0)).insert(
        key(0x8000_0008, 0),
        cpuid(0x8000_0008, 0),
    )
}

/// The value of ECX in registers `regs`: bits 31:0 of RCX.
pub open spec fn ecx(regs: Regs) -> nat {
    field(reg_value(regs, reg(register_name::RCX)) as nat, 0, 0x1_0000_0000)
}

/// hv's CPUs have IBPB, as hv's mitigations take it (hv-vp's `mitigation::Enumerated::choose`):
/// AMD's leaf 8000_0008h announces it in EBX[12], and Intel's leaf 7 in EDX[26] (IBRS_IBPB), which
/// `abi::host_cpuid` clears where a CPU lacks the IBPB that the mitigations take. This is the IBPB
/// that the children's CPUID announces. hv's glue instead checks the IBPB of the CPU that serves
/// the exit (hv's `mitigation::has_ibpb`), which differs where only a CPU that runs no children
/// lacks it; #2232's proof of the handler aligns the two.
pub open spec fn has_ibpb() -> bool {
    ||| field(host_cpuid((7, 0)).3, 26, 2) == 1
    ||| field(host_cpuid((0x8000_0008, 0)).1, 12, 2) == 1
}

/// The register that holds the MTRR `msr`, if hv keeps it for each VP: IA32_MTRR_DEF_TYPE, the 8
/// variable ranges' IA32_MTRR_PHYSBASEn and IA32_MTRR_PHYSMASKn, and the 11 fixed ranges, in
/// address order, as hv-vp's `child::mtrr::slot` and `tlfs_name` name them.
pub open spec fn mtrr_reg(msr: nat) -> Option<RegId> {
    if msr == 0x2ff {
        Some(reg(register_name::MTRR_DEF_TYPE))
    } else if 0x200 <= msr < 0x210 {
        let n = (msr - 0x200) as nat;
        if n % 2 == 0 {
            Some(reg(register_name::MTRR_PHYS_BASE0) + n / 2)
        } else {
            Some(reg(register_name::MTRR_PHYS_MASK0) + n / 2)
        }
    } else if msr == 0x250 {
        Some(reg(register_name::MTRR_FIX64K_00000))
    } else if msr == 0x258 || msr == 0x259 {
        Some((reg(register_name::MTRR_FIX64K_00000) + 1 + msr - 0x258) as RegId)
    } else if 0x268 <= msr < 0x270 {
        Some((reg(register_name::MTRR_FIX64K_00000) + 3 + msr - 0x268) as RegId)
    } else {
        None
    }
}

/// The effect of a child's XSETBV, which `info` reports, with registers `regs` and CPUID view
/// `cpuid`: with ECX 0, and an EDX:EAX that XCR0 may hold for the VP's features
/// (`abi::registers::xcr0_valid`), XCR0 takes it and the instruction completes; otherwise it
/// raises #GP(0). The checks that come before the exit, of CPL and CR4.OSXSAVE, are the
/// processor's.
#[verifier::opaque]
pub open spec fn xsetbv_effect(
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
) -> Regs {
    let value = wrmsr_value(regs);
    if ecx(regs) == 0 && xcr0_valid(view_table(cpuid), value as int) {
        completed(regs.insert(reg(register_name::XFEM), value as int), info)
    } else {
        raised(regs, GP_VECTOR, Some(0))
    }
}

/// The effect of a child's access to IA32_MTRRCAP, SYSCFG, or an MTRR that hv keeps, `msr`, an
/// RDMSR, or a WRMSR if `write`, on a platform with `backend`: IA32_MTRRCAP reads `MTRR_CAP`, and
/// SYSCFG 0 under SVM, whose CPUs have it; an MTRR reads its register, and a write sets it where
/// SetVpRegisters would take the value (`abi::registers::mtrr_valid`). The other accesses raise
/// #GP(0): a write to IA32_MTRRCAP or SYSCFG, and SYSCFG under VMX.
pub open spec fn mtrr_effect(
    msr: nat,
    write: bool,
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
    backend: Backend,
) -> Regs {
    let value = wrmsr_value(regs);
    if msr == IA32_MTRRCAP && !write {
        msr_read(regs, MTRR_CAP, info)
    } else if msr == SYSCFG && !write && backend == Backend::Svm {
        msr_read(regs, 0, info)
    } else if let Some(id) = mtrr_reg(msr) {
        if !write {
            msr_read(regs, reg_value(regs, id) as nat, info)
        } else if mtrr_valid(view_table(cpuid), id, value as int) {
            msr_written(regs.insert(id, value as int), info)
        } else {
            msr_refused(regs, info)
        }
    } else {
        msr_refused(regs, info)
    }
}

/// The effect of a child's RDMSR, or WRMSR if `write`, of `msr`, which its partition's policy
/// covers, as `info` reports it, with registers `regs` and CPUID view `cpuid`, on a platform with
/// `backend`:
/// - a WRMSR to IA32_DEBUGCTL of LBR (bit 0) and BTF (bit 1) at most completes, and leaves the
///   register 0, as a child's always is, since hv accepts both and ignores them (`abi::DEBUGCTL`,
///   hv-vp's `exits::debugctl_ok`); any other bit raises #GP(0);
/// - IA32_SPEC_CTRL exits only where hv doesn't switch it, whose CPUs don't list it, so it raises
///   #GP(0), as on a CPU without it;
/// - IA32_XSS reads its register, and a WRMSR of 0, the only value that the children's CPUID
///   allows, sets it; any other value raises #GP(0);
/// - a WRMSR of 1 to IA32_PRED_CMD runs IBPB, and one of 0 commands nothing: both complete, and
///   change no register, where hv's CPUs have IBPB (`has_ibpb`); any other value, any RDMSR, and
///   any access where they don't have it raise #GP(0);
/// - IA32_MTRRCAP, SYSCFG, and the MTRRs are `mtrr_effect`'s.
///
/// The partition's other MSRs reach the VP natively, the synthetic MSRs have steps of their own
/// (`super::super::page_exit`, `time::time_exit`), and IA32_DEBUGCTL's reads never exit, so the
/// rest keep the registers but for the delivery to redo.
#[verifier::opaque]
pub open spec fn msr_effect(
    msr: nat,
    write: bool,
    info: ExitInfo,
    regs: Regs,
    cpuid: spec_fn(nat, nat) -> (nat, nat, nat, nat),
    policy: Policy,
    backend: Backend,
) -> Regs {
    let value = wrmsr_value(regs);
    let xss = reg(register_name::XSS);
    if msr == IA32_DEBUGCTL && write {
        if value < 4 {
            msr_written(regs, info)
        } else {
            msr_refused(regs, info)
        }
    } else if msr == IA32_SPEC_CTRL {
        msr_refused(regs, info)
    } else if msr == IA32_XSS {
        if !write {
            msr_read(regs, reg_value(regs, xss) as nat, info)
        } else if value == 0 {
            msr_written(regs.insert(xss, 0), info)
        } else {
            msr_refused(regs, info)
        }
    } else if msr == IA32_PRED_CMD {
        if write && has_ibpb() && value <= 1 {
            msr_written(regs, info)
        } else {
            msr_refused(regs, info)
        }
    } else if msr == IA32_MTRRCAP || msr == SYSCFG || mtrr_reg(msr) is Some {
        mtrr_effect(msr, write, info, regs, cpuid, backend)
    } else {
        redo(regs, info)
    }
}

} // verus!
