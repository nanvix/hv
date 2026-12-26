// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_partition::root::mtrr::{
    DEF_TYPE, FIX4K_C0000, FIX16K_80000, FIX16K_A0000, FIX64K_00000, MTRRCAP, PHYSBASE0,
};
use hv_virt::guest::spec::Guest;

use super::{MTRR_CAP, SYSCFG};
use crate::child::Handled;
use crate::child::spec::gp;
use crate::root::spec::{completed, edx_eax, with_edx_eax};
use crate::vps::policy::Limits;
use crate::vps::policy::spec::mtrr_allowed;

verus! {

/// The TLFS name of the MTRR at index `k` of a VP's record's `mtrrs`, the register that
/// GetVpRegisters and SetVpRegisters read and write there: IA32_MTRR_DEF_TYPE's at 0, the variable
/// ranges' bases and masks from 1 and 9, and the fixed ranges' from 17. It's what
/// `vps::regs::spec::name_of` says of `Loc::Mtrr(k)` (`vps::regs::proofs::lemma_mtrr_name`),
/// spelled out rather than called: a call from here would move where Verus emits `name_of` in the
/// queries of hv-vp's `vps` module, some of which swing with that order (#2460).
pub open spec fn tlfs_name(k: int) -> nat {
    if k == 0 {
        name::MTRR_DEF_TYPE.0 as nat
    } else if k < 9 {
        (name::MTRR_PHYS_BASE0.0 + k - 1) as nat
    } else if k < 17 {
        (name::MTRR_PHYS_MASK0.0 + k - 9) as nat
    } else {
        (name::MTRR_FIX64K_00000.0 + k - 17) as nat
    }
}

/// The index in a VP's record's `mtrrs` of MTRR `msr`, if hv keeps it, in the ABI's order
/// (`record::Record::mtrrs`): IA32_MTRR_DEF_TYPE at 0, IA32_MTRR_PHYSBASEn and IA32_MTRR_PHYSMASKn
/// of the 8 variable ranges at 1 + n and 9 + n, and the 11 fixed ranges from 17, in address order.
pub open spec fn slot(msr: u32) -> Option<usize> {
    if msr == DEF_TYPE {
        Some(0usize)
    } else if PHYSBASE0 <= msr < PHYSBASE0 + 16 {
        let n = (msr - PHYSBASE0) as usize;
        if n % 2 == 0 {
            Some((1 + n / 2) as usize)
        } else {
            Some((9 + n / 2) as usize)
        }
    } else if msr == FIX64K_00000 {
        Some(17usize)
    } else if msr == FIX16K_80000 {
        Some(18usize)
    } else if msr == FIX16K_A0000 {
        Some(19usize)
    } else if FIX4K_C0000 <= msr < FIX4K_C0000 + 8 {
        Some((20 + msr - FIX4K_C0000) as usize)
    } else {
        None
    }
}

/// hv answers a child's accesses to MSR `msr` in the run where the partition's MSR policy covers
/// it: IA32_MTRRCAP, SYSCFG, and the MTRRs that it keeps. It's opaque, as `access` is, so that the
/// run's exit handling, which only routes them, doesn't unfold it.
#[verifier::opaque]
pub open spec fn answered(msr: u32) -> bool {
    msr == MTRRCAP || msr == SYSCFG || slot(msr) is Some
}

/// The value that hv's answer to a child's RDMSR of MSR `msr`, one that it answers (`answered`),
/// loads, where the VP has MTRRs `mtrrs` and `access` takes the read: `MTRR_CAP` for
/// IA32_MTRRCAP, 0 for SYSCFG, and the MTRR's value in `mtrrs` for an MTRR that hv keeps.
pub open spec fn read(mtrrs: Seq<u64>, msr: u32) -> u64 {
    if msr == MTRRCAP {
        MTRR_CAP
    } else if msr == SYSCFG {
        0
    } else {
        mtrrs[slot(msr)->Some_0 as int]
    }
}

/// Guest `g`, whose VP has MTRRs `mtrrs` and the limits `limits` that its CPUID table sets, once
/// hv answers its RDMSR, or its WRMSR if `write`, of MSR `msr`, of `len` bytes, on CPUs that have
/// SYSCFG if `syscfg`; the VP's MTRRs then; and what hv did:
/// - IA32_MTRRCAP reads `MTRR_CAP`, and SYSCFG 0 where the CPUs have it;
/// - an MTRR that hv keeps reads its value, and a WRMSR of EDX:EAX sets it where SetVpRegisters
///   would take that value for its register (`vps::policy::spec::mtrr_allowed`);
/// - the reads and writes that complete complete the instruction; the others raise #GP and leave
///   the guest and the MTRRs as they were;
/// - any other MSR goes to the VMM.
///
/// It's opaque, so that the run's exit handling, which needs only the frame of `child::mtrr::access`,
/// doesn't unfold it.
#[verifier::opaque]
pub open spec fn access(
    g: Guest,
    mtrrs: Seq<u64>,
    limits: Limits,
    msr: u32,
    write: bool,
    len: u8,
    syscfg: bool,
) -> (Guest, Seq<u64>, Handled) {
    if msr == MTRRCAP || msr == SYSCFG {
        if write || msr == SYSCFG && !syscfg {
            (g, mtrrs, gp())
        } else {
            let v = if msr == MTRRCAP {
                MTRR_CAP
            } else {
                0
            };
            (completed(with_edx_eax(g, v), len), mtrrs, Handled::Done)
        }
    } else {
        match slot(msr) {
            Some(k) => if !write {
                (completed(with_edx_eax(g, mtrrs[k as int]), len), mtrrs, Handled::Done)
            } else if mtrr_allowed(limits, tlfs_name(k as int) as u32, edx_eax(g)) {
                (completed(g, len), mtrrs.update(k as int, edx_eax(g)), Handled::Done)
            } else {
                (g, mtrrs, gp())
            },
            None => (g, mtrrs, Handled::Vmm),
        }
    }
}

} // verus!
