// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's RDMSR and WRMSR of its MTRRs, of IA32_MTRRCAP, and of AMD's SYSCFG, which hv answers
//! in the run where the partition's MSR policy covers them, rather than its VMM (docs/abi.md,
//! "Registers"). The MTRRs are the VP's registers of their TLFS names, which GetVpRegisters and
//! SetVpRegisters read and write: an RDMSR reads the register, and a WRMSR sets it to a value that
//! SetVpRegisters would take (`vps::policy::mtrr_allows`, hv-spec's `registers::mtrr_valid`), or
//! raises #GP and changes nothing, as the CPU does for a reserved bit or an undefined memory type.
//! IA32_MTRRCAP reads as the 8 variable ranges that hv keeps, the fixed ranges, and write
//! combining, and SYSCFG reads as 0 on CPUs that have it, AMD's and Hygon's (`Host::syscfg`), as
//! OpenVMM's backend answers both. A write to either raises #GP, and so does any access to SYSCFG
//! on CPUs without it. hv's nested tables never take a child's MTRRs into account, so a write
//! changes nothing beyond the register.

use vstd::prelude::*;

use hv_abi_verus::register::register_name as name;
use hv_partition::root::mtrr::{
    DEF_TYPE, FIX4K_C0000, FIX16K_80000, FIX16K_A0000, FIX64K_00000, MTRRCAP, PHYSBASE0,
};
use hv_virt::block::ControlBlock;
#[cfg(verus_keep_ghost)]
use hv_virt::caps::Caps;
use hv_virt::guest::Reg;
#[cfg(verus_keep_ghost)]
use hv_virt::guest::spec::Guest;

use super::Handled;
#[cfg(verus_keep_ghost)]
use super::proofs::lemma_kept;
#[cfg(verus_keep_ghost)]
use super::spec::msr_answered;
use crate::record::Record;
#[cfg(verus_keep_ghost)]
use crate::record::spec::ready;
#[cfg(verus_keep_ghost)]
use crate::root::spec::{completed, with_edx_eax};
use crate::root::{complete, edx_eax};
use crate::vps::policy::mtrr_allows;

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// IA32_MTRRCAP as a child reads it: the 8 variable ranges that hv keeps (VCNT, bits 7:0), the
/// fixed ranges (FIX, bit 8), and write combining (WC, bit 10).
pub const MTRR_CAP: u64 = 0x508;

/// AMD's SYSCFG (APM Vol. 2 §3.2.1), whose MTRR extensions a child doesn't get: it reads as 0.
pub const SYSCFG: u32 = 0xc001_0010;

/// The index in a VP's record's `mtrrs` of MTRR `msr`, if hv keeps it (`spec::slot`).
// The comparisons spell the ranges, and the even MSRs, as `spec::slot` states them.
#[allow(clippy::manual_range_contains, clippy::manual_is_multiple_of)]
pub fn slot(msr: u32) -> (r: Option<usize>)
    ensures
        r == spec::slot(msr),
{
    if msr == DEF_TYPE {
        Some(0)
    } else if PHYSBASE0 <= msr && msr < PHYSBASE0 + 16 {
        let n = (msr - PHYSBASE0) as usize;
        if n % 2 == 0 {
            Some(1 + n / 2)
        } else {
            Some(9 + n / 2)
        }
    } else if msr == FIX64K_00000 {
        Some(17)
    } else if msr == FIX16K_80000 {
        Some(18)
    } else if msr == FIX16K_A0000 {
        Some(19)
    } else if FIX4K_C0000 <= msr && msr < FIX4K_C0000 + 8 {
        Some(20 + (msr - FIX4K_C0000) as usize)
    } else {
        None
    }
}

/// The TLFS name of the MTRR at index `k` of a VP's record's `mtrrs` (`spec::tlfs_name`).
fn name(k: usize) -> (n: u32)
    requires
        k < 28,
    ensures
        n as nat == spec::tlfs_name(k as int),
{
    if k == 0 {
        name::MTRR_DEF_TYPE.0
    } else if k < 9 {
        name::MTRR_PHYS_BASE0.0 + (k - 1) as u32
    } else if k < 17 {
        name::MTRR_PHYS_MASK0.0 + (k - 9) as u32
    } else {
        name::MTRR_FIX64K_00000.0 + (k - 17) as u32
    }
}

/// Whether hv answers a child's accesses to MSR `msr` in the run where the partition's MSR policy
/// covers it (`spec::answered`): IA32_MTRRCAP, SYSCFG, or an MTRR that hv keeps.
pub fn answered(msr: u32) -> (r: bool)
    ensures
        r == spec::answered(msr),
{
    proof {
        reveal(spec::answered);
    }
    msr == MTRRCAP || msr == SYSCFG || slot(msr).is_some()
}

/// Completes the RDMSR of `len` bytes that reads `v`, in EDX:EAX, through a block with EDX:EAX
/// loaded (`msr_answered`).
fn read<B: ControlBlock>(block: &mut B, v: u64, len: u8)
    ensures
        final(block).guest() == completed(with_edx_eax(old(block).guest(), v), len),
        exists|mid: B| #[trigger] msr_answered(*old(block), mid, *final(block), v, len),
        final(block).placement() == old(block).placement(),
        old(block).canonical() ==> final(block).canonical(),
        forall|c: Caps| #[trigger] final(block).filter_ok(c) == old(block).filter_ok(c),
{
    let ghost before = *block;
    block.set_reg(Reg::Gpr(0), v & 0xffff_ffff);
    block.set_reg(Reg::Gpr(2), v >> 32);
    proof {
        assert(block.guest() == with_edx_eax(before.guest(), v));
    }
    let ghost mid = *block;
    complete(block, len);
    proof {
        assert(msr_answered(before, mid, *block, v, len));
    }
}

/// Record `new` is `old` but for its MTRRs and its block, in which hv completed the VP's
/// instruction of `len` bytes from guest `g`, `old`'s or `old`'s with EDX:EAX loaded. So it's still
/// well-formed (`Record::wf`), and a ready block stays ready: neither step writes a register that
/// they read. Its own lemma, so that `access`'s proof doesn't look through the registers written.
proof fn lemma_completed<B: ControlBlock>(old: Record<B>, new: Record<B>, g: Guest, len: u8)
    requires
        old.wf(),
        g == old.block.guest() || exists|v: u64| g == #[trigger] with_edx_eax(old.block.guest(), v),
        new == (Record { block: new.block, mtrrs: new.mtrrs, ..old }),
        new.block.placement() == old.block.placement(),
        new.block.guest() == completed(g, len),
        old.block.canonical() ==> new.block.canonical(),
        forall|c: Caps| #[trigger] new.block.filter_ok(c) == old.block.filter_ok(c),
    ensures
        new.wf(),
        forall|caps: Caps| ready(old.block, caps) ==> #[trigger] ready(new.block, caps),
{
    assert forall|caps: Caps| ready(old.block, caps) implies #[trigger] ready(new.block, caps) by {
        lemma_kept(old.block, new.block, caps);
    }
}

/// Handles the child's RDMSR, or its WRMSR if `write`, of MSR `msr`, of `len` bytes, on CPUs that
/// have SYSCFG if `syscfg` (`spec::access`): one that hv answers (`answered`), which the
/// partition's MSR policy covers. It changes only the VP's control block and MTRRs, and a ready
/// block stays ready.
pub fn access<B: ControlBlock>(
    rec: &mut Record<B>,
    msr: u32,
    write: bool,
    len: u8,
    syscfg: bool,
) -> (h: Handled)
    requires
        old(rec).wf(),
    ensures
        (final(rec).block.guest(), final(rec).mtrrs@, h) == spec::access(
            old(rec).block.guest(),
            old(rec).mtrrs@,
            old(rec).limits,
            msr,
            write,
            len,
            syscfg,
        ),
        *final(rec) == (Record { block: final(rec).block, mtrrs: final(rec).mtrrs, ..*old(rec) }),
        final(rec).wf(),
        final(rec).block.placement() == old(rec).block.placement(),
        final(rec).block.guest().intercepts == old(rec).block.guest().intercepts,
        final(rec).keeps_areas(*old(rec)),
        forall|caps: Caps| ready(old(rec).block, caps) ==> #[trigger] ready(final(rec).block, caps),
        spec::answered(msr) ==> !(h is Vmm),
        !(write && h is Done) ==> final(rec).mtrrs == old(rec).mtrrs,
        !write && h is Done ==> exists|mid: B| #[trigger]
            msr_answered(
                old(rec).block,
                mid,
                final(rec).block,
                spec::read(old(rec).mtrrs@, msr),
                len,
            ),
{
    proof {
        reveal(spec::access);
        reveal(spec::answered);
    }
    let ghost before = *rec;
    let gp = Handled::Raise { vector: 13, error_code: Some(0) };
    let h = if msr == MTRRCAP || msr == SYSCFG {
        if write || msr == SYSCFG && !syscfg {
            gp
        } else {
            let v = if msr == MTRRCAP {
                MTRR_CAP
            } else {
                0
            };
            read(&mut rec.block, v, len);
            proof {
                assert(v == spec::read(before.mtrrs@, msr));
            }
            Handled::Done
        }
    } else if let Some(k) = slot(msr) {
        if !write {
            let v = rec.mtrrs[k];
            read(&mut rec.block, v, len);
            proof {
                assert(v == spec::read(before.mtrrs@, msr));
            }
            Handled::Done
        } else {
            let v = edx_eax(&rec.block);
            if mtrr_allows(&rec.limits, name(k), v) {
                rec.mtrrs[k] = v;
                complete(&mut rec.block, len);
                Handled::Done
            } else {
                gp
            }
        }
    } else {
        Handled::Vmm
    };
    proof {
        if h is Done {
            let (g, v) = (before.block.guest(), spec::read(before.mtrrs@, msr));
            if write {
                lemma_completed(before, *rec, g, len);
            } else {
                lemma_completed(before, *rec, with_edx_eax(g, v), len);
            }
        }
    }
    h
}

} // verus!
