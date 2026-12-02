// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! MTRRs. hv virtualizes the root's MTRR reads and writes and folds them into the EPT memory types
//! (docs/PLAN.md section 4.3): the root reads back what it wrote, and hv refuses invalid values.
//! Every write follows the SDM's update procedure, as Linux's does on every CPU at boot.

use crate::catch::{self, Exception, GP};
use crate::harness::Harness;
use crate::x86;

/// CPUID.1:EDX: MTRRs exist.
const MTRR: u32 = 1 << 12;
/// CPUID.80000008h:EAX: the physical-address width, in its low byte.
const LEAF_ADDRESS_SIZES: u32 = 0x8000_0008;

const IA32_MTRRCAP: u32 = 0xfe;
const IA32_MTRR_PHYSBASE0: u32 = 0x200;
const IA32_MTRR_FIX64K_00000: u32 = 0x250;
const IA32_MTRR_DEF_TYPE: u32 = 0x2ff;
/// IA32_MTRRCAP's count of variable MTRRs, and its flag for the fixed-range ones.
const VCNT: u64 = 0xff;
const FIX: u64 = 1 << 8;
/// IA32_MTRRCAP's WC support, and its SMRR and PRMRR, which hv hides along with all but 16 of the
/// variable MTRRs at most.
const WC_CAP: u64 = 1 << 10;
const SMRR: u64 = 1 << 11;
const PRMRR: u64 = 1 << 12;
const VCNT_MAX: u64 = 16;
/// IA32_MTRR_DEF_TYPE's enables: the MTRRs, and the fixed-range ones.
const ENABLES: u64 = 1 << 11 | 1 << 10;
/// IA32_MTRR_PHYSMASKn's valid flag.
const VALID: u64 = 1 << 11;
/// CR0's cache disable and not-write-through.
const CD: u64 = 1 << 30;
const NW: u64 = 1 << 29;
/// The memory types UC, WC, and WB, and 2, which is reserved.
const UC: u64 = 0;
const WC: u64 = 1;
const WB: u64 = 6;
const RESERVED: u64 = 2;
/// The range that a free variable MTRR covers during the checks: 2 MiB of the MMIO hole, UC
/// already.
const BASE: u64 = 0xc000_0000;
const SIZE: u64 = 0x20_0000;

pub fn run(h: &mut Harness) {
    if x86::cpuid(1, 0).edx & MTRR == 0 {
        h.skip("MTRRs", "the processor has none");
        return;
    }
    let cap = catch::rdmsr(IA32_MTRRCAP).unwrap_or_default();
    let count = (cap & VCNT) as u32;
    h.check("IA32_MTRRCAP counts variable MTRRs", count > 0);
    h.check_under_hv(
        "IA32_MTRRCAP shows no SMRR or PRMRR, and 16 variable MTRRs at most",
        || cap & (SMRR | PRMRR) == 0 && (cap & VCNT) <= VCNT_MAX,
    );
    h.check_under_hv("writing IA32_MTRRCAP raises #GP", || {
        // SAFETY: IA32_MTRRCAP is read-only, and the write gives it its own value.
        let write = unsafe { catch::wrmsr(IA32_MTRRCAP, cap) };
        write.is_err_and(|exception| exception.vector == GP)
    });
    h.check(
        "IA32_MTRR_DEF_TYPE keeps its value",
        keeps(IA32_MTRR_DEF_TYPE, |value| value),
    );
    // The first 64 KiB, between UC and WB: the payload doesn't use them.
    let first = |value: u64| value & !0xff | if value & 0xff == UC { WB } else { UC };
    if cap & FIX == 0 {
        h.skip("a fixed-range MTRR", "IA32_MTRRCAP has none");
    } else {
        let kept = keeps(IA32_MTRR_FIX64K_00000, first);
        h.check("a fixed-range MTRR keeps a value", kept);
    }
    let readable =
        (0..count).all(|n| catch::rdmsr(base(n)).is_ok() && catch::rdmsr(mask(n)).is_ok());
    h.check("the variable MTRRs read", readable);
    let free = (0..count).find(|&n| catch::rdmsr(mask(n)).is_ok_and(|mask| mask & VALID == 0));
    let Some((n, Ok(original))) = free.map(|n| (n, catch::rdmsr(base(n)))) else {
        h.skip("a variable MTRR", "none is free");
        return;
    };
    let width = x86::cpuid(LEAF_ADDRESS_SIZES, 0).eax & 0xff;
    let range = !(SIZE - 1) & ((1 << width) - 1);
    h.check(
        "a variable MTRR's base keeps a value",
        keeps(base(n), |_| BASE | UC),
    );
    // SAFETY: while the mask is valid, the MTRR covers a range that is UC already.
    let covered = wrote(unsafe { write(base(n), BASE | UC) }) && keeps(mask(n), |_| range | VALID);
    // With its mask still valid, the MTRR's old base could cover memory in use.
    let freed = catch::rdmsr(mask(n)).is_ok_and(|mask| mask & VALID == 0);
    // SAFETY: the free MTRR gets its base back.
    let restored = freed && wrote(unsafe { write(base(n), original) });
    let restored = restored && catch::rdmsr(base(n)) == Ok(original);
    h.check("a variable MTRR's mask keeps a value", covered && restored);
    if !restored {
        return;
    }
    let refuses = |memory_type: u64| {
        // SAFETY: the write should fault. The MTRR stays free either way, and gets its base back.
        let result = unsafe { write(base(n), BASE | memory_type) };
        // SAFETY: as above.
        let _ = unsafe { write(base(n), original) };
        let restored = catch::rdmsr(base(n)) == Ok(original);
        matches!(result, Ok(Err(exception)) if exception.vector == GP) && restored
    };
    h.check_under_hv("a reserved memory type raises #GP", || refuses(RESERVED));
    if cap & WC_CAP == 0 {
        h.check_under_hv("WC raises #GP, which IA32_MTRRCAP lacks", || refuses(WC));
    }
}

/// IA32_MTRR_PHYSBASEn and IA32_MTRR_PHYSMASKn.
fn base(n: u32) -> u32 {
    IA32_MTRR_PHYSBASE0 + 2 * n
}

fn mask(n: u32) -> u32 {
    base(n) + 1
}

/// Whether the MTRR `msr` reads back `change(value)` once written with it, and `value` once
/// restored.
fn keeps(msr: u32, change: impl FnOnce(u64) -> u64) -> bool {
    let Ok(value) = catch::rdmsr(msr) else {
        return false;
    };
    let changed = change(value);
    // SAFETY: the callers' changes only touch memory types of memory that the payload doesn't
    // use, or that is UC already, and get undone.
    let kept = wrote(unsafe { write(msr, changed) }) && catch::rdmsr(msr) == Ok(changed);
    // SAFETY: the MTRR gets back the value it had.
    let restored = wrote(unsafe { write(msr, value) }) && catch::rdmsr(msr) == Ok(value);
    kept && restored
}

/// Whether a [`write`] went through, and the procedure around it too.
fn wrote(result: Result<Result<(), Exception>, Exception>) -> bool {
    matches!(result, Ok(Ok(())))
}

/// Writes `value` to the MTRR `msr` with the SDM's update procedure (Vol. 3A, section 14.11.7.2):
/// the caches in no-fill mode and flushed, the TLBs flushed, and the MTRRs disabled around the
/// write. Linux's `cache_disable` and `cache_enable` do the same. The payload runs with interrupts
/// off, and the other CPUs don't touch the memory whose type changes. Returns the write's own
/// outcome, or else the exception that reading IA32_MTRR_DEF_TYPE, or disabling or re-enabling
/// the MTRRs, raised; the caches and the TLBs are back to normal either way.
///
/// # Safety
///
/// The write must only change the memory types of memory that the payload doesn't use.
unsafe fn write(msr: u32, value: u64) -> Result<Result<(), Exception>, Exception> {
    let def_type = catch::rdmsr(IA32_MTRR_DEF_TYPE)?;
    let cr0 = x86::cr0();
    // SAFETY: no-fill mode and the flushes keep memory as it is, and the MTRRs come back on as
    // they were, or as the caller's write to IA32_MTRR_DEF_TYPE sets them.
    unsafe {
        x86::write_cr0(cr0 & !NW | CD);
        x86::wbinvd();
        x86::flush_tlb();
        let written = catch::wrmsr(IA32_MTRR_DEF_TYPE, def_type & !ENABLES)
            .map(|()| catch::wrmsr(msr, value));
        let enable = match written {
            Ok(Ok(())) if msr == IA32_MTRR_DEF_TYPE => value,
            _ => def_type,
        };
        let enabled = catch::wrmsr(IA32_MTRR_DEF_TYPE, enable);
        x86::wbinvd();
        x86::flush_tlb();
        x86::write_cr0(cr0);
        enabled.and(written)
    }
}
