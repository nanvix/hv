// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! MTRRs. hv virtualizes the root's MTRR reads and writes and folds them into the EPT memory types
//! (docs/PLAN.md section 4.3): the root reads back what it wrote, and hv refuses invalid values.

use crate::catch::{self, GP};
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
/// IA32_MTRRCAP's count of variable MTRRs.
const VCNT: u64 = 0xff;
/// IA32_MTRR_PHYSMASKn's valid flag.
const VALID: u64 = 1 << 11;
/// The memory types UC and WB, and 2, which is reserved.
const UC: u64 = 0;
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
    let count = catch::rdmsr(IA32_MTRRCAP).map_or(0, |cap| cap & VCNT) as u32;
    h.check("IA32_MTRRCAP counts variable MTRRs", count > 0);
    h.check(
        "IA32_MTRR_DEF_TYPE keeps its value",
        keeps(IA32_MTRR_DEF_TYPE, |value| value),
    );
    // The first 64 KiB, between UC and WB: the payload doesn't use them.
    let first = |value: u64| value & !0xff | if value & 0xff == UC { WB } else { UC };
    h.check(
        "a fixed-range MTRR keeps a value",
        keeps(IA32_MTRR_FIX64K_00000, first),
    );
    let free = (0..count).find(|&n| catch::rdmsr(mask(n)).is_ok_and(|mask| mask & VALID == 0));
    let Some((n, original)) = free.and_then(|n| Some((n, catch::rdmsr(base(n)).ok()?))) else {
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
    let covered =
        unsafe { catch::wrmsr(base(n), BASE | UC) }.is_ok() && keeps(mask(n), |_| range | VALID);
    h.check("a variable MTRR's mask keeps a value", covered);
    // SAFETY: the free MTRR gets its base back.
    let _ = unsafe { catch::wrmsr(base(n), original) };
    h.check_under_hv("a reserved memory type raises #GP", || {
        // SAFETY: the write should fault; if it doesn't, the MTRR stays free.
        let write = unsafe { catch::wrmsr(base(n), BASE | RESERVED) };
        write.is_err_and(|exception| exception.vector == GP)
    });
}

/// IA32_MTRR_PHYSBASEn and IA32_MTRR_PHYSMASKn.
fn base(n: u32) -> u32 {
    IA32_MTRR_PHYSBASE0 + 2 * n
}

fn mask(n: u32) -> u32 {
    base(n) + 1
}

/// Whether the MTRR `msr` reads back `change(value)` once written with it. `value` is restored.
fn keeps(msr: u32, change: impl Fn(u64) -> u64) -> bool {
    let Ok(value) = catch::rdmsr(msr) else {
        return false;
    };
    // SAFETY: the callers' changes only touch memory types of memory that the payload doesn't
    // use, or that is UC already, and get undone.
    let kept = unsafe { catch::wrmsr(msr, change(value)) }.is_ok()
        && catch::rdmsr(msr) == Ok(change(value));
    // SAFETY: the MTRR gets back the value it had.
    let _ = unsafe { catch::wrmsr(msr, value) };
    kept
}
