// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Machine checks outside the root (docs/architecture/crash-diagnostics.md, "Machine checks"). The
//! root keeps its own: hv passes the machine-check banks and #MC through to it. A machine check
//! that interrupts hv, or a child, which always intercepts #MC, stops hv through the fatal path,
//! and its report includes the machine-check architecture's registers, which [`report`] logs.

use hv_intrinsics::{cpu, msr};

use crate::log::error;

/// IA32_MCG_CAP, whose low byte counts the banks, and IA32_MCG_STATUS (SDM Vol. 3B §17.3.1).
const IA32_MCG_CAP: u32 = 0x179;
const IA32_MCG_STATUS: u32 = 0x17a;
const MCG_COUNT: u64 = 0xff;
/// Bank `i`'s IA32_MCi_STATUS, then IA32_MCi_ADDR and IA32_MCi_MISC, at `0x401 + 4 * i` on
/// (SDM Vol. 3B §17.3.2).
const IA32_MC0_STATUS: u32 = 0x401;
/// IA32_MCi_STATUS's flags: the bank holds an error (VAL), its MISC register holds a value (MISCV),
/// and its ADDR register does (ADDRV).
const MCI_STATUS_VAL: u64 = 1 << 63;
const MCI_STATUS_MISCV: u64 = 1 << 59;
const MCI_STATUS_ADDRV: u64 = 1 << 58;
/// CPUID.01H:EDX\[7\] and \[14\]: the processor has machine-check exceptions and the machine-check
/// architecture.
const CPUID_MCE_MCA: u32 = (1 << 7) | (1 << 14);

/// Logs the machine-check architecture's global status and every bank that holds an error, for a
/// machine check's report. It reads the registers only where CPUID says that they exist.
pub fn report() {
    if cpu::cpuid(1, 0).edx & CPUID_MCE_MCA != CPUID_MCE_MCA {
        error!("machine check: the processor has no machine-check architecture");
        return;
    }
    // SAFETY: CPUID says that the processor has the machine-check architecture, which has both
    // global registers; reading them changes nothing.
    let (cap, global) = unsafe { (msr::read(IA32_MCG_CAP), msr::read(IA32_MCG_STATUS)) };
    let banks = (cap & MCG_COUNT) as u32;
    error!("machine check: MCG_STATUS {global:#x}, {banks} banks");
    let mut errors = 0;
    for bank in 0..banks {
        let status_msr = IA32_MC0_STATUS + 4 * bank;
        // SAFETY: MCG_CAP counts the bank, so its status register exists; reading it changes
        // nothing.
        let status = unsafe { msr::read(status_msr) };
        if status & MCI_STATUS_VAL == 0 {
            continue;
        }
        errors += 1;
        // SAFETY: the bank's status says that its address and miscellaneous registers hold values;
        // reading them changes nothing.
        let address =
            (status & MCI_STATUS_ADDRV != 0).then(|| unsafe { msr::read(status_msr + 1) });
        // SAFETY: as above.
        let misc = (status & MCI_STATUS_MISCV != 0).then(|| unsafe { msr::read(status_msr + 2) });
        error!(
            "machine check: bank {bank}: status {status:#018x}, address {:#x}, misc {:#x}",
            address.unwrap_or(0),
            misc.unwrap_or(0)
        );
    }
    if errors == 0 {
        error!("machine check: no bank holds an error");
    }
}
