// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A processor, a filter's decisions for the accesses that its MSRPM intercepts whatever a policy
//! says, maps that intercept only the x2APIC ICR's writes, and a handle on the machine, for the
//! unit tests.

extern crate std;

use std::boxed::Box;

use hv_intrinsics::hardware::machine::{Handle, start};

use crate::caps::Raw;
use crate::filter::{EferExits, Kept, Maps};

/// A processor with nested paging. Its leaf 8000_000Ah is the one that QEMU's TCG emulates, as the
/// SVM probe read it (docs/nested-svm-probe.md): revision 1, 16 ASIDs, and nested paging, VGIF, and
/// the VMCB address check. The other leaves hold a typical set of features, with a 40-bit physical
/// and a 48-bit linear address width.
pub const NPT: Raw = Raw {
    // XSAVE.
    cpuid_1_ecx: 1 << 26,
    // FSGSBASE, SMEP, INVPCID, and SMAP.
    cpuid_7_ebx: (1 << 0) | (1 << 7) | (1 << 10) | (1 << 20),
    // UMIP.
    cpuid_7_ecx: 1 << 2,
    // XSAVES.
    cpuid_d_1_eax: 1 << 3,
    // SVM.
    cpuid_80000001_ecx: 1 << 2,
    // NX, RDTSCP, and LM.
    cpuid_80000001_edx: (1 << 20) | (1 << 27) | (1 << 29),
    cpuid_80000008_eax: 0x3028,
    cpuid_80000008_ebx: 0,
    cpuid_8000000a_eax: 1,
    cpuid_8000000a_ebx: 16,
    cpuid_8000000a_edx: 0x1001_0001,
    cpuid_80000021_eax: 0,
    syscfg: 0,
    vm_cr: 0,
};

/// What the tests' filters decide for the accesses that the MSRPM intercepts whatever a policy
/// says: each exits to hv's interface.
pub const KEPT: Kept = Kept {
    efer: EferExits {
        read: true,
        write: true,
    },
    debugctl_write: true,
};

/// A handle on the machine, for the claims of the tests' blocks.
pub fn handle() -> Handle {
    // SAFETY: only ghost values come out of it, which the tests don't use, and its code touches no
    // hardware.
    let (core, _, _) = unsafe { start(0, 0) };
    core.handle()
}

/// Maps, which the test leaks, whose only set bit makes the guest's writes of the x2APIC ICR exit,
/// as every filter's must (`Filter::new`): bit 33 of the MSRPM's word 41h, for MSR 830h's writes.
pub fn icr_only() -> &'static Maps {
    // SAFETY: the maps are integers, for which zero is a value.
    let mut maps = Box::new(unsafe { core::mem::zeroed::<Maps>() });
    maps.msr[0x41] = 1 << 33;
    Box::leak(maps)
}
