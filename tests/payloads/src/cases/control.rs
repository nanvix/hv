// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Control registers. Under hv, the root's CR4 can't enable VMX, SMX, or user interrupts, which
//! read 0, and its CR0.NE stays set (docs/PLAN.md section 4.3, `root-vmx`). In both environments,
//! CPUID reports the root's own CR4.OSXSAVE and CR4.PKE, which user space reads before it uses
//! XGETBV or protection keys.

use crate::catch::{self, GP};
use crate::harness::Harness;
use crate::x86;

/// CR0's NE.
const CR0_NE: u64 = 1 << 5;
/// The CR4 bits that hv keeps clear: VMXE, SMXE, and UINTR.
const CR4_HIDDEN: [(u64, &str); 3] = [
    (1 << 13, "CR4.VMXE reads 0, and setting it raises #GP"),
    (1 << 14, "CR4.SMXE reads 0, and setting it raises #GP"),
    (1 << 25, "CR4.UINTR reads 0, and setting it raises #GP"),
];

/// A CR4 bit that CPUID reports: in the ECX of CPUID leaf `leaf` (subleaf 0), `supported` says that
/// the CPU has the feature, and `reported` is the bit's value.
struct Reported {
    cr4: u64,
    leaf: u32,
    supported: u32,
    reported: u32,
    what: &'static str,
}

/// CR4.OSXSAVE (XSAVE support: CPUID.1:ECX[26], reported in ECX[27]) and CR4.PKE (protection keys:
/// CPUID.(EAX=7,ECX=0):ECX[3], reported in ECX[4]).
const REPORTED: [Reported; 2] = [
    Reported {
        cr4: 1 << 18,
        leaf: 1,
        supported: 1 << 26,
        reported: 1 << 27,
        what: "CPUID's OSXSAVE follows CR4.OSXSAVE",
    },
    Reported {
        cr4: 1 << 22,
        leaf: 7,
        supported: 1 << 3,
        reported: 1 << 4,
        what: "CPUID's OSPKE follows CR4.PKE",
    },
];

pub fn run(h: &mut Harness) {
    let max_leaf = x86::cpuid(0, 0).eax;
    for bit in &REPORTED {
        if bit.leaf > max_leaf || x86::cpuid(bit.leaf, 0).ecx & bit.supported == 0 {
            h.skip(bit.what, "the CPU doesn't have the feature");
        } else {
            h.check(bit.what, follows(bit));
        }
    }
    for (bit, what) in CR4_HIDDEN {
        h.check_under_hv(what, || {
            let cr4 = x86::cr4();
            // SAFETY: the write should fault; if it doesn't, CR4 gets its value back.
            let set = unsafe { catch::write_cr4(cr4 | bit) };
            if set.is_ok() {
                // SAFETY: CR4 gets back the value it had.
                let _ = unsafe { catch::write_cr4(cr4) };
            }
            cr4 & bit == 0 && set.is_err_and(|exception| exception.vector == GP)
        });
    }
    h.check_under_hv("CR0.NE reads 1, and clearing it raises #GP", || {
        let cr0 = x86::cr0();
        // SAFETY: the write should fault; if it doesn't, CR0 gets its value back. The payload uses
        // no x87 instructions, whose error reporting NE sets.
        let cleared = unsafe { catch::write_cr0(cr0 & !CR0_NE) };
        if cleared.is_ok() {
            // SAFETY: CR0 gets back the value it had.
            let _ = unsafe { catch::write_cr0(cr0) };
        }
        cr0 & CR0_NE != 0 && cleared.is_err_and(|exception| exception.vector == GP)
    });
}

/// Whether CPUID reports `bit` as CR4 holds it, after flipping the bit and after flipping it back.
fn follows(bit: &Reported) -> bool {
    let cr4 = x86::cr4();
    let mut follows = true;
    for value in [cr4 ^ bit.cr4, cr4] {
        // SAFETY: the CPU has the feature, and nothing in the payload depends on the bit: it uses no
        // state that XSAVE manages, and it never writes PKRU, whose reset value 0 allows every
        // access. The second write restores CR4.
        let written = unsafe { catch::write_cr4(value) }.is_ok();
        let reported = x86::cpuid(bit.leaf, 0).ecx & bit.reported != 0;
        follows &= written && reported == (value & bit.cr4 != 0);
    }
    follows
}
