// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Control registers. Under hv, the root's CR4 can't enable VMX, SMX, or user interrupts, which
//! read 0, and its CR0.NE stays set (docs/PLAN.md section 4.3, `root-vmx`).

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

pub fn run(h: &mut Harness) {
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
