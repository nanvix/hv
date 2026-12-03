// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Exceptions: the IDT and the exception capture that the other cases rely on. Under hv, the root
//! takes its exceptions through its own IDT (docs/PLAN.md section 4.3), and hv turns the VMX
//! instructions into #UD (section 9.4, `root-vmx`).

use crate::catch::{self, BP, DE, Exception, GP, PF, UD};
use crate::harness::Harness;
use crate::x86;

/// An address that isn't canonical.
const NONCANONICAL: u64 = 0x8000_0000_0000_0000;
/// An address that the boot page tables don't map: they identity-map the first 4 GiB only.
const UNMAPPED: u64 = 0x1_0000_0000;

pub fn run(h: &mut Harness) {
    h.check_raises("dividing by zero raises #DE", catch::divide(1, 0), DE);
    h.check_raises("INT3 raises #BP", catch::int3(), BP);
    h.check_raises("UD2 raises #UD", catch::ud2(), UD);
    h.check_raises("INT 0x40 reaches its handler", catch::int_0x40(), 0x40);
    // SAFETY: a non-canonical address faults before any access.
    let read = unsafe { catch::read(NONCANONICAL) };
    h.check(
        "a non-canonical read raises #GP(0)",
        read == Err(Exception {
            vector: GP,
            error: 0,
        }),
    );
    // SAFETY: an unmapped address faults before any access.
    let read = unsafe { catch::read(UNMAPPED) };
    h.check(
        "an unmapped read raises #PF for a missing page",
        read == Err(Exception {
            vector: PF,
            error: 0,
        }),
    );
    h.check("#PF reports the address in CR2", x86::cr2() == UNMAPPED);
    h.check_raises("VMXON raises #UD", catch::vmxon(), UD);
}
