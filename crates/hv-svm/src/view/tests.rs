// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use hv_virt::guest::Owned;

use super::*;

#[test]
fn attributes_round_trip_through_the_vmcb() {
    for a in 0..=0xffff_u64 {
        assert_eq!(attributes(vmcb_attributes(a), reserved(a)), a, "{a:#x}");
    }
}

#[test]
fn the_vmcb_packs_the_descriptors_bits() {
    // 64-bit code (G, L, P, S, and type Bh), and flat data (G, D/B, P, S, and type 3).
    assert_eq!(vmcb_attributes(0xa09b), 0xa9b);
    assert_eq!(attributes(0xc93, 0), 0xc093);
    // VMX's reserved bits 11:8 stay beside the VMCB.
    assert_eq!((vmcb_attributes(0x0f93), reserved(0x0f93)), (0x93, 0xf));
}

#[test]
fn the_interrupt_state_holds_only_the_shadow() {
    assert_eq!((interrupt_state(true), interrupt_state(false)), (1, 0));
}

/// No owned bit.
const NONE: Owned = Owned { mask: 0, shadow: 0 };

#[test]
fn ownership_turns_on_the_cr_intercepts_that_it_needs() {
    // PG, WP, NE, ET, and PE.
    let cr0 = 0x8001_0031;
    assert_eq!(cr_intercepts(NONE, NONE, cr0, 0), (0, 0));
    // PG, owned and read as CR0 holds it: only the selective intercept.
    let pg = Owned {
        mask: 1 << 31,
        shadow: 1 << 31,
    };
    assert_eq!(cr_intercepts(pg, NONE, cr0, 0), (0, CR0_SELECTIVE));
    // PG, read otherwise than CR0 holds it: reads and every write exit too.
    let hidden = Owned {
        mask: 1 << 31,
        shadow: 0,
    };
    assert_eq!(
        cr_intercepts(hidden, NONE, cr0, 0),
        (CR0_READ | CR0_WRITE, CR0_SELECTIVE)
    );
    // TS, which CLTS changes past the selective intercept.
    let ts = Owned {
        mask: 1 << 3,
        shadow: 0,
    };
    assert_eq!(cr_intercepts(ts, NONE, cr0, 0), (CR0_WRITE, CR0_SELECTIVE));
    // CR4's OSXSAVE: every write, and reads while its shadow differs.
    let osxsave = Owned {
        mask: 1 << 18,
        shadow: 1 << 18,
    };
    assert_eq!(cr_intercepts(NONE, osxsave, cr0, 1 << 18), (CR4_WRITE, 0));
    assert_eq!(
        cr_intercepts(NONE, osxsave, cr0, 0),
        (CR4_READ | CR4_WRITE, 0)
    );
}
