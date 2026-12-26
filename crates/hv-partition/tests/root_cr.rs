// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The root's control registers: the values it runs with, and the ones it sees.

use hv_partition::root::cpuid::{Config, Regs, view};
use hv_partition::root::cr::{
    CR0_NE, CR4_CET, CR4_FRED, CR4_OWNED, CR4_SMXE, CR4_UINTR, CR4_VMXE, actual_cr0, actual_cr4,
    cr0_owned, cr0_runs, cr0_shadow, cr4_mask, cr4_owned, visible_cr4,
};

#[test]
fn init_state_runs_with_ne_and_vmxe() {
    assert_eq!(actual_cr0(0x6000_0010), 0x6000_0030);
    assert_eq!(actual_cr4(0, CR4_VMXE), 0x2000);
    assert_eq!(visible_cr4(0x2000), 0);
}

#[test]
fn a_linux_root_reads_back_its_own_cr4() {
    let linux = 0x0037_0ee0;
    assert_eq!(actual_cr4(linux, CR4_VMXE), 0x0037_2ee0);
    assert_eq!(visible_cr4(actual_cr4(linux, CR4_VMXE)), linux);
    assert_eq!(actual_cr0(0x8005_0033), 0x8005_0033);
}

/// Under SVM, which fixes no CR4 bit and reserves bit 13, the root runs with its own CR4, and
/// still with NE, as hv's policy keeps it on both backends.
#[test]
fn under_svm_the_root_runs_without_vmxe() {
    let linux = 0x0037_0ee0;
    assert_eq!(actual_cr4(0, 0), 0);
    assert_eq!(actual_cr4(linux, 0), linux);
    assert_eq!(visible_cr4(actual_cr4(linux, 0)), linux);
    assert_eq!(actual_cr0(0x10), 0x30);
}

/// The root's NW lives in its read shadow, which keeps it across entries, while PE and PG follow
/// the CR0 that it runs with, which never has NW.
#[test]
fn the_roots_nw_stays_in_the_read_shadow() {
    assert_eq!(cr0_runs(0x6000_0031), 0x4000_0031);
    assert_eq!(cr0_shadow(0x4000_0031, 0x2000_0000), 0x2000_0021);
    assert_eq!(cr0_shadow(0x8005_0033, 0x2000_0001), 0xa000_0021);
    assert_eq!(cr0_shadow(0x6000_0030, 0), 0x20);
}

/// hv owns NE on both backends, with a read shadow that keeps it set: the root reads NE set, a
/// write that keeps NE changes no owned bit, and one that clears it changes one, so it exits to
/// hv, which raises #GP, rather than running natively or being completed by an SVM backend.
#[test]
fn clearing_the_roots_ne_exits() {
    let owned = cr0_owned(cr0_shadow(0x30, 0));
    assert_eq!(owned.visible(0x30), 0x30);
    assert_eq!((0x30 ^ owned.shadow) & owned.mask, 0);
    assert_eq!((0x10 ^ owned.shadow) & owned.mask, CR0_NE);
}

/// Of the CR4 bits that hv owns, only VMXE, which VMX operation needs, reaches the hardware, and only
/// under VMX, and the root reads none of them.
#[test]
fn hidden_bits_never_reach_the_hardware() {
    assert_eq!(actual_cr4(!0, CR4_VMXE) & CR4_OWNED, 0x2000);
    assert_eq!(actual_cr4(!0, 0) & CR4_OWNED, 0);
    for hidden in [CR4_SMXE, CR4_UINTR, CR4_FRED] {
        assert_eq!(actual_cr4(hidden, CR4_VMXE), 0x2000, "{hidden:#x}");
        assert_eq!(actual_cr4(hidden, 0), 0, "{hidden:#x}");
    }
    assert_eq!(visible_cr4(!0) & CR4_OWNED, 0);
}

/// hv owns CET's bit only where the root's CPUID view hides CET, so that no write that a backend
/// completes can enable it there.
#[test]
fn hv_owns_cet_where_the_view_hides_it() {
    assert_eq!(cr4_mask(false), CR4_OWNED);
    assert_eq!(cr4_mask(true), CR4_OWNED | CR4_CET);
    assert_eq!(cr4_owned(true).mask, 0x1_0280_6000);
    assert_eq!(cr4_owned(false).shadow, 0);
}

/// Each CR4 enable but PCE, whose RDPMC every processor has, with the feature that it turns on: the
/// enable's bit, and the feature's CPUID leaf, subleaf, register (EAX to EDX as 0 to 3), and bit.
/// CET has two features, shadow stacks and indirect-branch tracking.
const CR4_FEATURES: [(u32, u32, u32, usize, u32); 28] = [
    (0, 1, 0, 3, 1),   // VME: VME
    (1, 1, 0, 3, 1),   // PVI: VME
    (2, 1, 0, 3, 4),   // TSD: TSC
    (3, 1, 0, 3, 2),   // DE: DE
    (4, 1, 0, 3, 3),   // PSE: PSE
    (5, 1, 0, 3, 6),   // PAE: PAE
    (6, 1, 0, 3, 7),   // MCE: MCE
    (7, 1, 0, 3, 13),  // PGE: PGE
    (9, 1, 0, 3, 24),  // OSFXSR: FXSR
    (10, 1, 0, 3, 25), // OSXMMEXCPT: SSE
    (11, 7, 0, 2, 2),  // UMIP: UMIP
    (12, 7, 0, 2, 16), // LA57: LA57
    (13, 1, 0, 2, 5),  // VMXE: VMX
    (14, 1, 0, 2, 6),  // SMXE: SMX
    (16, 7, 0, 1, 0),  // FSGSBASE: FSGSBASE
    (17, 1, 0, 2, 17), // PCIDE: PCID
    (18, 1, 0, 2, 26), // OSXSAVE: XSAVE
    (19, 7, 0, 2, 23), // KL: Key Locker
    (20, 7, 0, 1, 7),  // SMEP: SMEP
    (21, 7, 0, 1, 20), // SMAP: SMAP
    (22, 7, 0, 2, 3),  // PKE: PKU
    (23, 7, 0, 2, 7),  // CET: CET_SS
    (23, 7, 0, 3, 20), // CET: CET_IBT
    (24, 7, 0, 2, 31), // PKS: PKS
    (25, 7, 0, 3, 5),  // UINTR: user interrupts
    (27, 7, 1, 0, 6),  // LASS: LASS
    (28, 7, 1, 0, 26), // LAM_SUP: LAM
    (32, 7, 1, 0, 17), // FRED: FRED
];

/// hv owns exactly the CR4 enables whose features the root's CPUID view hides, whether the view
/// hides CET or not (`cr4_mask`): owning one whose feature the view shows would refuse a root that
/// uses the feature, and leaving one unowned whose feature it hides would let the root turn on
/// what its CPUID says it lacks. It's the twin of hv-vp's check of the children's offer.
#[test]
fn hv_owns_exactly_the_cr4_enables_whose_features_the_view_hides() {
    let all = Regs {
        eax: !0,
        ebx: !0,
        ecx: !0,
        edx: !0,
    };
    for hide_cet in [false, true] {
        let config = Config {
            hide_monitor: false,
            rdtscp: true,
            invpcid: true,
            xsaves: true,
            user_wait: true,
            hide_cet,
            hide_tsc_msrs: false,
            hide_rdseed: false,
            cap_addresses: false,
            topology: [0; 6],
            ext_topology: [0; 4],
        };
        let owned = cr4_mask(hide_cet);
        let mut covered = 0u64;
        for (enable, leaf, subleaf, reg, feature) in CR4_FEATURES {
            let r = view(leaf, subleaf, all, 0, config);
            let shown = [r.eax, r.ebx, r.ecx, r.edx][reg] & (1 << feature) != 0;
            assert_eq!(
                shown,
                owned & (1 << enable) == 0,
                "CR4 bit {enable}, hide_cet {hide_cet}"
            );
            covered |= 1 << enable;
        }
        assert_eq!(owned & !covered, 0, "hide_cet {hide_cet}");
    }
}
