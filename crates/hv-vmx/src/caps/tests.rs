// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;
use crate::fixtures::NESTED;

#[test]
fn nested_vmx_has_what_hv_needs() {
    let caps = discover(&NESTED).unwrap();
    assert_eq!(caps.revision(), 1);
    let vmx = caps.vmx();
    assert_eq!(vmx.pinbased, NESTED.true_controls.pinbased);
    assert_eq!(vmx.procbased, NESTED.true_controls.procbased);
    assert_eq!(vmx.exit, NESTED.true_controls.exit);
    assert_eq!(vmx.entry, NESTED.true_controls.entry);
    assert_eq!(
        (vmx.maxphyaddr, vmx.linear_width, vmx.tme_keyid_bits),
        (40, 48, 0)
    );
    assert_eq!(
        (vmx.nx, vmx.lam, vmx.sgx, vmx.rtm),
        (true, false, false, false)
    );
    assert_eq!(vmx.debugctl_supported, 0x3);
}

#[test]
fn tme_key_ids_narrow_the_physical_width() {
    let configured = Raw {
        tme_activate: 6 << 36 | 1,
        ..NESTED
    };
    assert_eq!(discover(&configured).unwrap().vmx().tme_keyid_bits, 6);
    let unconfigured = Raw {
        tme_activate: 6 << 36,
        ..NESTED
    };
    assert_eq!(discover(&unconfigured).unwrap().vmx().tme_keyid_bits, 0);
}

#[test]
fn five_level_paging_widths_are_supported() {
    let la57 = Raw {
        cpuid_80000008_eax: 0x3934,
        ..NESTED
    };
    let caps = discover(&la57).unwrap();
    assert_eq!((caps.vmx().maxphyaddr, caps.vmx().linear_width), (52, 57));
}

#[test]
fn only_an_enumerated_pschange_mc_no_counts() {
    assert!(discover(&NESTED).unwrap().pschange_mc_no());
    let cleared = Raw {
        arch_capabilities: !(1 << 6),
        ..NESTED
    };
    assert!(!discover(&cleared).unwrap().pschange_mc_no());
    // Without CPUID.(EAX=07H,ECX=0):EDX[29], IA32_ARCH_CAPABILITIES doesn't exist, whatever was
    // read for it.
    let unenumerated = Raw {
        cpuid_7_edx: NESTED.cpuid_7_edx & !(1 << 29),
        ..NESTED
    };
    assert!(!discover(&unenumerated).unwrap().pschange_mc_no());
}

#[test]
fn large_leaves_need_pschange_mc_no_on_every_cpu() {
    let enumerated = discover(&NESTED).unwrap();
    let cleared = discover(&Raw {
        arch_capabilities: !(1 << 6),
        ..NESTED
    })
    .unwrap();
    let mut leaves = LargeLeaves::start();
    assert!(leaves.allowed());
    leaves.add(&enumerated);
    assert!(leaves.allowed());
    leaves.add(&cleared);
    assert!(!leaves.allowed());
    leaves.add(&enumerated);
    assert!(!leaves.allowed());
}

#[test]
fn large_leaves_need_2_mib_ept_pages_on_every_cpu() {
    // Nested VMX under WHPX supports 2-MByte EPT pages (IA32_VMX_EPT_VPID_CAP[16]); without them a
    // 2 MiB leaf is an EPT misconfiguration, even where PSCHANGE_MC_NO is enumerated.
    let with = discover(&NESTED).unwrap();
    let without = discover(&Raw {
        ept_vpid_cap: NESTED.ept_vpid_cap & !(1 << 16),
        ..NESTED
    })
    .unwrap();
    assert!(with.large_leaf());
    assert!(without.pschange_mc_no() && !without.large_leaf());
    let mut leaves = LargeLeaves::start();
    leaves.add(&with);
    leaves.add(&without);
    assert!(!leaves.allowed());
}

type Case = (fn(&mut Raw), Missing);

#[test]
fn every_requirement_is_checked() {
    let cases: [Case; 26] = [
        (|r| r.cpuid_1_ecx &= !(1 << 5), Missing::Vmx),
        (|r| r.basic &= !(0xf << 50), Missing::Vmcs),
        (|r| r.basic |= 1 << 48, Missing::Vmcs),
        (|r| r.basic |= 0xfff << 32, Missing::Vmcs),
        (
            |r| r.true_controls.pinbased &= !(1 << 37),
            Missing::PinControls,
        ),
        (
            |r| r.true_controls.procbased |= 1 << 12,
            Missing::ProcControls,
        ),
        (
            |r| r.true_controls.procbased |= 1 << 2,
            Missing::ProcControls,
        ),
        // CR8-load exiting (bit 19), which every child's VMCS sets.
        (
            |r| r.true_controls.procbased &= !(1 << 51),
            Missing::ProcControls,
        ),
        (|r| r.basic &= !(1 << 55), Missing::ProcControls),
        (|r| r.procbased2 &= !(1 << 39), Missing::SecondaryControls),
        (|r| r.true_controls.exit |= 1 << 15, Missing::ExitControls),
        (|r| r.true_controls.entry |= 1 << 9, Missing::EntryControls),
        (
            |r| r.true_controls.entry &= !(1 << 47),
            Missing::EntryControls,
        ),
        (|r| r.ept_vpid_cap &= !(1 << 41), Missing::EptVpid),
        (|r| r.ept_vpid_cap &= !(1 << 14), Missing::EptVpid),
        (|r| r.misc &= !(1 << 5), Missing::Misc),
        (|r| r.cpuid_80000008_eax = 0x3428, Missing::AddressWidths),
        (|r| r.cpuid_80000008_eax = 0x3035, Missing::AddressWidths),
        (
            |r| {
                r.cpuid_80000008_eax = 0x3006;
                r.tme_activate = 6 << 36 | 1;
            },
            Missing::AddressWidths,
        ),
        (|r| r.cpuid_80000008_eax = 0, Missing::AddressWidths),
        (|r| r.cr0_fixed0 |= 1 << 16, Missing::FixedBits),
        (|r| r.cr0_fixed1 &= !0x10, Missing::FixedBits),
        (|r| r.cr0_fixed1 &= !(1 << 16), Missing::FixedBits),
        (|r| r.cr0_fixed1 &= !(1 << 2), Missing::FixedBits),
        (|r| r.cr4_fixed0 |= 1 << 5, Missing::FixedBits),
        (|r| r.cr4_fixed1 &= !0x2000, Missing::FixedBits),
    ];
    for (i, (change, missing)) in cases.into_iter().enumerate() {
        let mut raw = NESTED;
        change(&mut raw);
        assert_eq!(discover(&raw).err(), Some(missing), "case {i}");
    }
}
