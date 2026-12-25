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

/// `NESTED` with 46-bit physical addresses, whose firmware locked IA32_TME_ACTIVATE with encryption
/// on and `k` key-ID bits, `tdx` of them reserved for TDX.
fn encrypted(k: u64, tdx: u64) -> Raw {
    Raw {
        cpuid_80000008_eax: 0x302e,
        tme_activate: tdx << 36 | k << 32 | 0b11,
        ..NESTED
    }
}

#[test]
fn key_ids_narrow_the_physical_width() {
    let unlocked = Raw {
        tme_activate: encrypted(4, 2).tme_activate & !1,
        ..encrypted(4, 2)
    };
    let locked_and_off = Raw {
        tme_activate: 1,
        ..unlocked
    };
    for (raw, tdx, width) in [
        (encrypted(4, 0), 0, 42),
        (encrypted(6, 2), 2, 40),
        (encrypted(6, 6), 6, 40),
        (encrypted(9, 1), 1, 37),
        // More for TDX than there are, which the SDM rules out.
        (encrypted(2, 6), 6, 40),
        // A single key, which takes no bits.
        (encrypted(0, 0), 0, 46),
        (locked_and_off, 0, 46),
        (unlocked, 0, 46),
    ] {
        let caps = discover(&raw).unwrap();
        let widths = (caps.vmx().tme_keyid_bits, caps.offer().phys_width);
        assert_eq!(widths, (tdx, width), "{:#x}", raw.tme_activate);
    }
    // Of 40 bits, 4 for the key ID leave the 36 that a child's EPT takes.
    let least = Raw {
        cpuid_80000008_eax: 0x3028,
        ..encrypted(4, 0)
    };
    assert_eq!(discover(&least).unwrap().offer().phys_width, 36);
}

#[test]
fn a_cpu_with_other_key_id_bits_is_unlike_this_one() {
    let caps = |k| discover(&encrypted(k, 0)).unwrap();
    assert!(caps(4).same_entry_caps(&caps(4)));
    // VM-entry checks don't tell these two apart.
    assert_eq!(caps(4).vmx().tme_keyid_bits, caps(5).vmx().tme_keyid_bits);
    assert!(!caps(4).same_entry_caps(&caps(5)));
}

#[test]
fn the_pmu_lists_the_freezes_that_hv_tries() {
    for (leaf_a_eax, perf_capabilities, listed) in [
        (0, 0, 0),
        // Version 1, with every other field and every other capability set.
        (0xffff_ff01, !(1 << 12), 0),
        // KVM's guests: version 2, with full-width writes as the only capability.
        (0x0730_0802, 0x2000, 0x800),
        (0, 1 << 12, 0x4000),
        // An 11th-generation Core: version 5, with the freeze in SMM among the capabilities.
        (0x0830_0805, 0xb4c5, 0x4800),
    ] {
        assert_eq!(
            listed_freezes(leaf_a_eax, perf_capabilities),
            listed,
            "{leaf_a_eax:#x}, {perf_capabilities:#x}"
        );
    }
}

#[test]
fn cpus_keep_only_the_debugctl_bits_that_all_of_them_take() {
    let cpu = |freezes| {
        discover(&Raw {
            debugctl_freezes: freezes,
            ..NESTED
        })
        .unwrap()
    };
    // No try makes another bit count.
    assert_eq!(cpu(!0).vmx().debugctl_supported, 0x4803);
    for (one, other, both) in [
        (0x4800, 0x4000, 0x4003),
        (0x800, 0x4000, 0x3),
        (0x4800, 0x4800, 0x4803),
    ] {
        let (mut a, mut b) = (cpu(one), cpu(other));
        assert!(a.same_entry_caps(&b));
        let shared = a.vmx().debugctl_supported & b.vmx().debugctl_supported;
        a.narrow_debugctl(shared);
        b.narrow_debugctl(shared);
        let narrowed = (a.vmx().debugctl_supported, b.vmx().debugctl_supported);
        assert_eq!(narrowed, (both, both), "{one:#x}, {other:#x}");
    }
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
    let cases: [Case; 28] = [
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
        // Key IDs that leave 35 of 40 bits.
        (|r| r.tme_activate = 5 << 32 | 0b11, Missing::AddressWidths),
        (|r| r.cpuid_80000008_eax = 0, Missing::AddressWidths),
        (|r| r.cr0_fixed0 |= 1 << 16, Missing::FixedBits),
        (|r| r.cr0_fixed1 &= !0x10, Missing::FixedBits),
        (|r| r.cr0_fixed1 &= !(1 << 16), Missing::FixedBits),
        (|r| r.cr0_fixed1 &= !(1 << 2), Missing::FixedBits),
        (|r| r.cr4_fixed0 |= 1 << 5, Missing::FixedBits),
        (|r| r.cr4_fixed1 &= !0x2000, Missing::FixedBits),
        (|r| r.cr4_fixed1 &= !0x40, Missing::FixedBits),
    ];
    for (i, (change, missing)) in cases.into_iter().enumerate() {
        let mut raw = NESTED;
        change(&mut raw);
        assert_eq!(discover(&raw).err(), Some(missing), "case {i}");
    }
}
