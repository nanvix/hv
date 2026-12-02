// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use super::*;

/// What nested VMX under QEMU/WHPX reports, the same on every CPU (docs/nested-probe.md).
const NESTED: Raw = Raw {
    cpuid_1_ecx: 0xf7fa_3223,
    cpuid_7_ebx: 0x219c_27ab,
    cpuid_7_1_eax: 0x0000_0810,
    cpuid_80000001_edx: 0x2c10_0800,
    cpuid_80000008_eax: 0x0000_3028,
    tme_activate: 0,
    basic: 0x01d8_1000_0000_0001,
    controls: Controls {
        pinbased: 0x0000_003f_0000_0016,
        procbased: 0xf7f9_fffe_2401_e5f2,
        exit: 0x103f_ffff_0003_6fff,
        entry: 0x0010_f3ff_0000_11ff,
    },
    true_controls: Controls {
        pinbased: 0x0000_003f_0000_0016,
        procbased: 0xf7f9_fffe_2400_65f2,
        exit: 0x103f_ffff_0003_6ffb,
        entry: 0x0010_f3ff_0000_11fb,
    },
    procbased2: 0x0650_18ae_0000_0000,
    ept_vpid_cap: 0x0000_0f01_06f3_4041,
    misc: 0x60,
    cr0_fixed0: 0x8000_0021,
    cr0_fixed1: 0xffff_ffff,
    cr4_fixed0: 0x2000,
    cr4_fixed1: 0x00b7_2fff,
};

#[test]
fn nested_vmx_has_what_hv_needs() {
    let caps = discover(&NESTED).unwrap();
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

type Case = (fn(&mut Raw), Missing);

#[test]
fn every_requirement_is_checked() {
    let cases: [Case; 19] = [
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
    ];
    for (i, (change, missing)) in cases.into_iter().enumerate() {
        let mut raw = NESTED;
        change(&mut raw);
        assert_eq!(discover(&raw).err(), Some(missing), "case {i}");
    }
}
