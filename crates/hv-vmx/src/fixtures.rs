// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Test fixtures.

use crate::caps::{Controls, Raw};

/// What nested VMX under QEMU/WHPX reports, the same on every CPU (docs/nested-probe.md).
pub const NESTED: Raw = Raw {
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
