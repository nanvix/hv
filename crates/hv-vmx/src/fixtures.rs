// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Test fixtures.

use hv_hwspec::vmx::host::VmcsHost;
use vstd::prelude::Tracked;

use crate::caps::{Controls, Raw, discover};
use crate::vmcs::{Checked, Choice, Unchecked, Vmcs, VmcsRegion, controls, real_mode_guest};

/// A VMCS region at `base`, active nowhere, which no test gives to a processor: its receipt is a
/// stand-in, which plain builds erase.
pub fn region(base: u64) -> VmcsRegion {
    VmcsRegion {
        base,
        cpu: None,
        receipt: Tracked::assume_new(),
    }
}

/// A host state like hv's: long mode with SMEP, SMAP, and VMXE; GDT selectors with RPL 0; and
/// higher-half bases.
pub fn host() -> VmcsHost {
    VmcsHost {
        cr0: 0x8005_0033,
        cr3: 0x0010_0000,
        cr4: 0x0030_26b0,
        rip: 0xffff_ffff_8000_1000,
        cs: 0x08,
        ss: 0x10,
        ds: 0x10,
        es: 0x10,
        fs: 0,
        gs: 0,
        tr: 0x28,
        fs_base: 0,
        gs_base: 0xffff_ffff_8010_0000,
        tr_base: 0xffff_ffff_8020_0000,
        gdtr_base: 0xffff_ffff_8020_1000,
        idtr_base: 0xffff_ffff_8020_2000,
        sysenter_esp: 0,
        sysenter_eip: 0,
        pat: 0x0007_0406_0007_0406,
        efer: 0xd01,
    }
}

/// The root's choice of controls: a write-back 4-level EPT, VPID 1, and bitmaps below 4 GiB.
pub fn root_choice() -> Choice {
    Choice {
        external_interrupts: false,
        idle_exits: false,
        ia32e: false,
        root_vp: true,
        eptp: 0x0020_001e,
        vpid: 1,
        io_bitmap_a: 0x0030_0000,
        io_bitmap_b: 0x0030_1000,
        msr_bitmap: 0x0030_2000,
    }
}

/// An MSR bitmap whose only set bit makes the guest's writes of the x2APIC ICR exit, as every
/// filter's must (`Filter::inv`): bit 48 of word 120h, for MSR 830h in the write bitmap for low
/// MSRs.
pub const ICR_ONLY: [u64; 512] = {
    let mut words = [0; 512];
    words[0x120] = 1 << 48;
    words
};

/// What nested VMX under QEMU/WHPX reports, the same on every CPU (docs/nested-probe.md).
pub const NESTED: Raw = Raw {
    cpuid_1_ecx: 0xf7fa_3223,
    cpuid_7_ebx: 0x219c_27ab,
    cpuid_7_edx: 0xac10_4410,
    cpuid_7_1_eax: 0x0000_0810,
    cpuid_80000001_edx: 0x2c10_0800,
    cpuid_80000008_eax: 0x0000_3028,
    tme_activate: 0,
    // WHPX reports PSCHANGE_MC_NO; the MSR's other bits, which hv doesn't read, are left out.
    arch_capabilities: 1 << 6,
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
    debugctl_freezes: 0,
};

/// The shadow of a clear VMCS with the root's controls, whose guest is in real mode, and whose CR0
/// and CR4 bits hv owns in part.
pub fn shadow() -> Vmcs {
    let caps = discover(&NESTED).unwrap();
    let checked = Checked {
        controls: controls(&caps, &root_choice()),
        host: host(),
        guest: real_mode_guest(&caps, 0x8000, 0),
    };
    let unchecked = Unchecked {
        rsp: 0,
        guest_sysenter_cs: 0,
        host_sysenter_cs: 0,
        exception_bitmap: 0,
        pf_error_code_mask: 0,
        pf_error_code_match: 0,
        cr0_mask: 0x6000_0000,
        cr0_read_shadow: 0,
        cr4_mask: 0x2000,
        cr4_read_shadow: 0,
        tsc_offset: 0,
        xss_exiting: 0,
    };
    Vmcs::new(checked, unchecked)
}
