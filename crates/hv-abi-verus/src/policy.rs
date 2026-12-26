// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::policy`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::policy::*;

pub mod call_code;
pub mod cpuid_entry;
pub mod hypercall_msr;
pub mod reference_tsc_msr;
#[cfg(verus_keep_ghost)]
mod spec;
pub mod tlfs_call_code;

verus! {

pub const SUPPORTED_CPUID_MAX: u32 = 256;

pub const SET_CPUID_MAX: u32 = 127;

pub const MSR_POLICY_MAX: u32 = 510;

pub const HYPERCALL_POLICY_MAX: u32 = 2040;

pub const HANDLEABLE_MSRS: [u32; 53] = [
    0x174,
    0x175,
    0x176,
    0x1d9,
    0x277,
    0x48,
    0xda0,
    0xc000_0080,
    0xc000_0081,
    0xc000_0082,
    0xc000_0083,
    0xc000_0084,
    0xc000_0100,
    0xc000_0101,
    0xc000_0102,
    0xc000_0103,
    0x49,
    0x4000_0000,
    0x4000_0001,
    0x4000_0002,
    0x4000_0022,
    0x4000_0020,
    0x4000_0021,
    0xfe,
    0x200,
    0x201,
    0x202,
    0x203,
    0x204,
    0x205,
    0x206,
    0x207,
    0x208,
    0x209,
    0x20a,
    0x20b,
    0x20c,
    0x20d,
    0x20e,
    0x20f,
    0x250,
    0x258,
    0x259,
    0x268,
    0x269,
    0x26a,
    0x26b,
    0x26c,
    0x26d,
    0x26e,
    0x26f,
    0x2ff,
    0xc001_0010,
];

pub const LEAF_1_FEATURES: [u32; 4] = [0, 0, 0x77ff_ffff, 0xffff_ffff];

pub const LEAF_7_0_FEATURES: [u32; 4] = [0, 0xffff_ffff, 0xffff_ffef, 0xffff_ffff];

pub const LEAF_7_N_FEATURES: [u32; 4] = [0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff];

pub const LEAF_8000_0001_FEATURES: [u32; 4] = [0, 0, 0xffff_ffff, 0xffff_ffff];

pub const LEAF_8000_0007_FEATURES: [u32; 4] = [0, 0, 0, 0xffff_ffff];

pub const LEAF_8000_0008_FEATURES: [u32; 4] = [0, 0xffff_ffff, 0, 0];

pub const XSAVE_COMPONENTS: u64 = 0x2e7;

pub const LEAF_1_OFFERED: [u32; 4] = [0, 0, 0x76fa_3203, 0x1f8b_fbff];

pub const LEAF_1_APIC: [u32; 4] = [0, 0, 0x0100_0000, 0];

pub const LEAF_7_0_OFFERED: [u32; 4] = [0, 0xfdbf_2ff9, 0x1a41_5f4f, 0x8c81_4d1c];

pub const LEAF_7_1_OFFERED: [u32; 4] = [0x0480_1cf0, 0, 0, 0x4430];

pub const LEAF_7_2_OFFERED: [u32; 4] = [0, 0, 0, 0x3f];

pub const LEAF_8000_0001_OFFERED: [u32; 4] = [0, 0, 0x121, 0x2c10_0800];

pub const LEAF_8000_0007_OFFERED: [u32; 4] = [0, 0, 0, 0x100];

pub const LEAF_8000_0008_OFFERED: [u32; 4] = [0, 0x750f_d200, 0, 0];

pub const HYPERVISOR_MSRS: MsrRange = MsrRange { first: 0x4000_0000, last: 0x4fff_ffff };

pub const MSR_GUEST_OS_ID: u32 = 0x4000_0000;

pub const MSR_HYPERCALL: u32 = 0x4000_0001;

pub const MSR_VP_INDEX: u32 = 0x4000_0002;

pub const MSR_TIME_REF_COUNT: u32 = 0x4000_0020;

pub const MSR_REFERENCE_TSC: u32 = 0x4000_0021;

pub const MSR_TSC_FREQUENCY: u32 = 0x4000_0022;

/// `FAST_PATHS[0].msrs`, the hypercall page's. It has no hypercalls.
pub const HYPERCALL_PAGE_MSRS: [u32; 2] = [0x4000_0000, 0x4000_0001];

/// `FAST_PATHS[1].hypercalls`, the remote TLB flush's TLFS codes. It has no MSRs.
pub const REMOTE_FLUSH_HYPERCALLS: [u16; 4] = [0x0002, 0x0003, 0x0013, 0x0014];

/// `FAST_PATHS[2].hypercalls`, the IPI's TLFS codes. It has no MSRs.
pub const IPI_HYPERCALLS: [u16; 2] = [0x000b, 0x0015];

/// `FAST_PATHS[3].msrs`, the VP index's and the TSC frequency's. It has no hypercalls.
pub const VP_INDEX_MSRS: [u32; 2] = [0x4000_0002, 0x4000_0022];

/// `FAST_PATHS[4].msrs`, the reference counter's and the reference TSC page's. It has no
/// hypercalls.
pub const REFERENCE_TIME_MSRS: [u32; 2] = [0x4000_0020, 0x4000_0021];

/// `FAST_PATHS[5].msrs`, IA32_MTRRCAP's, the MTRRs', and SYSCFG's. It has no hypercalls.
pub const MTRR_MSRS: [u32; 30] = [
    0xfe,
    0x200,
    0x201,
    0x202,
    0x203,
    0x204,
    0x205,
    0x206,
    0x207,
    0x208,
    0x209,
    0x20a,
    0x20b,
    0x20c,
    0x20d,
    0x20e,
    0x20f,
    0x250,
    0x258,
    0x259,
    0x268,
    0x269,
    0x26a,
    0x26b,
    0x26c,
    0x26d,
    0x26e,
    0x26f,
    0x2ff,
    0xc001_0010,
];

/// Each fast path's `needs`, as its bits.
pub const FAST_PATH_NEEDS: [u32; 6] = [0, 1, 1, 0, 0, 0];

/// Each fast path's `needs_apic`.
pub const FAST_PATH_NEEDS_APIC: [bool; 6] = [false, false, true, false, false, false];

} // verus!

const _: () = {
    assert!(SUPPORTED_CPUID_MAX == hv_abi::policy::SUPPORTED_CPUID_MAX);
    assert!(SET_CPUID_MAX == hv_abi::policy::SET_CPUID_MAX);
    assert!(MSR_POLICY_MAX == hv_abi::policy::MSR_POLICY_MAX);
    assert!(HANDLEABLE_MSRS.len() == hv_abi::policy::HANDLEABLE_MSRS.len());
    let mut i = 0;
    while i < HANDLEABLE_MSRS.len() {
        assert!(HANDLEABLE_MSRS[i] == hv_abi::policy::HANDLEABLE_MSRS[i]);
        i += 1;
    }
    // Each feature mask, word by word: a helper function here would be code outside `verus!`.
    let features = [
        (LEAF_1_FEATURES, hv_abi::policy::LEAF_1_FEATURES),
        (LEAF_7_0_FEATURES, hv_abi::policy::LEAF_7_0_FEATURES),
        (LEAF_7_N_FEATURES, hv_abi::policy::LEAF_7_N_FEATURES),
        (
            LEAF_8000_0001_FEATURES,
            hv_abi::policy::LEAF_8000_0001_FEATURES,
        ),
        (
            LEAF_8000_0007_FEATURES,
            hv_abi::policy::LEAF_8000_0007_FEATURES,
        ),
        (
            LEAF_8000_0008_FEATURES,
            hv_abi::policy::LEAF_8000_0008_FEATURES,
        ),
        (LEAF_1_OFFERED, hv_abi::policy::LEAF_1_OFFERED),
        (LEAF_1_APIC, hv_abi::policy::LEAF_1_APIC),
        (LEAF_7_0_OFFERED, hv_abi::policy::LEAF_7_0_OFFERED),
        (LEAF_7_1_OFFERED, hv_abi::policy::LEAF_7_1_OFFERED),
        (LEAF_7_2_OFFERED, hv_abi::policy::LEAF_7_2_OFFERED),
        (
            LEAF_8000_0001_OFFERED,
            hv_abi::policy::LEAF_8000_0001_OFFERED,
        ),
        (
            LEAF_8000_0007_OFFERED,
            hv_abi::policy::LEAF_8000_0007_OFFERED,
        ),
        (
            LEAF_8000_0008_OFFERED,
            hv_abi::policy::LEAF_8000_0008_OFFERED,
        ),
    ];
    let mut leaf = 0;
    while leaf < features.len() {
        let mut word = 0;
        while word < 4 {
            assert!(features[leaf].0[word] == features[leaf].1[word]);
            word += 1;
        }
        leaf += 1;
    }
    assert!(XSAVE_COMPONENTS == hv_abi::policy::XSAVE_COMPONENTS);
    assert!(HYPERCALL_POLICY_MAX == hv_abi::policy::HYPERCALL_POLICY_MAX);
    assert!(HYPERVISOR_MSRS.first == hv_abi::policy::HYPERVISOR_MSRS.first);
    assert!(HYPERVISOR_MSRS.last == hv_abi::policy::HYPERVISOR_MSRS.last);
    assert!(MSR_GUEST_OS_ID == hv_abi::policy::MSR_GUEST_OS_ID);
    assert!(MSR_HYPERCALL == hv_abi::policy::MSR_HYPERCALL);
    assert!(MSR_VP_INDEX == hv_abi::policy::MSR_VP_INDEX);
    assert!(MSR_TIME_REF_COUNT == hv_abi::policy::MSR_TIME_REF_COUNT);
    assert!(MSR_REFERENCE_TSC == hv_abi::policy::MSR_REFERENCE_TSC);
    assert!(MSR_TSC_FREQUENCY == hv_abi::policy::MSR_TSC_FREQUENCY);
    let paths = hv_abi::policy::FAST_PATHS;
    assert!(paths.len() == FAST_PATH_NEEDS.len() && paths.len() == FAST_PATH_NEEDS_APIC.len());
    let mut n = 0;
    while n < paths.len() {
        assert!(paths[n].needs.0 == FAST_PATH_NEEDS[n]);
        assert!(paths[n].needs_apic == FAST_PATH_NEEDS_APIC[n]);
        n += 1;
    }
    assert!(paths[0].hypercalls.is_empty() && paths[0].msrs.len() == HYPERCALL_PAGE_MSRS.len());
    let mut i = 0;
    while i < HYPERCALL_PAGE_MSRS.len() {
        assert!(paths[0].msrs[i] == HYPERCALL_PAGE_MSRS[i]);
        i += 1;
    }
    assert!(paths[1].msrs.is_empty() && paths[1].hypercalls.len() == REMOTE_FLUSH_HYPERCALLS.len());
    let mut i = 0;
    while i < REMOTE_FLUSH_HYPERCALLS.len() {
        assert!(paths[1].hypercalls[i].0 == REMOTE_FLUSH_HYPERCALLS[i]);
        i += 1;
    }
    assert!(paths[2].msrs.is_empty() && paths[2].hypercalls.len() == IPI_HYPERCALLS.len());
    let mut i = 0;
    while i < IPI_HYPERCALLS.len() {
        assert!(paths[2].hypercalls[i].0 == IPI_HYPERCALLS[i]);
        i += 1;
    }
    let msr_paths = [(3, VP_INDEX_MSRS), (4, REFERENCE_TIME_MSRS)];
    let mut k = 0;
    while k < msr_paths.len() {
        let (n, msrs) = msr_paths[k];
        assert!(paths[n].hypercalls.is_empty() && paths[n].msrs.len() == msrs.len());
        let mut i = 0;
        while i < msrs.len() {
            assert!(paths[n].msrs[i] == msrs[i]);
            i += 1;
        }
        k += 1;
    }
    assert!(paths[5].hypercalls.is_empty() && paths[5].msrs.len() == MTRR_MSRS.len());
    let mut i = 0;
    while i < MTRR_MSRS.len() {
        assert!(paths[5].msrs[i] == MTRR_MSRS[i]);
        i += 1;
    }
};
