// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! [`hv_abi::policy`] for verified crates: its types, and its constants as verified constants.
use vstd::prelude::*;

pub use hv_abi::policy::*;

pub mod call_code;
pub mod cpuid_entry;
#[cfg(verus_keep_ghost)]
mod spec;

verus! {

pub const SUPPORTED_CPUID_MAX: u32 = 256;

pub const SET_CPUID_MAX: u32 = 127;

pub const MSR_POLICY_MAX: u32 = 510;

pub const HANDLEABLE_MSRS: [u32; 17] = [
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
];

pub const LEAF_1_FEATURES: [u32; 4] = [0, 0, 0x77ff_ffff, 0xffff_ffff];

pub const LEAF_7_0_FEATURES: [u32; 4] = [0, 0xffff_ffff, 0xffff_ffef, 0xffff_ffff];

pub const LEAF_7_N_FEATURES: [u32; 4] = [0xffff_ffff, 0xffff_ffff, 0xffff_ffff, 0xffff_ffff];

pub const LEAF_8000_0001_FEATURES: [u32; 4] = [0, 0, 0xffff_ffff, 0xffff_ffff];

pub const LEAF_8000_0007_FEATURES: [u32; 4] = [0, 0, 0, 0xffff_ffff];

pub const LEAF_8000_0008_FEATURES: [u32; 4] = [0, 0xffff_ffff, 0, 0];

pub const XSAVE_COMPONENTS: u64 = 0x2e7;

pub const LEAF_1_OFFERED: [u32; 4] = [0, 0, 0x76fa_3203, 0x1f8b_fbff];

pub const LEAF_7_0_OFFERED: [u32; 4] = [0, 0xfdbf_2ff9, 0x1a40_5f4f, 0x8881_4d1c];

pub const LEAF_7_1_OFFERED: [u32; 4] = [0x0480_1cf0, 0, 0, 0x4430];

pub const LEAF_7_2_OFFERED: [u32; 4] = [0, 0, 0, 0x3f];

pub const LEAF_8000_0001_OFFERED: [u32; 4] = [0, 0, 0x121, 0x2c10_0800];

pub const LEAF_8000_0007_OFFERED: [u32; 4] = [0, 0, 0, 0x100];

pub const LEAF_8000_0008_OFFERED: [u32; 4] = [0, 0x200, 0, 0];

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
};
