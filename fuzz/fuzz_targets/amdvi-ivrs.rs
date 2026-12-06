// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-iommu's take of the IVRS, with each DeviceID's SysMgt checked against a model of Linux's
//! parse of the device entries (`hv_fuzz::amdvi_ivrs`).

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| hv_fuzz::amdvi_ivrs::run(data));
