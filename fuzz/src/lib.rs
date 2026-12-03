// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's fuzz targets share (docs/architecture/build-and-test.md, "Fuzzing"): each target in
//! fuzz_targets/ runs one of these modules on libFuzzer's inputs.

pub mod acpi;
pub mod partitions;
pub mod ports;
pub mod walker;

/// What hv-partition's VP-directory double (`ports::vps_mock`) names as `crate::partition`.
pub mod partition {
    pub use hv_partition::partition::Phase;
}
