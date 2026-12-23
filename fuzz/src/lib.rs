// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What hv's fuzz targets share (docs/architecture/build-and-test.md, "Fuzzing"): each target in
//! fuzz_targets/ runs one of these modules on libFuzzer's inputs.

pub mod acpi;
pub mod amdvi_ivrs;
pub mod child_call;
/// hv-partition's doubles of its ports (crates/hv-partition/doubles), which its host tests use too.
#[path = "../../crates/hv-partition/doubles/mod.rs"]
pub mod doubles;
mod encode;
pub mod hvctl;
pub mod hvctl_device;
pub mod hvctl_msix;
pub mod mov;
pub mod partitions;
pub mod ports;
pub mod root;
pub mod root_exits;
pub mod vlapic;
pub mod vmcall;
pub mod walker;
