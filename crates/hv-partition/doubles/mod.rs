// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Doubles of hv-partition's ports, for its host tests and for fuzz/, which compile these same
//! files: hv-partition's tests as its `doubles` module, and fuzz/ through a `#[path]` module. So
//! that they build alike in both, they name hv-partition as `hv_partition`, use only its public
//! items, and import every other name from where it's defined, never through `super`.

pub mod interrupt;
pub mod ports;
pub mod vps;
