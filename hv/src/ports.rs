// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's side of the partition manager's ports (hv-partition's `ports`):
//! - the children's address spaces, over hv-ept's `ChildEpt` (`space`);
//! - the root's identity device domain, over hv-iommu's `Iommu` (`iommu`).
//!
//! The root's EPT is root.rs's (`root::ept`), and the shootdown protocol's is world-switch's.

pub mod iommu;
pub mod space;
