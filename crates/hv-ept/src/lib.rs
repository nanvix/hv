// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's EPT manager (docs/PLAN.md §4.3, §4.5, §9.4 `ept-manager`): the EPTs of hv's partitions,
//! on hv-paging's verified page-table engine and its EPT format. The root's EPT is an identity
//! map of the frames that the root may reach, with their memory types; the children's address
//! spaces, and the protocol that invalidates what processors cache of them, come next.

#![no_std]

// The specs and proofs use hv-hwspec, and plain builds erase them.
use hv_hwspec as _;

pub mod mtrr;
pub mod root;
