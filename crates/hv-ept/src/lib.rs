// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's EPT manager (docs/PLAN.md §4.3, §4.5, §9.4 `ept-manager`): the nested page tables of hv's
//! partitions, on hv-paging's verified page-table engine, in any nested format
//! (`hv_paging::nested`): EPT on VMX, and NPT on SVM. The root's tables are an identity map of
//! the frames that the root may reach, with their memory types; a child's address space maps its
//! guest frames to host frames, 4 KiB at a time, with tables that come and go as its mappings
//! need them. The protocol that invalidates what processors cache of them comes next.

#![no_std]

// The specs and proofs use hv-hwspec, and plain builds erase them.
use hv_hwspec as _;

pub mod child;
pub mod mtrr;
pub mod root;

#[cfg(test)]
mod tests;
