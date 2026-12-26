// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's arch-neutral virtualization interface (docs/PLAN.md §5, §9.4).
//!
//! A backend implements it, VMX now and SVM later, and the rest of hv is written against it:
//! capabilities, control blocks (the VMCS or the VMCB) with their launch state and typed guest
//! state, normalized exits, event injection and windows, nested paging formats (EPT or NPT), and
//! TLB invalidation (INVEPT and INVVPID, or ASID flushes). Spec hooks relate exits, events, and
//! invalidation to the transitions of hv-spec's abstract model.

#![no_std]

// The specs and proofs use hv-spec and hv-hwspec, and plain builds erase them.
use hv_hwspec as _;
use hv_spec as _;

pub mod block;
pub mod caps;
pub mod event;
pub mod exit;
pub mod filter;
pub mod flush;
pub mod guest;
pub mod held;
pub mod nested;
pub mod processor;
pub mod reflect;
pub mod signal;
