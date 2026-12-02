// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's hypercall dispatcher (docs/PLAN.md §4.8, §9.4 `hypercall-core`): it runs the root kernel's
//! VMCALLs against hv-spec's hypercall semantics.
//!
//! A VMCALL passes a control word in RCX and the input and output pages, or a fast call's data, in
//! RDX and R8 (docs/abi.md). The dispatcher decodes the control word and checks it against the call
//! it names ([`control`]), and returns the result value in RAX ([`result`]).

#![no_std]

// Only ghost code uses hv-spec, and plain builds erase it.
use hv_spec as _;

pub mod control;
pub mod page;
pub mod result;
