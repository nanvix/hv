// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's hypercall dispatcher (docs/PLAN.md §4.8, §9.4 `hypercall-core`): it runs the root kernel's
//! VMCALLs against hv-spec's hypercall semantics.
//!
//! A VMCALL passes a control word in RCX and the input and output pages, or a fast call's data, in
//! RDX and R8 (docs/abi.md). The dispatcher decodes the control word and checks it against the call
//! it names ([`control`]), hands the call to hv's components through one interface per class
//! ([`handler`]), and returns the result value in RAX ([`result`]).

#![no_std]

pub mod call;
pub mod control;
pub mod handler;
pub mod page;
pub mod rep;
pub mod result;
pub mod vmcall;
