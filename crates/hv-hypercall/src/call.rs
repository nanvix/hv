// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The calls' own inputs, decoded from RDX and R8 or from hv's copy of the input page, and their
//! outputs, into hv's copy of the output page: one module per class.

pub mod diag;
pub mod event;
pub mod memory;
pub mod partition;
#[cfg(verus_keep_ghost)]
pub mod spec;
