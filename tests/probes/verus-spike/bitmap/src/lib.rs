// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Verus toolchain spike: a verified bitmap frame allocator for `no_std` targets.
//!
//! Throwaway code (docs/verification.md): it validates the verified-crate conventions and the build
//! pipeline, and it is the template that real verified crates copy.

#![no_std]

extern crate alloc;

pub mod bitmap;
