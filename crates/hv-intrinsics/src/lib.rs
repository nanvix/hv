// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Trusted wrappers for the x86-64 instructions that hv executes directly.
//!
//! Each wrapper executes one instruction, or a short fixed sequence of them, in inline assembly.
//! Verus can't check assembly, so every wrapper is `external_body`: verified code can call it, and
//! what it does is trusted. A wrapper's specification assumes nothing beyond its documentation, and
//! each wrapper has an entry in `docs/TRUSTED.md`.
//!
//! Wrappers that can break memory safety or reconfigure the processor are `unsafe`; their
//! documentation states what the caller must ensure. Section numbers refer to the Intel 64 and
//! IA-32 Architectures Software Developer's Manual (SDM), and in `svm` to the AMD64 Architecture
//! Programmer's Manual, Volume 2 (APM).

#![no_std]

pub mod cpu;
pub mod cr;
pub mod dr;
pub mod msr;
pub mod port;
pub mod segment;
pub mod svm;
pub mod vmx;
