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
//! IA-32 Architectures Software Developer's Manual (SDM), and for SVM to the AMD64 Architecture
//! Programmer's Manual, Volume 2 (APM).
//!
//! The wrappers of the privileged instructions are all in [`hardware`], with a model of the
//! hardware's state and of what each of those instructions does to it: `cargo xtask trust-report`
//! fails if hv or hvloader executes one anywhere else, apart from the guest code that hv's smoke
//! tests give the root. The other modules hold the unprivileged wrappers, and re-export the
//! privileged ones by topic.

#![no_std]

pub mod cpu;
pub mod cr;
pub mod dr;
pub mod hardware;
pub mod msr;
pub mod port;
pub mod segment;
pub mod svm;
pub mod vmx;
