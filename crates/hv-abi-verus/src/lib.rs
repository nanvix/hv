// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-abi for verified crates, which use hv-abi through this crate only.
//!
//! hv-abi is plain Rust, so Verus doesn't know its items. Each module here takes the hv-abi
//! module of the same name and:
//! - re-exports its types, and gives Verus their specifications. These are transparent: Verus
//!   sees a type's fields, which Verus requires to be public, and assumes nothing else. Verified
//!   code can then read and build the plain-data structures of the ABI as safe Rust can;
//! - defines its constants again, as verified constants with the same names, because Verus
//!   can't evaluate hv-abi's. A compile-time assertion checks each one against hv-abi. An
//!   associated constant becomes a constant in a module named after its type, for example
//!   `boot::memory_type::CONVENTIONAL` for `MemoryType::CONVENTIONAL`;
//! - defines its functions whose output verified code models again, as verified functions whose
//!   postconditions give the model, and a compile-time assertion checks each against hv-abi's for
//!   every input that hv uses (`tlfs::hypercall_code`).
//!
//! Verus accepts one specification per type in a build, so the specifications live here, in one
//! crate that every verified user of hv-abi depends on. hv-abi's methods have no specifications:
//! verified code doesn't call them.
#![no_std]

pub mod boot;
pub mod diag;
pub mod discovery;
pub mod event;
pub mod hvctl;
pub mod hypercall;
pub mod memory;
pub mod message;
pub mod partition;
pub mod policy;
pub mod register;
pub mod run_page;
pub mod tlfs;
pub mod vp;
