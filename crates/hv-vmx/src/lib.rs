// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's VMX backend (docs/PLAN.md §9.4 `vmx-enable`).
//!
//! It discovers what the processor's VMX implementation offers and refuses to run hv on a
//! processor that lacks what hv needs. Nested VMX under QEMU/WHPX (docs/nested-probe.md) lacks
//! several optional features, so hv runs there on fallbacks. It offers hv's arch-neutral
//! interface (hv-virt) what the processor and the backend support (`offer`).
//!
//! Section numbers refer to the Intel 64 and IA-32 Architectures Software Developer's Manual
//! (SDM), as in hv-hwspec, whose VMX model (`hv_hwspec::vmx`) the contracts here are stated
//! against.

#![no_std]

// `run`'s proofs state hv-spec's T8 for hv, and plain builds erase them.
use hv_spec as _;

mod bits;
pub mod block;
pub mod caps;
pub mod checks;
pub mod cpu;
pub mod exits;
pub mod filter;
#[cfg(test)]
mod fixtures;
pub mod offer;
pub mod processor;
pub mod run;
pub mod view;
pub mod vmcs;
pub mod vmxon;
