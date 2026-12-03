// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's abstract system model (docs/PLAN.md §6.1, layer 2).
//!
//! One abstract state describes the whole system: partitions and their VPs, frame ownership,
//! address spaces, device domains, interrupt routes, the deposited pool, the per-CPU
//! invalidation state, and the platform conditions that hv checks at boot. Every hypercall, exit,
//! and hardware step is a transition relation over it, and the global invariant and the
//! top-level theorems (§6.2's T1–T9, plus T10) are stated over it.
//!
//! The crate holds only specifications and proofs; it has no executable code. Plain builds keep
//! its types and erase everything else, so the modules without types exist only under Verus
//! (`cfg(verus_keep_ghost)`). The crate doesn't depend on hv-hwspec: implementation crates relate
//! their concrete state, read through hv-hwspec's hardware models, to this model by refinement.
//!
//! What later todos define, such as the register effects of exits, is a placeholder: an opaque
//! function whose body, an arbitrary value, is never revealed. Nothing is known about it, so the
//! proofs hold whatever it turns out to be. (Verus's `uninterp` says the same, but
//! `--no-cheating` rejects it, as it does `external_body`.) Placeholders of the same type read
//! one arbitrary function at different tags, `arbitrary::<spec_fn(nat) -> T>()(tag)`, since a
//! shared `arbitrary::<T>()` would make them equal once revealed. A placeholder that gets its
//! definition, such as the ABI's encodings in `abi`, stays opaque, so the proofs that don't need
//! the definition don't see it, and those that do reveal it.
//!
//! The ABI's values come from hv-abi, through hv-abi-verus.
#![no_std]

#[cfg(verus_keep_ghost)]
pub mod abi;
#[cfg(verus_keep_ghost)]
pub mod env;
pub mod exit;
pub mod hypercall;
pub mod intercepts;
#[cfg(verus_keep_ghost)]
pub mod invariant;
pub mod prim;
pub mod state;
pub mod system;
#[cfg(verus_keep_ghost)]
pub mod theorems;
