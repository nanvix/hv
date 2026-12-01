//! hv's abstract system model (docs/PLAN.md §6.1, layer 2).
//!
//! One abstract state describes the whole system: partitions and their VPs, frame ownership,
//! address spaces, device domains, interrupt routes, the deposited pool, and the per-CPU
//! invalidation state. Every hypercall, exit, and hardware step is a transition relation over
//! it, and the global invariant and the top-level theorems (§6.2's T1–T9, plus T10) are stated
//! over it.
//!
//! The crate holds only specifications; it has no executable code. It doesn't depend on
//! hv-hwspec: implementation crates relate their concrete state, read through hv-hwspec's
//! hardware models, to this model by refinement.
#![no_std]
// Builds without Verus erase the specs and proofs, which leaves their imports unused.
#![allow(unused_imports)]

pub mod prim;
