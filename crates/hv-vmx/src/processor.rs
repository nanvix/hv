// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv-virt's `Processor` for VMX.
//!
//! The VM-entry checks on a canonical block split into the ones on its controls and the processor's
//! host state (`Processor::controls_ok`) and the ones on its guest's view (`Processor::accepts`,
//! `spec::accepts`), so that DispatchVp refuses exactly the VP states that the checks reject (T7).
//! A canonical block's guest state passes the checks exactly when the one that its view stands
//! for does (`proofs::lemma_guest_view`).

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
