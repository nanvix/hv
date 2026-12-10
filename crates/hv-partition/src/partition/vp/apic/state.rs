// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! GetVpState and SetVpState of a stage B VP's `APIC` state (docs/abi.md, "The `APIC` state
//! type"): TLFS `HV_X64_INTERRUPT_CONTROLLER_STATE`, 44 dwords, little-endian, in the root's pages
//! that the call lists, from the start of the first. The VP's APIC side holds the state, which the
//! calls reach through the VP port, each in one hold of the side's lock. They hold a finalized
//! child's VP while they work: a VP of a child in setup has no such call until S14 (#2049).

#[cfg(verus_keep_ghost)]
mod proofs;
