// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A stage B VP's INIT and SIPI in its record (docs/architecture/vlapic.md, "INIT and SIPI"; hv-spec's
//! `hypercall::vp::init_applied` and `sipi_applied`). INIT gives the VP hv-spec's INIT state
//! (`exit::child_init_state`), and a SIPI starts a VP that waits for one in real mode, at the
//! vector's page (`exit::sipi_state`). The record holds both by the registers' TLFS names
//! (`spec::init_name`, `spec::init_value`, `spec::sipi_cs`), where SetVpRegisters' register writes
//! put them (`vps::regs::write`): unlike a root vCPU's (`super::apply`), a child's CR0 and CR4 bits
//! that hv owns are in their shadows, and its delivery to redo and its pending event 0 in its
//! record.

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
