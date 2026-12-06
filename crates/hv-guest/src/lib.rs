// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's guest page-table walker: verified translation of a child's linear addresses to
//! guest-physical addresses, in every paging mode, as hv-hwspec models it.
//!
//! - **Guest memory** is read through a [`memory::GpaReader`]. hv's implementation translates
//!   each guest-physical address through the child's EPT, so the walker reads only memory that
//!   the child can read itself. hv walks through a [`memo::Memo`], which reads each word at most
//!   once per call, so that the walks of a call see one memory whatever the child changes
//!   meanwhile.
//! - **The walker never writes guest memory.** It doesn't set accessed or dirty flags: the
//!   processor sets them when the child's own accesses go through a translation, and hv-hwspec
//!   proves that such updates never change a translation. `TranslateGva` doesn't set them either:
//!   v0 rejects the TLFS flag that asks for it (`docs/abi.md`), and a VMM that needs them set can
//!   set them itself, since it walks guest page tables in user mode.
//! - **Results are the model's**: every walk returns what hv-hwspec's model of its paging mode
//!   gives, unless an entry that the walk reads can't be read, which a hardware walk would turn
//!   into an EPT violation.
//! - **The MOV decoder** (`mov`) reads, from an instruction's fetched bytes, the MOV between memory
//!   and a register or an immediate that an emulated access came from, and its length, exactly as
//!   hv-hwspec's `insn::mov` relates them.

#![cfg_attr(not(test), no_std)]

pub mod access;
pub mod fetch;
pub mod ia32e;
pub mod memo;
pub mod memory;
pub mod mov;
pub mod pae;
pub mod paging32;
pub mod regs;
pub mod table;
pub mod translate;
pub mod translation;

mod bits;
#[cfg(test)]
mod testing;
