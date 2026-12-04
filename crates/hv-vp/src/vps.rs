// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The partition table's port to the children's VPs (hv-partition's `Vps`), over the directory
//! that DispatchVp reads without the table's lock (`directory`): so far, what it needs of hv's
//! glue beside the directory's records, and a child VP's control block, which it builds on that
//! (`blocks`), what a child's VPs may hold (`policy`), where a VP's record holds each register
//! (`regs`), its XSAVE area (`xsave`), TranslateGva's walk of a VP's page tables (`translate`),
//! and the register page that hv writes from a VP's record (`page`).

pub mod blocks;
pub mod page;
pub mod policy;
pub mod regs;
pub mod translate;
pub mod xsave;

pub use blocks::Blocks;
