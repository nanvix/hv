// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's verified page tables (docs/PLAN.md §5, §6): a radix table engine that every paging format
//! of hv shares, hv's own page tables, the EPT and NPT formats, and later VT-d second-level tables.
//!
//! The engine keeps a tree of 4 KiB tables of 512 entries in memory that a [`mem::TableMem`]
//! provides, and a [`format::Format`] says what each entry means. Its view is the walk that
//! hardware does, entry by entry; each format proves that this walk is the one that hv-hwspec
//! models, so the hardware translates exactly what the view says (NPT's proof comes with
//! hv-hwspec's model of nested walks). A [`nested::Nested`] format, EPT or NPT, also says what a
//! page's attributes give a guest, for hv-ept's address spaces. On hardware, the tables are in a
//! [`mem::DirectMem`], the crate's only trusted code, and hv's own tables take their frames from a
//! [`mem::Bump`].

#![no_std]

// The specs and proofs use hv-hwspec, and plain builds erase them.
use hv_hwspec as _;

#[cfg(verus_keep_ghost)]
pub mod cache;
pub mod ept;
pub mod format;
pub mod hv;
pub mod mem;
pub mod nested;
pub mod npt;
pub mod table;
pub mod x64;
