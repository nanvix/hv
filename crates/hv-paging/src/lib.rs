// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! hv's verified page tables (docs/PLAN.md §5, §6): a radix table engine that every paging format
//! of hv shares: hv's own page tables, the EPT, and later VT-d second-level tables and NPT.
//!
//! The tables are 4 KiB tables of 512 entries in a [`mem::TableMem`], and a [`format::Format`]
//! says what each entry means.

#![no_std]

pub mod format;
pub mod mem;
