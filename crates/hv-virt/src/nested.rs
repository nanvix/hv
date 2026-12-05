// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! Nested paging (VMX: EPT; SVM: NPT): what a leaf of a partition's nested page tables means in
//! hv-spec's terms. hv-paging owns the table engine, the entry encodings (`Format`), and a nested
//! format's views of its pages (`Nested`): their access rights, their memory type, and whether the
//! guest's PAT combines with it. The interface uses those views and their types as they are, and
//! gives them their meaning in hv-spec's terms (`spec`), since hv-paging depends on neither hv-spec
//! nor hv-virt.

pub use hv_paging::nested::{MemType, Nested, Rights};

#[cfg(verus_keep_ghost)]
pub mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
