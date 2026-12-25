// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! What the current VMCS holds as a VM exit left it (T6). This module has no function that makes an
//! `Exited`, and its field is private, so only the trusted entry gives one
//! (`RegFile::enter_checked`).

use vstd::prelude::*;

verus! {

/// What the current VMCS holds as a VM exit left it, field by field: the guest state that the exit
/// saved, and what it reports. `run` reads the VMCS with it (`run::read_field`), before hv writes the
/// VMCS again or makes another current.
pub tracked struct Exited {
    #[allow(dead_code)]
    ghost fields: Map<u32, u64>,
}

impl Exited {
    /// The value of each field, by encoding, as VMREAD gives it.
    pub closed spec fn fields(self) -> Map<u32, u64> {
        self.fields
    }
}

} // verus!
