// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

use vstd::prelude::*;

use super::*;

verus! {

impl Perms {
    /// Read, write, and execute.
    pub open spec fn all() -> Perms {
        Perms { read: true, write: true, execute: true }
    }

    /// Read and write: what a device domain grants.
    pub open spec fn dma() -> Perms {
        Perms { read: true, write: true, execute: false }
    }

    /// Read only.
    pub open spec fn read_only() -> Perms {
        Perms { read: true, write: false, execute: false }
    }

    /// Grants nothing beyond `other`.
    pub open spec fn within(self, other: Perms) -> bool {
        &&& self.read ==> other.read
        &&& self.write ==> other.write
        &&& self.execute ==> other.execute
    }

    /// The rights both grant.
    pub open spec fn and(self, other: Perms) -> Perms {
        Perms {
            read: self.read && other.read,
            write: self.write && other.write,
            execute: self.execute && other.execute,
        }
    }

    /// Valid for a translation that hv creates: readable. Writable but not readable is an EPT
    /// misconfiguration, and execute-only, which needs IA32_VMX_EPT_VPID_CAP bit 0, is one too on
    /// processors without it (SDM §29.3.3.1, "EPT Misconfigurations", and App. A.10); hv doesn't
    /// use execute-only translations.
    pub open spec fn wf(self) -> bool {
        self.read
    }
}

} // verus!
