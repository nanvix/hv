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

    /// Valid for a present EPT entry: readable or executable, and writable only if readable.
    pub open spec fn wf(self) -> bool {
        &&& self.read || self.execute
        &&& self.write ==> self.read
    }
}

} // verus!
