// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's memory as hv's guest page-table walker (hv-guest) reads it: through the child's
//! address space, so that hv reads only what the child can read itself, from host RAM. Each word
//! that a read gives was loaded at the host address where that space maps it. The reads promise
//! nothing else about values; hv-guest's `Memo` reads each word through them at most once per
//! call, and the walker walks the memo.

use hv_guest::memo::RawReader;
use vstd::prelude::*;

use crate::ports::{AddressSpace, HostRam};

#[cfg(verus_only)]
use crate::ports::spec::readable_at;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// The memory of a child whose address space is `space`, read from host RAM `ram`. A word can be
/// read where the space maps its guest frame with the read right, to a frame below 2^40, as every
/// frame below 2^MAXPHYADDR is.
pub struct SpaceMemory<'a, A: AddressSpace, R: HostRam> {
    space: &'a A,
    ram: R,
}

impl<'a, A: AddressSpace, R: HostRam> SpaceMemory<'a, A, R> {
    #[verifier::type_invariant]
    spec fn inv(self) -> bool {
        self.space.wf()
    }

    /// The child's address space.
    pub closed spec fn space(self) -> &'a A {
        self.space
    }

    /// The host RAM that the child's memory is read from.
    pub closed spec fn ram(self) -> R {
        self.ram
    }

    /// Whether a load of the child's word at `gpa` gave `value`: one at the host address where its
    /// address space maps `gpa` with read access.
    pub open spec fn gave(self, gpa: u64, value: u64) -> bool {
        exists|addr: u64|
            readable_at(self.space().view(), gpa, addr) && #[trigger] self.ram().gave(addr, value)
    }

    /// The memory of the child whose address space is `space`, in `ram`.
    pub fn new(space: &'a A, ram: R) -> (m: Self)
        requires
            space.wf(),
        ensures
            m.space() == space,
            m.ram() == ram,
    {
        SpaceMemory { space, ram }
    }

    /// Whether the space maps the guest frame that holds `gpa`, readable or not: after a walk
    /// couldn't read an entry, it tells a guest frame that isn't mapped from one that isn't
    /// readable.
    pub fn mapped(&self, gpa: u64) -> (r: bool)
        ensures
            r == self.space().view().contains_key(gpa as nat / 4096),
    {
        proof {
            use_type_invariant(self);
        }
        self.space.lookup(gpa / 4096).is_some()
    }
}

impl<'a, A: AddressSpace, R: HostRam> RawReader for SpaceMemory<'a, A, R> {
    open spec fn readable(&self, gpa: u64) -> bool {
        &&& self.space().view().contains_key(gpa as nat / 4096)
        &&& self.space().view()[gpa as nat / 4096].perms.read
        &&& self.space().view()[gpa as nat / 4096].frame < 0x100_0000_0000
    }

    /// The space holds still while the walk reads it, since the caller holds it.
    open spec fn stable(&self) -> bool {
        true
    }

    /// The word at the host address that the space translates `gpa` to, where it can be read.
    fn read(&self, gpa: u64) -> (value: Option<u64>)
        ensures
            value matches Some(v) ==> self.gave(gpa, v),
    {
        proof {
            use_type_invariant(self);
        }
        let (frame, rights) = self.space.lookup(gpa / 4096)?;
        if !rights.read || frame >= 0x100_0000_0000 {
            return None;
        }
        proof {
            proofs::lemma_word(frame, gpa);
        }
        let addr = (frame << 12) | (gpa & 0xfff);
        let value = self.ram.load_ram(addr, Ghost(self.space.view()), Ghost(gpa));
        assert(self.ram().gave(addr, value));
        Some(value)
    }
}

} // verus!
