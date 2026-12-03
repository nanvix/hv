// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! A child's memory as hv's guest page-table walker (hv-guest) reads it: through the child's
//! address space, so that hv reads only what the child can read itself, from host RAM.

use hv_guest::memory::GpaReader;
#[cfg(verus_only)]
use hv_hwspec::addr::PhysMem;
use vstd::prelude::*;

use crate::ports::{AddressSpace, HostRam};

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

/// The memory of a child whose address space is `space`, read from host RAM `ram` during one call.
/// A word can be read where the space maps its guest frame with the read right, to a frame below
/// 2^40, as every frame below 2^MAXPHYADDR is.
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

    /// The host RAM that the memory is read from.
    pub closed spec fn ram(self) -> R {
        self.ram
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

impl<'a, A: AddressSpace, R: HostRam> GpaReader for SpaceMemory<'a, A, R> {
    /// The word at the host address that the space translates `gpa` to, where it can be read,
    /// and 0 elsewhere.
    open spec fn mem(&self) -> PhysMem {
        |gpa: u64|
            if self.readable(gpa) {
                self.ram().words()(
                    ((self.space().view()[gpa as nat / 4096].frame as u64) << 12) | (gpa & 0xfff),
                )
            } else {
                0
            }
    }

    open spec fn readable(&self, gpa: u64) -> bool {
        &&& self.space().view().contains_key(gpa as nat / 4096)
        &&& self.space().view()[gpa as nat / 4096].perms.read
        &&& self.space().view()[gpa as nat / 4096].frame < 0x100_0000_0000
    }

    fn read_u64(&self, gpa: u64) -> (value: Option<u64>) {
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
        Some(self.ram.load((frame << 12) | (gpa & 0xfff)))
    }
}

} // verus!
