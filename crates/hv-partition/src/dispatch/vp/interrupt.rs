// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The successful AssertVirtualInterrupt output, for both setup and finalized delivery.

#[cfg(verus_only)]
use hv_abi_verus::hypercall::PAGE_SIZE;
use hv_hypercall::page::Page;
#[cfg(verus_only)]
use hv_spec::abi::encode::wake_set;
#[cfg(verus_only)]
use hv_spec::hypercall::interrupt::proofs::flags;
#[cfg(verus_only)]
use hv_spec::prim::VpIndex;
use vstd::prelude::*;

use crate::ports::interrupt::Outcome;
#[cfg(verus_only)]
use crate::ports::interrupt::spec::bits;
#[cfg(verus_only)]
use crate::ports::vps::MAX_VPS;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(test)]
mod tests;

verus! {

impl Outcome {
    /// Only the receiver bitmap goes on the wire, even for an empty destination. Copy the
    /// bytes that delivery produced, without consulting the VPs or touching the page tail.
    pub fn write_wake(&self, page: &mut Page) -> (len: usize)
        ensures
            len == 32,
            final(page)@ == self.wake.0@ + old(page)@.skip(len as int),
            forall|vps: Set<VpIndex>|
                bits(self.wake) == flags(vps, MAX_VPS as nat) ==> final(page)@.take(len as int)
                    == #[trigger] wake_set(vps),
    {
        let ghost before = page@;
        let mut i = 0usize;
        while i < self.wake.0.len()
            invariant
                i <= self.wake.0.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] page@[j] == self.wake.0@[j],
                forall|j: int| i <= j < PAGE_SIZE ==> #[trigger] page@[j] == before[j],
            decreases self.wake.0.len() - i,
        {
            page[i] = self.wake.0[i];
            i += 1;
        }
        proof {
            proofs::lemma_written(self.wake, before, page@);
        }
        i
    }
}

} // verus!
