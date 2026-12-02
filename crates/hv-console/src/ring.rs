// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The log ring: hv's in-memory log, which the root will read through the `LogRead` hypercall.
//!
//! The log is a stream of bytes, the text of hv's records. The ring keeps the stream's last
//! [`CAPACITY`] bytes, overwriting the oldest ones, and counts the bytes ever written, so that a
//! reader can tell how much it missed.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
#[cfg(verus_keep_ghost)]
pub mod spec;
#[cfg(test)]
mod tests;

verus! {

/// The number of bytes that the ring keeps.
pub const CAPACITY: usize = 0x1_0000;

/// The log ring.
pub struct LogRing {
    /// The byte at stream position `p`, for each of the last [`CAPACITY`] positions, is
    /// `bytes[p % CAPACITY]`.
    bytes: [u8; CAPACITY],
    /// The stream's length.
    written: u64,
}

impl LogRing {
    /// An empty ring.
    pub const fn empty() -> (ring: Self)
        ensures
            ring@ == Seq::<u8>::empty(),
            ring.written() == 0,
    {
        LogRing { bytes: [0;CAPACITY], written: 0 }
    }

    /// Appends `data` to the stream, unless the stream's length would overflow (after 16 EiB).
    pub fn write(&mut self, data: &[u8])
        ensures
            old(self).written() + data@.len() <= u64::MAX ==> {
                &&& final(self)@ == spec::tail(old(self)@ + data@, CAPACITY as nat)
                &&& final(self).written() == old(self).written() + data@.len()
            },
            old(self).written() + data@.len() > u64::MAX ==> *final(self) == *old(self),
    {
        if data.len() as u64 > u64::MAX - self.written {
            return;
        }
        let mut i = 0;
        while i < data.len()
            invariant
                i <= data@.len(),
                old(self).written + data@.len() <= u64::MAX,
                self.written == old(self).written + i,
                self@ == spec::tail(old(self)@ + data@.take(i as int), CAPACITY as nat),
            decreases data@.len() - i,
        {
            let ghost before = *self;
            let at = (self.written % CAPACITY as u64) as usize;
            self.bytes[at] = data[i];
            self.written += 1;
            proof {
                proofs::lemma_write_byte(before, *self, old(self)@, data@, i as int);
            }
            i += 1;
        }
        proof {
            assert(data@.take(data@.len() as int) =~= data@);
        }
    }
}

} // verus!
