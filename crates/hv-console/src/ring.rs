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
#[cfg(verus_only)]
use vstd::math::min;

verus! {

/// The number of bytes that the ring keeps.
pub const CAPACITY: usize = 0x1_0000;

/// The log ring. Its layout is fixed (`repr(C)`), because the persistent log region holds one, which
/// the next boot reads.
#[repr(C)]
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

    /// The number of bytes ever written: the stream's length.
    pub closed spec fn spec_written(&self) -> u64 {
        self.written
    }

    #[verifier::when_used_as_spec(spec_written)]
    pub fn written(&self) -> (written: u64)
        ensures
            written == self.spec_written(),
    {
        self.written
    }

    /// Starts a new stream: the ring keeps nothing, whatever its bytes hold.
    pub fn clear(&mut self)
        ensures
            final(self)@ == Seq::<u8>::empty(),
            final(self).written() == 0,
    {
        self.written = 0;
        assert(self@ =~= Seq::<u8>::empty());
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

    /// Reads the stream into `out` from index `at` on, as many bytes as fit (the `LogRead`
    /// hypercall): from stream position `position`, or from the oldest byte that the ring keeps if
    /// it overwrote `position`, and nothing if `position` is past the end of the stream. Returns
    /// the position after the bytes read, how many bytes the ring overwrote from `position` on,
    /// and how many bytes it read.
    pub fn read(&self, position: u64, out: &mut [u8], at: usize) -> (r: (u64, u64, usize))
        requires
            at <= old(out).len(),
        ensures
            ({
                let (next, lost, length) = r;
                let first = spec::first(self.written(), position);
                let skip = first - spec::oldest(self.written());
                &&& length == min(self.written() - first, old(out).len() - at)
                &&& next == first + length
                &&& lost == if position < first {
                    first - position
                } else {
                    0
                }
                &&& final(out)@ == old(out)@.take(at as int) + self@.subrange(skip, skip + length)
                    + old(out)@.skip(at + length)
            }),
    {
        let written = self.written;
        let kept = if written < CAPACITY as u64 {
            written
        } else {
            CAPACITY as u64
        };
        let oldest = written - kept;
        let (first, lost) = if position < oldest {
            (oldest, oldest - position)
        } else if position > written {
            (written, 0)
        } else {
            (position, 0)
        };
        let room = (out.len() - at) as u64;
        let length = if written - first < room {
            written - first
        } else {
            room
        };
        let ghost skip = first - oldest;
        let mut i: u64 = 0;
        while i < length
            invariant
                i <= length <= written - first,
                at + length <= old(out).len(),
                written == self.written(),
                oldest == spec::oldest(written),
                first == spec::first(written, position),
                skip == first - oldest,
                out@ == old(out)@.take(at as int) + self@.subrange(skip, skip + i) + old(out)@.skip(
                    at + i,
                ),
            decreases length - i,
        {
            let ghost before = out@;
            let byte = self.bytes[((first + i) % CAPACITY as u64) as usize];
            out[at + i as usize] = byte;
            proof {
                proofs::lemma_read_byte(*self, before, out@, old(out)@, at as int, skip, i as int);
            }
            i += 1;
        }
        (first + length, lost, length as usize)
    }
}

} // verus!
// The persistent log region finds the ring's count right after its bytes.
const _: () = assert!(size_of::<LogRing>() == CAPACITY + size_of::<u64>());
