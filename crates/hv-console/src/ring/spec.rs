// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The log ring's view: the part of the stream that it keeps.

use vstd::prelude::*;

use super::{CAPACITY, LogRing};

verus! {

/// The last `n` elements of `s`, or all of them if there are fewer.
pub open spec fn tail<T>(s: Seq<T>, n: nat) -> Seq<T> {
    if s.len() <= n {
        s
    } else {
        s.subrange(s.len() - n, s.len() as int)
    }
}

/// How many of the stream's `written` bytes the ring keeps.
pub open spec fn kept(written: u64) -> nat {
    if written < CAPACITY {
        written as nat
    } else {
        CAPACITY as nat
    }
}

/// The oldest stream position that the ring keeps, once `written` bytes were written.
pub open spec fn oldest(written: u64) -> nat {
    (written - kept(written)) as nat
}

/// Where a read from stream position `position` starts: there, or at the oldest position that
/// the ring keeps if the ring overwrote `position`, or at the end of the stream if `position` is
/// past it.
pub open spec fn first(written: u64, position: u64) -> nat {
    if position < oldest(written) {
        oldest(written)
    } else if position > written {
        written as nat
    } else {
        position as nat
    }
}

impl View for LogRing {
    type V = Seq<u8>;

    /// The kept bytes, oldest first.
    open(super) spec fn view(&self) -> Seq<u8> {
        let kept = kept(self.written);
        Seq::new(kept, |i: int| self.bytes@[(self.written - kept + i) % (CAPACITY as int)])
    }
}

} // verus!
