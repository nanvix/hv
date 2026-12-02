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

impl LogRing {
    /// The number of bytes ever written: the stream's length.
    pub open(super) spec fn written(&self) -> u64 {
        self.written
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
