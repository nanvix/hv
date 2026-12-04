// Copyright(c) The Maintainers of Nanvix.
// Licensed under the MIT License.

//! The events asserted for a VP, in its slot's event words, and their history in logical time
//! (T5).
//!
//! A slot keeps the events asserted for its VP in `WORDS` words: the NMI's, then the external
//! interrupts', vector `v` as bit `v % 64` of word `1 + v / 64`. Any CPU sets bits, the CPU that
//! dispatches the VP clears those of the event that it injects, and a VP's creation clears them
//! all. The words follow the `EventProtocol` state machine (`protocol`): each word's atomic holds
//! the word's token, and the slot's ghost clock holds the number of writes so far and the words
//! now, with how many of those writes cleared bits. Each write records the words after it in the
//! history, a persistent map from logical time, so a reader that keeps an entry knows the words at
//! that time for good. While no write clears bits, bits only join the words: a reader that reads
//! every word twice, and finds the same values, read them all as they were at one time between its
//! two reads.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
mod proofs;
pub mod protocol;

verus! {

/// The number of a slot's event words: the NMI's, then the external interrupts' four.
pub const WORDS: usize = 5;

} // verus!
